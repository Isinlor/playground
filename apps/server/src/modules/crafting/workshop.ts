import type { ItemType, Resource } from '@orodlin/shared'
import { formatDecimal, formatNumber, plural } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { effectiveStats, equippedItems, useSkill } from '../../core/bonuses.ts'
import { addItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { addArrows } from '../equipment/service.ts'
import type { Craft, CraftPlan } from './schema.ts'
import { expMultiplier, type Maker, type Product } from './special.ts'
import { continueWork, requireNoWork, startWork, type Work } from './works.ts'

/** Szansa na udaną próbę nigdy nie przekracza 95%. */
const MAX_CHANCE = 95
/** Umiejętność rośnie o 1/100 poziomu za udany przedmiot i o połowę tego za nieudany. */
const SKILL_PER_SUCCESS = 0.01
const SKILL_PER_FAILURE = 0.005

/** To, czym różnią się kuźnia i tartak. */
export interface Workshop<Variant extends string> {
  craft: Craft
  skill: 'smithing' | 'fletching'
  skillName: string
  /** Mnożnik energii, doświadczenia i wprawy (2 dla zbroi). */
  effort: (type: ItemType | null) => number
  /** Trudność materiału: im wyższa, tym mniejsza szansa. */
  quality: (plan: CraftPlan, variant: Variant) => number
  materials: (plan: CraftPlan, variant: Variant) => readonly Resource[]
  productName: (plan: CraftPlan, variant: Variant) => string
  make: (plan: CraftPlan, variant: Variant, maker: Maker) => Product
}

export const energyPerItem = <V extends string>(shop: Workshop<V>, plan: CraftPlan): number =>
  plan.level * shop.effort(plan.type)

const EASIEST = 50
const chanceOf = <V extends string>(shop: Workshop<V>, plan: CraftPlan, variant: V, skill: number): number =>
  Math.min(MAX_CHANCE, ((EASIEST - shop.quality(plan, variant)) * skill) / plan.level)

async function makerOf(actor: Actor, skillKey: 'smithing' | 'fletching'): Promise<Maker> {
  const equipped = await equippedItems(actor.tx, actor.id)
  const skill = await useSkill(actor, skillKey)
  return {
    artisan: actor.row.class === 'artisan',
    skill,
    stats: effectiveStats(
      actor.row,
      equipped.filter((item) => item.type === 'ring'),
    ),
  }
}

/** Identyczne przedmioty zapisuje jednym poleceniem, bo z dużej ilości energii powstają ich setki. */
async function store(actor: Actor, products: readonly Product[]): Promise<void> {
  const stacks = new Map<string, { product: Product; count: number }>()
  for (const product of products) {
    const key = JSON.stringify(product.item)
    const stack = stacks.get(key) ?? { product, count: 0 }
    stack.count += product.arrows ?? 1
    stacks.set(key, stack)
  }
  for (const { product, count } of stacks.values()) {
    if (product.arrows) await addArrows(actor.tx, actor.id, product.item, count)
    else await addItem(actor.tx, { ownerId: actor.id }, product.item, { amount: count })
  }
}

const round2 = (value: number): number => Math.round(value * 100) / 100

/** Wykonuje `count` prób i rozlicza doświadczenie. */
async function produce<V extends string>(
  actor: Actor,
  shop: Workshop<V>,
  plan: CraftPlan,
  variant: V,
  count: number,
): Promise<ActionResult> {
  const maker = await makerOf(actor, shop.skill)
  const chance = chanceOf(shop, plan, variant, maker.skill)
  const products: Product[] = []
  for (let i = 0; i < count; i++) {
    if (rng.int(1, 100) <= chance) products.push(shop.make(plan, variant, maker))
  }
  await store(actor, products)

  const weight = plan.level * shop.effort(plan.type) * (maker.artisan ? 2 : 1)
  const exp = Math.ceil(
    products.reduce((sum, product) => sum + weight * expMultiplier(product.special, maker.skill), 0),
  )
  const failures = count - products.length
  const gained = round2(weight * (products.length * SKILL_PER_SUCCESS + failures * SKILL_PER_FAILURE))
  await actor.raise(shop.skill, gained)
  const levelUp = await actor.gainExp(exp)

  const name = shop.productName(plan, variant)
  const skillText = `[b]${formatDecimal(gained)}[/b] poziomu w umiejętności ${shop.skillName}.`
  if (!products.length) {
    return done(`Próbowałeś wykonać [b]${name}[/b], niestety nie udało się. Zdobywasz ${skillText}`, {
      tone: 'danger',
    })
  }
  const times = `[b]${formatNumber(products.length)}[/b] ${plural(products.length, 'raz', 'razy', 'razy')}`
  const special = [...new Set(products.map((product) => product.item.name))].filter((n) => n !== name)
  const parts = [
    `Wykonałeś [b]${name}[/b] ${times}.`,
    special.length ? `Wśród Twoich dzieł są wyjątkowe: [b]${special.join(', ')}[/b].` : '',
    `Zdobywasz [b]${formatNumber(exp)}[/b] PD oraz ${skillText}`,
    levelUp,
  ]
  return done(parts.filter(Boolean).join(' '))
}

/** Zaczyna pracę: tyle przedmiotów, na ile starczy energii, albo jeden rozpoczęty. */
export async function beginWork<V extends string>(
  actor: Actor,
  shop: Workshop<V>,
  plan: CraftPlan,
  variant: V,
  energy: number,
): Promise<ActionResult> {
  await requireNoWork(actor, shop.craft)
  const perItem = energyPerItem(shop, plan)
  const count = Math.floor(energy / perItem)
  await actor.spendEnergy(count ? count * perItem : energy)
  for (const resource of shop.materials(plan, variant)) {
    await actor.take(resource, plan.materials * Math.max(count, 1), 'Nie masz tylu materiałów!')
  }
  if (count) return produce(actor, shop, plan, variant, count)
  const work = { craft: shop.craft, planId: plan.id, variant, energyUsed: energy, energyNeeded: perItem }
  return done(await startWork(actor, work, shop.productName(plan, variant)), { tone: 'info' })
}

export const workName =
  <V extends string>(shop: Workshop<V>) =>
  (work: Work): string =>
    shop.productName(work.plan, work.variant as V)

export async function resumeWork<V extends string>(
  actor: Actor,
  shop: Workshop<V>,
  energy: number,
): Promise<ActionResult> {
  const progress = await continueWork(actor, shop.craft, energy, workName(shop))
  if (!progress.finished) return done(progress.message, { tone: 'info' })
  return produce(actor, shop, progress.work.plan, progress.work.variant as V, 1)
}
