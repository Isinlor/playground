import type { ItemType, Resource } from '@orodlin/shared'
import { formatDecimal, formatNumber, phpRound, plural } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { equippedItems, useSkill } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { addArrows } from '../equipment/service.ts'
import { craftStats, TRAIT_RINGS } from './rings.ts'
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
  /** `resumed` oznacza przedmiot robiony na raty, który w kuźni wychodzi trwalszy. */
  make: (plan: CraftPlan, variant: Variant, maker: Maker, resumed: boolean) => Product
  /** Umiejętność, od której rośnie doświadczenie za przedmiot wyjątkowy. */
  specialSkill: (maker: Maker, practice: number) => number
  /** Nadmiar energii dokładanej do zaczętego przedmiotu zostaje u gracza; inaczej warsztat odmawia. */
  trimsExcess?: boolean
}

export const energyPerItem = <V extends string>(shop: Workshop<V>, plan: CraftPlan): number =>
  plan.level * shop.effort(plan.type)

const EASIEST = 50
const chanceOf = <V extends string>(shop: Workshop<V>, plan: CraftPlan, variant: V, skill: number): number =>
  Math.min(MAX_CHANCE, ((EASIEST - shop.quality(plan, variant)) * skill) / plan.level)

async function makerOf(actor: Actor, skillKey: 'smithing' | 'fletching'): Promise<Maker> {
  const equipped = await equippedItems(actor.tx, actor.id)
  return {
    artisan: actor.row.class === 'artisan',
    skill: await useSkill(actor, skillKey),
    stats: craftStats(actor.row, equipped, TRAIT_RINGS),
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

interface Order<Variant extends string> {
  plan: CraftPlan
  variant: Variant
  count: number
  resumed: boolean
}

/** Wykonuje `count` prób i rozlicza doświadczenie. */
async function produce<V extends string>(
  actor: Actor,
  shop: Workshop<V>,
  maker: Maker,
  { plan, variant, count, resumed }: Order<V>,
): Promise<ActionResult> {
  const chance = chanceOf(shop, plan, variant, maker.skill)
  const effort = shop.effort(plan.type)
  const reward = maker.artisan ? 2 : 1
  const products: Product[] = []
  // Kolejność dodawania i zaokrągleń jest taka jak w oryginale, bo wpływa na ostatnie cyfry.
  let expSum = 0
  let practice = 0
  for (let i = 0; i < count; i++) {
    const succeeded = rng.int(1, 100) <= chance
    if (succeeded) {
      const product = shop.make(plan, variant, maker, resumed)
      const multiplier = expMultiplier(product.special, shop.specialSkill(maker, practice))
      expSum += effort * reward * plan.level * multiplier
      products.push(product)
    }
    for (let part = 0; part < effort; part++) {
      practice = succeeded
        ? phpRound(practice + plan.level * SKILL_PER_SUCCESS, 3)
        : practice + plan.level * SKILL_PER_FAILURE
    }
  }
  await store(actor, products)

  const exp = Math.ceil(expSum)
  const gained = phpRound(practice * reward * 100) / 100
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

/**
 * Zaczyna pracę: tyle przedmiotów, na ile starczy energii, albo jeden rozpoczęty.
 * Energia, która nie starcza na kolejny przedmiot, zostaje u gracza, z wyjątkiem
 * nieparzystej wielokrotności poziomu przy zbroi, która wymaga podwójnej energii.
 */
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
  if (actor.row.energy < energy) fail('Nie masz tyle energii.')
  await actor.spendEnergy(count ? energy - (energy % plan.level) : energy)
  for (const resource of shop.materials(plan, variant)) {
    await actor.take(resource, plan.materials * Math.max(count, 1), 'Nie masz tylu materiałów!')
  }
  // Błogosławieństwo pomaga tylko przy próbie, ale zużywa je już samo podejście do warsztatu.
  const maker = await makerOf(actor, shop.skill)
  if (count) return produce(actor, shop, maker, { plan, variant, count, resumed: false })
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
  const progress = await continueWork(actor, shop.craft, energy, workName(shop), shop.trimsExcess)
  const maker = await makerOf(actor, shop.skill)
  if (!progress.finished) return done(progress.message, { tone: 'info' })
  const { plan, variant } = progress.work
  return produce(actor, shop, maker, { plan, variant: variant as V, count: 1, resumed: true })
}
