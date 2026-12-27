import {
  formatDecimal,
  formatNumber,
  RESOURCE_LABELS,
  type Resource,
  rules,
  STATS,
  type Stat,
} from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { type Actor, resourcesOf } from '../../core/actor.ts'
import { effectiveStats, equippedItems, useSkill } from '../../core/bonuses.ts'
import { fail, must } from '../../core/errors.ts'
import { addItem, type NewItem, ownItem, removeItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { items } from '../../core/schema.ts'
import { type ActionResult, action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { astralProcedures } from './astral.ts'
import {
  ARTEFACT_EXP,
  artefactChance,
  artefactCosts,
  artefactName,
  canChooseStat,
  PLAIN_RING,
  type RelicOutcome,
  reforgeRing,
  relicChance,
  relicCosts,
  relicPlan,
  shapeArtefact,
} from './jewelling.ts'
import { buyPlan, ownedPlan, ownedPlans, planInput, planShop } from './plans.ts'
import type { CraftPlan, RingBase } from './schema.ts'
import { continueWork, describeWork, findWork, requireNoWork, startWork, type Work } from './works.ts'

const HERE = { at: 'ardulith' } as const
const CRAFTING = { at: 'ardulith', alive: true } as const
const ARTISANS_ONLY = 'Tylko rzemieślnik może wykonywać takie pierścienie!'
const NO_RINGS = 'Nie masz tylu pierścieni.'
const SKILL_NAME = 'jubilerstwo'

const requireArtisan = (actor: Actor): void => {
  if (actor.row.class !== 'artisan') fail(ARTISANS_ONLY)
}
const round2 = (value: number): number => Math.round(value * 100) / 100

const backpackRings = (db: Executor, playerId: number) =>
  db
    .select()
    .from(items)
    .where(and(eq(items.ownerId, playerId), eq(items.place, 'backpack'), eq(items.type, 'ring')))
    .orderBy(asc(items.name), asc(items.power))

async function plainRings(db: Executor, playerId: number) {
  const rings = await backpackRings(db, playerId)
  return rings.filter((ring) => ring.name === PLAIN_RING.name && ring.power === PLAIN_RING.power)
}
/** Zabiera zwykłe pierścienie, które stają się podstawą artefaktów. */
async function takePlainRings(actor: Actor, count: number): Promise<void> {
  let missing = count
  for (const ring of await plainRings(actor.tx, actor.id)) {
    const taken = Math.min(ring.amount, missing)
    if (taken) await removeItem(actor.tx, ring, taken)
    missing -= taken
  }
  if (missing) fail(NO_RINGS)
}

/** Zapisuje gotowe pierścienie, sumując identyczne. */
async function storeRings(actor: Actor, rings: readonly NewItem[]): Promise<void> {
  const byPower = Map.groupBy(rings, (ring) => `${ring.name}:${ring.power}`)
  for (const same of byPower.values()) {
    await addItem(actor.tx, { ownerId: actor.id }, same[0]!, { amount: same.length })
  }
}

/** Nagroda za pracę i wspólna końcówka komunikatów. */
async function reward(actor: Actor, exp: number, skill: number) {
  await actor.raise('jewelling', skill)
  const levelUp = await actor.gainExp(exp)
  return {
    skillText: `[b]${formatDecimal(skill)}[/b] poziomu w umiejętności ${SKILL_NAME}.`,
    gains:
      `Zdobywasz [b]${formatNumber(exp)}[/b] PD oraz [b]${formatDecimal(skill)}[/b] poziomu ` +
      `w umiejętności ${SKILL_NAME}.${levelUp && ` ${levelUp}`}`,
  }
}
const missed = (name: string, skillText: string): ActionResult =>
  done(`Próbowałeś wykonać [b]${name}[/b], niestety nie udało się. Zdobywasz ${skillText}`, {
    tone: 'danger',
  })

const SKILL_PER_ARTEFACT_LEVEL = 0.02
async function makeArtefacts(actor: Actor, plan: CraftPlan, stat: Stat, count: number) {
  const rings = (await equippedItems(actor.tx, actor.id)).filter((item) => item.type === 'ring')
  const statValue = effectiveStats(actor.row, rings)[stat]
  const skill = await useSkill(actor, 'jewelling')
  const made: NewItem[] = []
  for (let i = 0; i < count; i++) {
    if (rng.int(1, 100) <= artefactChance(skill, plan.level)) {
      made.push(shapeArtefact(plan, stat, skill, statValue))
    }
  }
  await storeRings(actor, made)
  const { gains, skillText } = await reward(
    actor,
    plan.level * ARTEFACT_EXP * made.length,
    round2(SKILL_PER_ARTEFACT_LEVEL * plan.level * (made.length + count)),
  )
  const name = artefactName(plan, stat)
  if (!made.length) return missed(name, skillText)
  const bonuses = [...new Set(made.map((ring) => ring.power!))].sort((a, b) => a - b).map((n) => `+${n}`)
  return done(
    `Wykonałeś [b]${formatNumber(made.length)}[/b] szt. [b]${name}[/b] (${bonuses.join(', ')}). ${gains}`,
  )
}

async function makeRelics(actor: Actor, ring: RingBase, count: number) {
  const skill = await useSkill(actor, 'jewelling')
  const outcomes: RelicOutcome[] = Array.from({ length: count }, () => reforgeRing(ring, skill))
  const made = outcomes.flatMap((outcome) => outcome.item ?? [])
  await storeRings(actor, made)
  const { gains, skillText } = await reward(
    actor,
    Math.round(outcomes.reduce((sum, outcome) => sum + outcome.exp, 0)),
    round2(outcomes.reduce((sum, outcome) => sum + outcome.skill, 0)),
  )
  if (!made.length) return missed(`relikt z: ${ring.name}`, skillText)
  const names = [...new Set(made.map((relic) => `${relic.name} (+${relic.power})`))].join(', ')
  return done(`Przekułeś [b]${formatNumber(made.length)}[/b] szt.: [b]${names}[/b]. ${gains}`)
}

const workName = (work: Work): string =>
  work.ring ? `relikt z: ${work.ring.name}` : artefactName(work.plan, work.variant as Stat)

async function takeMinerals(actor: Actor, costs: Partial<Record<Resource, number>>, count: number) {
  for (const [resource, amount] of Object.entries(costs) as [Resource, number][]) {
    await actor.take(resource, amount * count, `Nie masz tyle minerałów: ${RESOURCE_LABELS[resource]}.`)
  }
}

export const jewellerRouter = router({
  plans: page.meta(HERE).query(async ({ ctx }) => {
    const plans = await planShop(ctx.db, 'jeweller', ctx.me.id)
    return plans.map((plan) => ({
      ...plan,
      allowed: ctx.me.class === 'artisan' || plan.name === PLAIN_RING.name,
    }))
  }),
  buyPlan: action
    .meta(HERE)
    .input(planInput)
    .mutation(({ ctx, input }) =>
      buyPlan(ctx.actor, 'jeweller', input.planId, (plan) => {
        if (plan.name !== PLAIN_RING.name && ctx.actor.row.class !== 'artisan') {
          fail('Tylko rzemieślnik może kupić ten plan!')
        }
      }),
    ),

  /** Zwykłe pierścienie, z których powstają artefakty. */
  rings: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const plans = await ownedPlans(db, 'jeweller', me.id)
    return {
      hasPlan: plans.some((plan) => plan.name === PLAIN_RING.name),
      adamantium: (await resourcesOf(db, me.id)).adamantium,
      energy: me.energy,
      owned: (await plainRings(db, me.id)).reduce((sum, ring) => sum + ring.amount, 0),
    }
  }),
  makeRings: action
    .meta(CRAFTING)
    .input(z.object({ amount: rules.amount }))
    .mutation(async ({ ctx: { actor }, input: { amount } }) => {
      const plans = await ownedPlans(actor.tx, 'jeweller', actor.id)
      must(
        plans.find((plan) => plan.name === PLAIN_RING.name),
        'Nie masz takiego planu!',
      )
      await actor.take('adamantium', amount, 'Nie masz tyle brył adamantium.')
      await actor.spendEnergy(amount)
      const chance = Math.min(95, (await useSkill(actor, 'jewelling')) * 100)
      let made = 0
      for (let i = 0; i < amount; i++) if (rng.int(1, 100) <= chance) made++
      if (made) await addItem(actor.tx, { ownerId: actor.id }, PLAIN_RING, { amount: made })

      const factor = actor.row.class === 'artisan' ? 2 : 1
      const { gains, skillText } = await reward(
        actor,
        made * factor,
        round2((made + amount) * 0.005 * factor),
      )
      if (!made) return missed(PLAIN_RING.name, skillText)
      return done(`Wykonałeś zwykłe pierścienie: [b]${formatNumber(made)}[/b]. ${gains}`)
    }),

  artefacts: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const plans = await ownedPlans(db, 'jeweller', me.id)
    const { adamantium, crystal, meteor } = await resourcesOf(db, me.id)
    return {
      artisan: me.class === 'artisan',
      plans: plans
        .filter((plan) => plan.name !== PLAIN_RING.name)
        .map((plan) => ({
          id: plan.id,
          name: plan.name,
          level: plan.level,
          maxBonus: plan.maxBonus,
          costs: artefactCosts(plan.level),
          canChoose: canChooseStat(me.jewelling, plan.level),
        })),
      stock: { adamantium, crystal, meteor },
      rings: (await plainRings(db, me.id)).reduce((sum, ring) => sum + ring.amount, 0),
      energy: me.energy,
      work: describeWork(await findWork(db, me.id, 'jeweller'), workName),
    }
  }),
  makeArtefacts: action
    .meta(CRAFTING)
    .input(planInput.extend({ energy: rules.amount, stat: z.enum(STATS).nullish() }))
    .mutation(async ({ ctx: { actor }, input }) => {
      requireArtisan(actor)
      const plan = await ownedPlan(actor, 'jeweller', input.planId)
      if (plan.name === PLAIN_RING.name) fail('Z tego planu powstają tylko zwykłe pierścienie.')
      await requireNoWork(actor, 'jeweller')
      const { energy: perRing, ...minerals } = artefactCosts(plan.level)
      const count = Math.floor(input.energy / perRing)
      const started = Math.max(count, 1)
      await actor.spendEnergy(count ? count * perRing : input.energy)
      await takeMinerals(actor, minerals, started)
      await takePlainRings(actor, started)
      const chosen = canChooseStat(actor.row.jewelling, plan.level) ? input.stat : null
      const stat = chosen ?? rng.pick(STATS)
      if (count) return makeArtefacts(actor, plan, stat, count)
      const work = {
        craft: 'jeweller' as const,
        planId: plan.id,
        variant: stat,
        energyUsed: input.energy,
        energyNeeded: perRing,
      }
      return done(await startWork(actor, work, artefactName(plan, stat)), { tone: 'info' })
    }),

  relics: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const plans = await ownedPlans(db, 'jeweller', me.id)
    const rings = await backpackRings(db, me.id)
    return {
      artisan: me.class === 'artisan',
      rings: rings
        .filter((ring) => relicPlan(ring.name, plans))
        .map((ring) => ({
          id: ring.id,
          name: ring.name,
          power: ring.power,
          amount: ring.amount,
          level: ring.minLevel,
          costs: relicCosts(ring.minLevel),
        })),
      meteor: (await resourcesOf(db, me.id)).meteor,
      energy: me.energy,
      chance: relicChance(me.jewelling),
      work: describeWork(await findWork(db, me.id, 'jeweller'), workName),
    }
  }),
  makeRelics: action
    .meta(CRAFTING)
    .input(z.object({ itemId: rules.id, energy: rules.amount }))
    .mutation(async ({ ctx: { actor, tx }, input }) => {
      requireArtisan(actor)
      await requireNoWork(actor, 'jeweller')
      const item = await ownItem(tx, actor.id, input.itemId, 'backpack')
      const plan = must(
        relicPlan(item.name, await ownedPlans(tx, 'jeweller', actor.id)),
        'Nie masz planu tego pierścienia albo nie da się go przekuć.',
      )
      const { energy: perRing, meteor } = relicCosts(item.minLevel)
      const count = Math.floor(input.energy / perRing)
      const started = Math.max(count, 1)
      if (item.amount < started) fail(NO_RINGS)
      await actor.spendEnergy(count ? count * perRing : input.energy)
      await actor.take('meteor', meteor * started, 'Nie masz takiej ilości brył meteorytu.')
      await removeItem(tx, item, started)
      const ring: RingBase = {
        name: item.name,
        power: item.power,
        minLevel: item.minLevel,
        value: item.value,
      }
      if (count) return makeRelics(actor, ring, count)
      const work = {
        craft: 'jeweller' as const,
        planId: plan.id,
        variant: 'relic',
        ring,
        energyUsed: input.energy,
        energyNeeded: perRing,
      }
      return done(await startWork(actor, work, `relikt z: ${ring.name}`), { tone: 'info' })
    }),

  /** Dokańcza zaczęty artefakt albo relikt. */
  resume: action
    .meta(CRAFTING)
    .input(z.object({ energy: rules.amount }))
    .mutation(async ({ ctx: { actor }, input }) => {
      const progress = await continueWork(actor, 'jeweller', input.energy, workName)
      if (!progress.finished) return done(progress.message, { tone: 'info' })
      const { ring, plan, variant } = progress.work
      return ring ? makeRelics(actor, ring, 1) : makeArtefacts(actor, plan, variant as Stat, 1)
    }),

  ...astralProcedures(HERE, 'Y', 'jewelling'),
})
