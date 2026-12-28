import {
  astralLabel,
  formatDecimal,
  formatNumber,
  RESOURCE_LABELS,
  type Resource,
  type Skill,
} from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { resourcesOf } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addAstral, takeAstralPlan } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { astralPlans, type Player } from '../../core/schema.ts'
import { bumpStatistic } from '../../core/statistics.ts'
import { action, done, type ProcedureMeta, page } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { energyText } from './works.ts'

type Costs = Partial<Record<Resource, number>>
type CraftSkill = Extract<Skill, 'smithing' | 'fletching' | 'alchemy' | 'jewelling'>

/** Energia na próbę, zależnie od poziomu komponentu. */
export const ASTRAL_ENERGY = [50, 75, 100, 125, 150]
const BASE_EXP = [2000, 3000, 4000, 5000, 7000]
const EXP_FACTOR = 1.5
const SKILL_GAIN = [1, 1.5, 2, 2.5, 3]
const TIERS = ASTRAL_ENERGY.length
const MAX_CHANCE = 95

/** Rozpisuje wiersze „surowiec → ilość na każdym z pięciu poziomów” na koszty poziomów. */
const byTier = (table: Partial<Record<Resource, readonly number[]>>): Costs[] =>
  Array.from({ length: TIERS }, (_, tier) =>
    Object.fromEntries(Object.entries(table).map(([resource, amounts]) => [resource, amounts[tier]])),
  )

interface AstralCraft {
  /** Rodzaj gotowego komponentu powstającego z planu. */
  makes: 'O' | 'T' | 'J'
  /** Umiejętności, których suma decyduje o szansie. */
  skills: readonly CraftSkill[]
  costs: readonly Costs[]
}
export const ASTRAL_CRAFTS: Record<'P' | 'R' | 'Y', AstralCraft> = {
  P: {
    makes: 'O',
    skills: ['smithing', 'fletching'],
    costs: byTier({
      adamantium: [2500, 4000, 6500, 8000, 10_000],
      crystal: [1250, 2000, 2500, 4000, 5000],
      meteor: [250, 300, 400, 500, 600],
      pine: [6000, 8000, 12_000, 17_000, 20_000],
      hazel: [4000, 5500, 7000, 8500, 10_000],
      yew: [1500, 2500, 4000, 5500, 7000],
      elm: [1000, 1500, 2000, 2500, 3000],
      copper: [3000, 5000, 7000, 9000, 11_000],
      bronze: [2000, 3000, 4000, 5000, 6000],
      brass: [1000, 2000, 3000, 4000, 5000],
      iron: [750, 1000, 1500, 2000, 2500],
      steel: [500, 750, 1000, 1250, 1500],
      coal: [10_000, 15_000, 20_000, 25_000, 30_000],
      mithril: [4000, 5000, 6000, 7000, 8000],
    }),
  },
  R: {
    makes: 'T',
    skills: ['alchemy'],
    costs: byTier({
      illani: [3000, 5000, 7000, 9000, 12_000],
      nutari: [1000, 2500, 3500, 4500, 6000],
      illanias: [2000, 3500, 5000, 6500, 8000],
      dynallca: [1000, 1500, 2000, 2500, 3000],
    }),
  },
  Y: {
    makes: 'J',
    skills: ['jewelling'],
    costs: byTier({
      adamantium: [4000, 7000, 10_000, 15_000, 20_000],
      crystal: [2000, 3500, 5000, 7500, 10_000],
      meteor: [400, 750, 1000, 1500, 2000],
      copper: [3000, 5000, 7000, 10_000, 15_000],
      bronze: [2000, 3000, 5000, 7000, 10_000],
      brass: [1000, 2000, 3500, 5000, 7500],
      iron: [750, 1000, 1500, 2500, 4000],
      steel: [500, 750, 1000, 1750, 2000],
      coal: [10_000, 15_000, 20_000, 25_000, 30_000],
      mithril: [4000, 5000, 6000, 7000, 8000],
    }),
  },
}

export const astralChance = (player: Player, craft: AstralCraft, tier: number): number => {
  const skill = craft.skills.reduce((sum, key) => sum + player[key], 0)
  return Math.min(Math.floor((skill * (TIERS - tier)) / 20), MAX_CHANCE)
}

/** Jaka część surowców przepada przy nieudanej próbie (rzut k20). */
function lossShare(roll: number): number {
  if (roll === 1) return 0
  if (roll <= 5) return 0.2
  return roll <= 11 ? 0.25 : 0.33
}

const ownPlans = (db: Executor, playerId: number, kind: 'P' | 'R' | 'Y') =>
  db
    .select({ tier: astralPlans.tier, amount: astralPlans.amount })
    .from(astralPlans)
    .where(and(eq(astralPlans.ownerId, playerId), eq(astralPlans.kind, kind)))
    .orderBy(asc(astralPlans.tier))

const costsText = (costs: Costs, energy: number): string =>
  [
    ...Object.entries(costs)
      .filter(([, amount]) => amount > 0)
      .map(([resource, amount]) => `${RESOURCE_LABELS[resource as Resource]}: ${formatNumber(amount)}`),
    energyText(energy),
  ].join(', ')

/**
 * Strona i akcja wytwarzania astralnych komponentów z kompletnych planów danego rodzaju.
 * Żywy musi być tylko kowal, bo martwego nie wpuszcza do siebie sama kuźnia.
 */
export const astralProcedures = (here: ProcedureMeta, kind: 'P' | 'R' | 'Y', raises: CraftSkill) => {
  const craft = ASTRAL_CRAFTS[kind]
  return {
    astral: page.meta(here).query(async ({ ctx: { db, me } }) => ({
      resources: await resourcesOf(db, me.id),
      energy: me.energy,
      plans: (await ownPlans(db, me.id, kind)).map(({ tier, amount }) => ({
        tier,
        amount,
        name: astralLabel(craft.makes, tier),
        costs: craft.costs[tier]!,
        energy: ASTRAL_ENERGY[tier]!,
        chance: astralChance(me, craft, tier),
      })),
    })),

    craftAstral: action
      .meta(here)
      .input(
        z.object({
          tier: z
            .number()
            .int()
            .min(0)
            .max(TIERS - 1),
        }),
      )
      .mutation(async ({ ctx: { actor, tx }, input: { tier } }) => {
        const owner = { ownerId: actor.id }
        const plans = await ownPlans(tx, actor.id, kind)
        if (!plans.some((plan) => plan.tier === tier)) {
          fail('Nie posiadasz żadnych kompletnych planów przedmiotów, jakie mógłbyś tu wykonywać!')
        }
        const energy = ASTRAL_ENERGY[tier]!
        const costs = craft.costs[tier]!
        const stock = await actor.resources()
        for (const [resource, amount] of Object.entries(costs) as [Resource, number][]) {
          if (stock[resource] < amount) fail(`Nie masz tyle surowca: ${RESOURCE_LABELS[resource]}.`)
        }
        await actor.spendEnergy(energy, 'Nie masz takiej ilości energii.')

        const name = astralLabel(craft.makes, tier)
        const success = rng.int(1, 100) <= astralChance(actor.row, craft, tier)
        const share = success
          ? 1
          : Math.min(1, lossShare(rng.int(1, 20)) * (actor.row.class === 'artisan' ? 2 : 1))
        const used = Object.fromEntries(
          Object.entries(costs).map(([resource, amount]) => [resource, Math.ceil(amount * share)]),
        ) as Costs
        for (const [resource, amount] of Object.entries(used) as [Resource, number][]) {
          await actor.take(resource, amount)
        }
        const planLost = rng.int(1, 20) === 1 && (await takeAstralPlan(tx, owner, { kind, tier }))
        const epilogue = [
          `Zużyłeś na to: ${costsText(used, energy)}.`,
          planLost ? 'Podczas próby wykonania komponentu plan uległ zniszczeniu!' : '',
        ]
        if (!success) {
          const message = [`Próbowałeś wykonać [b]${name}[/b], niestety nie udało się.`, ...epilogue]
          return done(message.filter(Boolean).join(' '), { tone: 'danger' })
        }

        await addAstral(tx, owner, { kind: craft.makes, tier, piece: 0 })
        await bumpStatistic(tx, actor.id, 'astralComponentsCreated')
        const exp = (rng.int(1, 1000) + BASE_EXP[tier]!) * EXP_FACTOR
        const skill = SKILL_GAIN[tier]!
        await actor.raise(raises, skill)
        const levelUp = await actor.gainExp(exp)
        const message = [
          `Wykonałeś [b]${name}[/b]! Zdobywasz ${formatNumber(exp)} punktów doświadczenia ` +
            `oraz ${formatDecimal(skill)} do odpowiedniej umiejętności.`,
          ...epilogue,
          levelUp,
        ]
        return done(message.filter(Boolean).join(' '))
      }),
  }
}
