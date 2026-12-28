import { formatDecimal, formatNumber, phpRound, rules, type Town } from '@orodlin/shared'
import { z } from 'zod'
import { resourcesOf } from '../../core/actor.ts'
import { fallAsleep } from '../../core/session.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { lumberLicence } from '../crafting/service.ts'
import {
  buyEquipment,
  buyLand,
  dryHerbs,
  EQUIPMENT,
  EQUIPMENT_PRICE,
  FARM_TOWNS,
  farmOf,
  fieldsOf,
  HERB_RULES,
  HERBS_PER_PACK,
  harvest,
  LAND_PRICE,
  ripeness,
  sowHerbs,
  sownFields,
} from './farm.ts'
import { chopWood, FOREST_ON_FIRE, forestOnFire, NO_LICENCE, WOODS } from './forest.ts'
import {
  DEPOSIT_RULES,
  depositsOf,
  dig,
  mineStates,
  PHRASES,
  SEARCH_CHOICES,
  searchDeposits,
  searchOf,
  searchPrice,
  talkToGeologist,
} from './mines.ts'
import { prospect } from './mountains.ts'
import { DEPOSITS, HERBS } from './schema.ts'

const FARM = { at: FARM_TOWNS } as const
const FOREST = { at: 'forest' } as const
const MINES = { at: 'ardulith' } as const
const MOUNTAINS = { at: 'mountains' } as const

const herbAndAmount = z.object({ herb: z.enum(HERBS, 'Wybierz zioło.'), amount: rules.amount })
const mine = z.enum(DEPOSITS, 'Wybierz kopalnię.')
const searchChoice = z.literal(SEARCH_CHOICES)

/** Stawka za punkt energii przepracowany dla miasta. */
const wage = (level: number) => level * 2 + 25
/** Dla miasta można pracować także ułamkiem punktu energii. */
const WORK_STEP = 0.01
const workEnergy = z
  .number({ error: 'Podaj liczbę' })
  .positive('Podaj liczbę większą od zera')
  .multipleOf(WORK_STEP, 'Podaj liczbę z najwyżej dwoma miejscami po przecinku')
  .max(1_000_000, 'Podana liczba jest za duża')
/** Nocleg w przytułku. */
const POORHOUSE_PRICE_PER_LEVEL = 50

export const gatheringRouter = router({
  // --- farma -----------------------------------------------------------------------
  farm: page.meta(FARM).query(async ({ ctx: { db, me } }) => {
    const farm = await farmOf(db, me.id, me.location as Town)
    const fields = await fieldsOf(db, me.id, me.location as Town)
    const resources = await resourcesOf(db, me.id)
    return {
      town: me.location as (typeof FARM_TOWNS)[number],
      farm: farm && {
        lands: farm.lands,
        free: farm.lands - sownFields(fields),
        glasshouses: farm.glasshouses,
        irrigation: farm.irrigation,
        creepers: farm.creepers,
      },
      fields: fields.map(({ id, herb, amount, age }) => ({ id, herb, amount, age, ripeness: ripeness(age) })),
      herbs: HERBS.map((herb) => ({
        herb,
        amount: resources[herb],
        seeds: resources[`${herb}_seeds`],
        needs: HERB_RULES[herb].needs,
      })),
      prices: { land: LAND_PRICE, equipment: EQUIPMENT_PRICE },
      herbsPerPack: HERBS_PER_PACK,
    }
  }),
  buyLand: action
    .meta(FARM)
    .input(z.object({ amount: rules.amount }))
    .mutation(async ({ ctx, input }) => done(await buyLand(ctx.actor, input.amount))),
  buyFarmEquipment: action
    .meta(FARM)
    .input(z.object({ kind: z.enum(EQUIPMENT, 'Wybierz wyposażenie.'), amount: rules.amount }))
    .mutation(async ({ ctx, input }) => done(await buyEquipment(ctx.actor, input.kind, input.amount))),
  dryHerbs: action
    .meta(FARM)
    .input(herbAndAmount)
    .mutation(async ({ ctx, input }) => done(await dryHerbs(ctx.actor, input.herb, input.amount))),
  sowHerbs: action
    .meta(FARM)
    .input(herbAndAmount)
    .mutation(async ({ ctx, input }) => done(await sowHerbs(ctx.actor, input.herb, input.amount))),
  harvest: action
    .meta(FARM)
    .input(z.object({ fieldId: rules.id, amount: rules.amount }))
    .mutation(async ({ ctx, input }) => done(await harvest(ctx.actor, input.fieldId, input.amount))),

  // --- las -------------------------------------------------------------------------
  lumberjack: page.meta(FOREST).query(async ({ ctx: { db, me } }) => {
    const licence = await lumberLicence(db, me.id)
    const obstacle =
      me.hp <= 0
        ? 'Nie możesz wyrąbywać drewna, ponieważ jesteś martwy!'
        : (await forestOnFire(db))
          ? FOREST_ON_FIRE
          : licence
            ? null
            : NO_LICENCE
    return { obstacle, kinds: WOODS.slice(0, licence), energy: Math.floor(me.energy) }
  }),
  chopWood: action
    .meta(FOREST)
    .input(z.object({ kind: z.enum(WOODS), amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { message, tone } = await chopWood(ctx.actor, input.kind, input.amount)
      return done(message, { tone })
    }),

  // --- kopalnie w Agarakar -----------------------------------------------------------
  mines: page.meta(MINES).query(async ({ ctx: { db, me } }) => {
    const deposits = await depositsOf(db, me.id)
    const states = await mineStates(db)
    const search = await searchOf(db, me.id)
    return {
      energy: Math.floor(me.energy),
      mines: DEPOSITS.map((deposit) => ({
        deposit,
        genitive: DEPOSIT_RULES[deposit].genitive,
        amount: deposits[deposit],
        state: states[deposit],
        open: deposits[deposit] > 0 && states[deposit] !== 'blocked' && states[deposit] !== 'poor',
      })),
      search: search && {
        genitive: DEPOSIT_RULES[search.deposit].genitive,
        interval: search.interval,
        daysLeft: search.daysLeft,
        reportsLeft: search.reportsLeft,
      },
      offers: DEPOSITS.flatMap((deposit) =>
        SEARCH_CHOICES.flatMap((days) =>
          SEARCH_CHOICES.map((reports) => ({
            deposit,
            days,
            reports,
            price: searchPrice(deposit, days, reports),
          })),
        ),
      ),
    }
  }),
  searchDeposits: action
    .meta(MINES)
    .input(z.object({ deposit: mine, days: searchChoice, reports: searchChoice }))
    .mutation(async ({ ctx, input }) =>
      done(await searchDeposits(ctx.actor, input.deposit, input.days, input.reports)),
    ),
  talkToGeologist: action
    .meta(MINES)
    .input(z.object({ phrase: z.enum(PHRASES) }))
    .mutation(({ ctx, input }) => talkToGeologist(ctx.actor, input.phrase)),
  dig: action
    .meta(MINES)
    .input(z.object({ deposit: mine, amount: rules.amount }))
    .mutation(async ({ ctx, input }) => done(await dig(ctx.actor, input.deposit, input.amount))),

  // --- kopalnia w Górach Migotliwych -------------------------------------------------
  mountainMine: page
    .meta(MOUNTAINS)
    .query(({ ctx: { me } }) => ({ alive: me.hp > 0, energy: Math.floor(me.energy) })),
  prospect: action
    .meta(MOUNTAINS)
    .input(z.object({ amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { message, tone } = await prospect(ctx.actor, input.amount)
      return done(message, { tone })
    }),

  // --- praca dla miasta i przytułek --------------------------------------------------
  cleanup: page.meta({ at: 'town' }).query(({ ctx: { me } }) => ({
    town: me.location as Town,
    wage: wage(me.level),
    energy: me.energy,
    step: WORK_STEP,
    alive: me.hp > 0,
  })),
  cleanCity: action
    .meta({ at: 'town' })
    .input(z.object({ amount: workEnergy }))
    .mutation(async ({ ctx: { actor }, input: { amount } }) => {
      actor.requireAlive('Nie możesz pracować, ponieważ jesteś martwy!')
      await actor.spendEnergy(amount, 'Nie masz tyle energii, aby pracować.')
      const earned = phpRound(wage(actor.row.level) * amount)
      await actor.earn(earned)
      return done(
        `Podczas pracy zużyłeś [b]${formatDecimal(amount)}[/b] energii i zarobiłeś ` +
          `[b]${formatNumber(earned)}[/b] sztuk złota.`,
      )
    }),

  poorhouse: page.meta(FARM).query(({ ctx: { me } }) => ({ price: POORHOUSE_PRICE_PER_LEVEL * me.level })),
  sleepInPoorhouse: action.meta(FARM).mutation(async ({ ctx: { actor, tx, req, res } }) => {
    await actor.pay(POORHOUSE_PRICE_PER_LEVEL * actor.row.level, 'Nie masz takiej ilości pieniędzy!')
    await fallAsleep(tx, actor.id, req, res)
    return done('Zostałeś pomyślnie wylogowany.')
  }),
})
