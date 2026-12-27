import {
  affordableImprovement,
  beastPrice,
  beastStats,
  type CharacterClass,
  escapeBBCode,
  formatNumber,
  improvementCost,
  isWorthyTarget,
  machinePlaces,
  OUTPOST_ATTACKS_PER_RESET,
  OUTPOST_BONUS_LIMITS,
  OUTPOST_BONUSES,
  OUTPOST_FREE_BONUS,
  OUTPOST_MACHINES,
  OUTPOST_PRICE,
  OUTPOST_TROOPS,
  OUTPOST_UNITS,
  type OutpostBonus,
  type OutpostImprovement,
  type OutpostUnit,
  outpostMorale,
  outpostUpkeep,
  RESOURCE_LABELS,
  type Resource,
  rules,
  specialPlaces,
  troopPlaces,
  VETERAN_PRICE,
  VETERAN_SLOT_KEYS,
  VETERAN_SLOTS,
  type VeteranSlot,
  veteranItemPower,
} from '@orodlin/shared'
import { and, asc, between, desc, eq, ilike, inArray, isNull, lt, max, ne, or, sql } from 'drizzle-orm'
import { z } from 'zod'
import { resourcesOf, tribeOf } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { ownItem, removeItem } from '../../core/inventory.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { rng } from '../../core/rng.ts'
import { items, tribeMembers, tribes } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Tx } from '../../db/client.ts'
import { coresForOutpost, moveCore, speciesName } from '../cores/service.ts'
import { type Outpost, outpostBeasts, outposts, outpostVeteranGear, outpostVeterans } from './schema.ts'
import { beastsOf, findOutpost, lockOutpost, requireOutpost, updateOutpost, veteransOf } from './service.ts'
import { raid } from './war.ts'

const NOT_ENOUGH_GOLD = 'Nie masz tyle sztuk złota!'
const AT_OUTPOST = { at: ['altara', 'ardulith'] } as const
/** Martwy dowódca może tylko przeglądać raporty. */
const ALIVE = { alive: true } as const

const outpostPage = page
  .meta(AT_OUTPOST)
  .use(async ({ ctx, next }) => next({ ctx: { outpost: await requireOutpost(ctx.db, ctx.me.id) } }))
const outpostAction = action
  .meta(AT_OUTPOST)
  .use(async ({ ctx, next }) => next({ ctx: { outpost: await lockOutpost(ctx.tx, ctx.actor.id) } }))
const livePage = outpostPage.meta(ALIVE)
const liveAction = outpostAction.meta(ALIVE)

const CLASS_BONUSES: Record<CharacterClass, Partial<Outpost>> = {
  warrior: { attackBonus: 3, defenceBonus: 2 },
  barbarian: { attackBonus: 5 },
  rogue: { lossesBonus: 5 },
  mage: { upkeepBonus: 5 },
  artisan: { taxBonus: 5 },
}
const bonusOf = (outpost: Outpost, bonus: OutpostBonus): number => outpost[`${bonus}Bonus`]
const BONUS_KEYS = Object.keys(OUTPOST_BONUSES) as [OutpostBonus, ...OutpostBonus[]]
/** Ile punktów premii pozwala jeszcze rozdać umiejętność dowodzenia. */
const spareBonus = (outpost: Outpost, leadership: number): number =>
  Math.max(
    0,
    Math.floor(
      leadership + OUTPOST_FREE_BONUS - BONUS_KEYS.reduce((sum, key) => sum + bonusOf(outpost, key), 0),
    ),
  )

const freePlaces = (outpost: Outpost) => ({
  troops: Math.max(0, troopPlaces(outpost.size) - outpost.warriors - outpost.archers),
  machines: Math.max(0, machinePlaces(outpost.size) - outpost.barricades - outpost.catapults),
  specials: Math.max(0, specialPlaces(outpost.size) - outpost.lairs - outpost.barracks),
})
/** Najwyżej tylu żołnierzy przynosi z jednej wyprawy po tyle sztuk złota. */
const taxRollLimit = (size: number) => Math.ceil(Math.log10(2 * size + 1) + 1)

const describeCost = (cost: { gold: number; resources: Partial<Record<Resource, number>> }): string =>
  [
    `${formatNumber(cost.gold)} sztuk złota`,
    ...Object.entries(cost.resources)
      .filter(([, amount]) => amount > 0)
      .map(([name, amount]) => `${formatNumber(amount)} × ${RESOURCE_LABELS[name as Resource]}`),
  ].join(', ')
const IMPROVED: Record<OutpostImprovement, string> = {
  size: 'Powiększyłeś swą strażnicę do rozmiaru',
  lairs: 'Zwiększyłeś ilość legowisk do',
  barracks: 'Zwiększyłeś ilość kwater do',
}
const improvementKind = z.enum(['size', 'lairs', 'barracks'])
const unitAmount = z.number().int().min(0).max(1_000_000).default(0)

const veteranName = rules.text(20, 'Imię weterana')
const slotItems = z.partialRecord(
  z.enum(VETERAN_SLOT_KEYS as [VeteranSlot, ...VeteranSlot[]]),
  rules.id.nullable(),
)

/** Zdejmuje z plecaka po sztuce wybranego ekwipunku i wręcza ją weteranowi. */
async function equipVeteran(
  tx: Tx,
  playerId: number,
  veteranId: number,
  gear: z.infer<typeof slotItems>,
): Promise<void> {
  for (const slot of VETERAN_SLOT_KEYS) {
    const itemId = gear[slot]
    if (itemId === undefined) continue
    await tx
      .delete(outpostVeteranGear)
      .where(and(eq(outpostVeteranGear.veteranId, veteranId), eq(outpostVeteranGear.slot, slot)))
    if (itemId === null) continue
    const item = await ownItem(tx, playerId, itemId, 'backpack')
    if (item.type !== VETERAN_SLOTS[slot].item) fail('Ten przedmiot nie pasuje w to miejsce.')
    await removeItem(tx, item, 1)
    await tx
      .insert(outpostVeteranGear)
      .values({ veteranId, slot, itemName: item.name, power: veteranItemPower(item) })
  }
}

export const outpostsRouter = router({
  gate: page.meta(AT_OUTPOST).query(async ({ ctx }) => ({
    owned: (await findOutpost(ctx.db, ctx.me.id)) !== null,
  })),

  buy: action.meta({ ...AT_OUTPOST, ...ALIVE }).mutation(async ({ ctx }) => {
    const { actor, tx } = ctx
    if (await findOutpost(tx, actor.id)) fail('Posiadasz już strażnicę!')
    await actor.pay(OUTPOST_PRICE, `Nie stać cię, potrzebujesz ${OUTPOST_PRICE} sztuk złota!`)
    await tx
      .insert(outposts)
      .values({ playerId: actor.id, ...(actor.row.class ? CLASS_BONUSES[actor.row.class] : {}) })
    return done(`Za ${OUTPOST_PRICE} sztuk złota wykupiłeś kawałek ziemi i postawiłeś na nim strażnicę.`)
  }),

  headquarters: outpostPage.query(async ({ ctx }) => {
    const { outpost, me, db } = ctx
    const beasts = await beastsOf(db, me.id)
    const veterans = await veteransOf(db, me.id)
    const sum = (list: { attack: number; defence: number }[]) => ({
      count: list.length,
      attack: list.reduce((total, one) => total + one.attack, 0),
      defence: list.reduce((total, one) => total + one.defence, 0),
    })
    const { playerId: _playerId, ...state } = outpost
    return {
      ...state,
      free: freePlaces(outpost),
      maxLairs: Math.max(outpost.lairs, specialPlaces(outpost.size) - outpost.barracks),
      maxBarracks: Math.max(outpost.barracks, specialPlaces(outpost.size) - outpost.lairs),
      beasts: { ...sum(beasts), morale: beasts.reduce((total, beast) => total + beast.morale, 0) },
      veterans: sum(veterans),
      moraleName: outpostMorale(outpost.morale),
      upkeep: outpostUpkeep(outpost, beasts.length + veterans.length, outpost.upkeepBonus),
      leadership: me.leadership,
      spareBonus: spareBonus(outpost, me.leadership),
    }
  }),

  addBonus: outpostAction
    .input(z.object({ bonus: z.enum(BONUS_KEYS), by: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, outpost } = ctx
      if (input.by > spareBonus(outpost, actor.row.leadership)) {
        fail('Twoja umiejętność dowodzenia nie pozwala na tak dużą premię.')
      }
      const current = bonusOf(outpost, input.bonus)
      const next = Math.min(current + input.by, OUTPOST_BONUS_LIMITS[input.bonus] ?? Number.POSITIVE_INFINITY)
      if (next <= current) fail('Osiągnąłeś już maksymalny poziom tej premii.')
      await updateOutpost(tx, actor.id, { [`${input.bonus}Bonus`]: next })
      return done('Premia dodana.')
    }),

  taxes: livePage.query(({ ctx }) => ({
    turns: Math.floor(ctx.outpost.turns),
    soldiers: ctx.outpost.warriors + ctx.outpost.archers,
  })),

  collectTaxes: liveAction.input(z.object({ times: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx, outpost } = ctx
    const times = Math.min(input.times, Math.floor(outpost.turns))
    if (times < 1) fail('Poczekaj do następnego resetu.')
    const soldiers = outpost.warriors + outpost.archers
    if (!soldiers) fail('Nie masz żołnierzy, aby zbierali podatki!')
    const limit = taxRollLimit(outpost.size)
    let perSoldier = 0
    for (let i = 0; i < times; i++) perSoldier += rng.int(1, limit)
    const gold = Math.ceil((perSoldier * soldiers * (100 + outpost.taxBonus)) / 100)
    await updateOutpost(tx, actor.id, { gold: outpost.gold + gold, turns: outpost.turns - times })
    const experience = times / 100
    await actor.raise('leadership', experience)
    return done(
      `Twoi żołnierze wyruszyli po daniny z wiosek (razy: ${times}) i zebrali w ten sposób ${formatNumber(gold)} sztuk złota. Uzyskałeś bonus ${String(experience).replace('.', ',')} do umiejętności dowodzenia.`,
    )
  }),

  treasury: livePage.query(({ ctx }) => ({ gold: ctx.outpost.gold, mine: ctx.me.gold })),

  deposit: liveAction.input(z.object({ amount: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx, outpost } = ctx
    await actor.pay(input.amount, NOT_ENOUGH_GOLD)
    await updateOutpost(tx, actor.id, { gold: outpost.gold + input.amount })
    return done(`Dodałeś ${formatNumber(input.amount)} sztuk złota do strażnicy.`)
  }),

  /** Za dwie sztuki złota ze strażnicy dostaje się jedną do ręki. */
  withdraw: liveAction.input(z.object({ amount: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx, outpost } = ctx
    if (input.amount > outpost.gold) fail(NOT_ENOUGH_GOLD)
    const inHand = Math.floor(input.amount / 2)
    if (!inHand) fail('Za jedną sztukę złota ze strażnicy nie dostaniesz nic do ręki.')
    await updateOutpost(tx, actor.id, { gold: outpost.gold - input.amount })
    await actor.earn(inHand)
    return done(
      `Zamieniłeś ${formatNumber(input.amount)} sztuk złota ze strażnicy na ${formatNumber(inHand)} sztuk złota do ręki.`,
    )
  }),

  armoury: livePage.query(async ({ ctx }) => {
    const { outpost, me, db } = ctx
    const resources = await resourcesOf(db, me.id)
    const free = freePlaces(outpost)
    const affordable = (kind: OutpostImprovement, limit?: number) =>
      affordableImprovement(kind, outpost[kind], outpost.gold, resources, limit)
    const { size, gold, lairs, barracks } = outpost
    const { mithril, pine, crystal, adamantium, meteor } = resources
    return {
      size,
      gold,
      lairs,
      barracks,
      resources: { mithril, pine, crystal, adamantium, meteor },
      free,
      affordable: {
        size: affordable('size'),
        lairs: affordable('lairs', free.specials),
        barracks: affordable('barracks', free.specials),
      },
    }
  }),

  improve: liveAction
    .input(z.object({ kind: improvementKind, by: rules.amount.max(100_000) }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, outpost } = ctx
      const { kind } = input
      const { specials } = freePlaces(outpost)
      if (kind !== 'size' && !specials) {
        fail('Posiadasz maksymalną ilość Kwater Weteranów i Legowisk Bestii. Zacznij od rozbudowy strażnicy.')
      }
      const by = kind === 'size' ? input.by : Math.min(input.by, specials)
      const cost = improvementCost(kind, outpost[kind], by)
      const needed = `Nie stać cię na to. Potrzebujesz: ${describeCost(cost)}.`
      if (cost.gold > outpost.gold) fail(needed)
      for (const [name, amount] of Object.entries(cost.resources)) {
        await actor.take(name as Resource, amount, needed)
      }
      const next = outpost[kind] + by
      await updateOutpost(tx, actor.id, { gold: outpost.gold - cost.gold, [kind]: next })
      return done(`${IMPROVED[kind]} ${next} (+${by}). Zapłaciłeś: ${describeCost(cost)}.`)
    }),

  /** Zamówienie realizowane po kolei, dopóki starcza miejsca i złota w skarbcu. */
  hire: liveAction
    .input(
      z.object({
        warriors: unitAmount,
        archers: unitAmount,
        barricades: unitAmount,
        catapults: unitAmount,
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, outpost } = ctx
      const free = freePlaces(outpost)
      const patch: Partial<Record<OutpostUnit, number>> = {}
      const bought: string[] = []
      let { gold } = outpost
      const order = (units: readonly OutpostUnit[], places: number) => {
        let left = places
        for (const unit of units) {
          const { price, label } = OUTPOST_UNITS[unit]
          const count = Math.min(input[unit], left, Math.floor(gold / price))
          left -= count
          gold -= count * price
          patch[unit] = outpost[unit] + count
          bought.push(`${formatNumber(count)} ${label}`)
        }
      }
      order(OUTPOST_TROOPS, free.troops)
      order(OUTPOST_MACHINES, free.machines)
      const spent = outpost.gold - gold
      if (!spent) fail('Brakuje złota w skarbcu strażnicy lub miejsca na takie wojska.')
      await updateOutpost(tx, actor.id, { ...patch, gold })
      return done(
        `Dokupiłeś wojska do strażnicy, wydając ${formatNumber(spent)} złota na: ${bought.join(', ')}.`,
      )
    }),

  scouting: outpostPage
    .input(
      z.object({
        from: rules.amount.optional(),
        to: rules.amount.optional(),
        ownerId: rules.id.optional(),
        tribe: z.string().trim().max(100).default(''),
        onlyAvailable: z.boolean().default(false),
        skipMyTribe: z.boolean().default(false),
      }),
    )
    .query(async ({ ctx, input }) => {
      const { db, me, outpost } = ctx
      const myTribe = await tribeOf(db, me.id)
      const [largest] = await db.select({ size: max(outposts.size) }).from(outposts)
      const rows = await db
        .select({
          playerId: outposts.playerId,
          size: outposts.size,
          attacks: outposts.attacks,
          tribeId: tribes.id,
          tribeName: tribes.name,
        })
        .from(outposts)
        .leftJoin(
          tribeMembers,
          and(eq(tribeMembers.playerId, outposts.playerId), eq(tribeMembers.active, true)),
        )
        .leftJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
        .where(
          and(
            ne(outposts.playerId, me.id),
            between(outposts.size, input.from ?? 1, input.to ?? largest!.size!),
            input.ownerId === undefined ? undefined : eq(outposts.playerId, input.ownerId),
            input.tribe ? ilike(tribes.name, `%${input.tribe.replace(/[\\%_]/g, '\\$&')}%`) : undefined,
            input.onlyAvailable
              ? and(
                  lt(outposts.attacks, OUTPOST_ATTACKS_PER_RESET),
                  sql`${outposts.size} * 2 >= ${outpost.size}`,
                )
              : undefined,
            input.skipMyTribe && myTribe !== null ? or(isNull(tribes.id), ne(tribes.id, myTribe)) : undefined,
          ),
        )
        .orderBy(desc(outposts.size), asc(outposts.playerId))
        .limit(500)
      const refs = await playerRefs(
        db,
        rows.map((row) => row.playerId),
      )
      return {
        largest: largest!.size!,
        outposts: rows.map(({ playerId, size, attacks, tribeId, tribeName }) => ({
          size,
          owner: refs.get(playerId)!,
          tribe: tribeId === null ? null : { id: tribeId, name: tribeName! },
          canAttack:
            attacks < OUTPOST_ATTACKS_PER_RESET &&
            isWorthyTarget(outpost.size, size) &&
            (tribeId === null || tribeId !== myTribe),
        })),
      }
    }),

  staff: livePage.query(({ ctx }) => ({
    turns: Math.floor(ctx.outpost.turns),
    fatigue: ctx.outpost.fatigue,
  })),

  attack: liveAction
    .input(z.object({ ownerId: rules.id, times: z.number().int().min(1).max(OUTPOST_ATTACKS_PER_RESET) }))
    .mutation(async ({ ctx, input }) => {
      const { message, ...result } = await raid(ctx.tx, ctx.actor, input.ownerId, input.times)
      return done(message, result)
    }),

  beasts: livePage.query(async ({ ctx }) => ({
    lairs: ctx.outpost.lairs,
    gold: ctx.outpost.gold,
    beasts: await beastsOf(ctx.db, ctx.me.id),
    cores: (await coresForOutpost(ctx.db, ctx.me.id)).map((core) => ({
      id: core.id,
      name: `${speciesName(core.speciesId)} ${core.name}`.trim(),
      onSale: core.onSale,
      price: beastPrice(core.speciesId),
      ...beastStats(core),
    })),
  })),

  addBeast: liveAction.input(z.object({ coreId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx, outpost } = ctx
    if ((await beastsOf(tx, actor.id)).length >= outpost.lairs) fail('Nie masz legowisk na kolejne bestie!')
    const core = must(
      (await coresForOutpost(tx, actor.id)).find(({ id }) => id === input.coreId),
      'To nie twój chowaniec!',
    )
    if (core.onSale) fail('Nie możesz dodać do strażnicy tego chowańca, jest wystawiony na rynku!')
    const price = beastPrice(core.speciesId)
    if (price > outpost.gold) fail('Nie masz dość pieniędzy!')
    const stats = beastStats(core)
    const name = `${speciesName(core.speciesId)} ${core.name}`.trim()
    await tx.insert(outpostBeasts).values({ playerId: actor.id, coreId: core.id, name, ...stats })
    await moveCore(tx, core.id, 'outpost')
    await updateOutpost(tx, actor.id, { gold: outpost.gold - price })
    return done(
      `Dodałeś bestię: [b]${escapeBBCode(name)}[/b] o sile ${stats.attack} i obronie ${stats.defence}. Wydałeś na to ${price} sztuk złota. Bestia redukuje morale przeciwnika o ${stats.morale}.`,
    )
  }),

  removeBeast: liveAction.input(z.object({ beastId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const [beast] = await tx
      .delete(outpostBeasts)
      .where(and(eq(outpostBeasts.id, input.beastId), eq(outpostBeasts.playerId, actor.id)))
      .returning()
    const { coreId, name } = must(beast, 'Nie masz takiej bestii w strażnicy.')
    await moveCore(tx, coreId, 'glade')
    return done(`[b]${escapeBBCode(name)}[/b] wraca ze strażnicy na polanę.`)
  }),

  veterans: livePage.query(async ({ ctx }) => ({
    barracks: ctx.outpost.barracks,
    gold: ctx.outpost.gold,
    veterans: await veteransOf(ctx.db, ctx.me.id),
    backpack: (
      await ctx.db
        .select()
        .from(items)
        .where(
          and(
            eq(items.ownerId, ctx.me.id),
            eq(items.place, 'backpack'),
            inArray(items.type, [...new Set(VETERAN_SLOT_KEYS.map((slot) => VETERAN_SLOTS[slot].item))]),
          ),
        )
        .orderBy(asc(items.name), desc(items.power))
    ).map((item) => ({
      id: item.id,
      type: item.type,
      name: item.name,
      amount: item.amount,
      power: veteranItemPower(item),
    })),
  })),

  addVeteran: liveAction
    .input(z.object({ name: veteranName, gear: slotItems.default({}) }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, outpost } = ctx
      if (outpost.gold < VETERAN_PRICE) fail('Nie masz dość pieniędzy!')
      if ((await veteransOf(tx, actor.id)).length >= outpost.barracks) {
        fail('Nie posiadasz wolnych Kwater Weteranów.')
      }
      const [veteran] = await tx
        .insert(outpostVeterans)
        .values({ playerId: actor.id, name: input.name })
        .returning()
      await equipVeteran(tx, actor.id, veteran!.id, input.gear)
      await updateOutpost(tx, actor.id, { gold: outpost.gold - VETERAN_PRICE })
      return done(`Dodałeś do strażnicy weterana za ${VETERAN_PRICE} sztuk złota.`)
    }),

  /** `null` zdejmuje element wyposażenia; zdjęty ekwipunek przepada. */
  editVeteran: liveAction
    .input(z.object({ veteranId: rules.id, name: veteranName, gear: slotItems.default({}) }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const [veteran] = await tx
        .update(outpostVeterans)
        .set({ name: input.name })
        .where(and(eq(outpostVeterans.id, input.veteranId), eq(outpostVeterans.playerId, actor.id)))
        .returning()
      await equipVeteran(tx, actor.id, must(veteran, 'To nie twój weteran.').id, input.gear)
      return done('Zmodyfikowałeś ekwipunek weterana.')
    }),
})
