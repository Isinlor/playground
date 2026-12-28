import {
  ARMY_GOLD_PER_MERCENARY,
  ARMY_MISSIONS,
  ARMY_TRAVEL_SECONDS,
  type ArmyMission,
  armySize,
  escapeBBCode,
  generalCost,
  MERCENARY_COST,
  playerTag,
  rules,
  tribeLink,
} from '@orodlin/shared'
import { and, eq, inArray, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import { tribes } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { buildingAction, buildingPage } from './access.ts'
import { alliesOf, isLeadingArmy, storm } from './battle.ts'
import {
  addUp,
  armiesOf,
  armyStatus,
  bestGear,
  defenceOverview,
  freeGear,
  freeMercenaries,
  gearCount,
  settleReturned,
  takeGear,
} from './military.ts'
import { GEAR_TYPES, type TribeArmy, tribeArmies, tribeGear } from './schema.ts'
import { notifyTribe } from './service.ts'
import { payFromTribe, takeFromTribe, tribeStock } from './stock.ts'

const hqPage = buildingPage('headquarters').use(({ ctx, next }) => {
  ctx.membership.require('headquartersManage')
  return next()
})
const hqAction = buildingAction('headquarters').use(async ({ ctx, next }) => {
  ctx.membership.require('headquartersManage')
  await settleReturned(ctx.tx, ctx.membership.tribeId)
  return next()
})

const summary = (army: TribeArmy) => ({
  id: army.id,
  name: army.name,
  size: armySize(army.mercenaries).label,
  mission: army.mission,
  status: armyStatus(army),
  mercenaries: army.mercenaries,
  attack: army.attack,
  defence: army.defence,
  arrivesAt: army.arrivesAt,
})

async function tribeNames(tx: Executor, ids: number[]): Promise<Map<number, { id: number; name: string }>> {
  if (!ids.length) return new Map()
  const rows = await tx
    .select({ id: tribes.id, name: tribes.name })
    .from(tribes)
    .where(inArray(tribes.id, ids))
  return new Map(rows.map((row) => [row.id, row]))
}

/** Kwatera główna: zaciąg, obronność i operacje wojskowe. */
export const headquartersRouter = router({
  recruitment: hqPage.query(async ({ ctx }) => {
    const { tribe, tribeId } = ctx.membership
    const stock = await tribeStock(ctx.db, tribeId)
    return {
      generals: tribe.generals,
      nextGeneral: generalCost(tribe.generals),
      mercenaries: tribe.mercenaries,
      freeMercenaries: await freeMercenaries(ctx.db, tribeId),
      gold: stock.gold,
      mithril: stock.mithril,
    }
  }),

  /** Kupuje tylu dowódców, na ilu starcza zasobów klanu, najwyżej `amount`. */
  hireGenerals: hqAction
    .input(z.object({ amount: rules.amount.max(50, 'Klan nie potrzebuje aż tylu dowódców') }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const { tribeId, tribe } = membership
      let hired = 0
      while (hired < input.amount) {
        const cost = generalCost(tribe.generals + hired)
        const stock = await tribeStock(tx, tribeId)
        if (stock.gold < cost.gold || stock.mithril < cost.mithril) break
        await takeFromTribe(tx, tribeId, 'gold', cost.gold)
        await takeFromTribe(tx, tribeId, 'mithril', cost.mithril)
        hired++
      }
      if (!hired) fail('Klan nie ma dość złota i mithrilu, by zaciągnąć dowódcę.')
      await tx
        .update(tribes)
        .set({ generals: tribe.generals + hired })
        .where(eq(tribes.id, tribeId))
      await notifyTribe(
        tx,
        tribeId,
        'headquartersManage',
        `Gracz ${playerTag(actor)} zaciągnął do klanu dowódców: ${hired}.`,
      )
      return done(`Zaciągnąłeś dowódców: ${hired}.`)
    }),

  hireMercenaries: hqAction.input(z.object({ amount: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const { tribeId } = membership
    const stock = await tribeStock(tx, tribeId)
    const hired = Math.min(
      input.amount,
      Math.floor(stock.gold / MERCENARY_COST.gold),
      Math.floor(stock.mithril / MERCENARY_COST.mithril),
    )
    if (!hired) fail('Klan nie ma dość złota i mithrilu, by zaciągnąć najemnika.')
    await takeFromTribe(tx, tribeId, 'gold', hired * MERCENARY_COST.gold)
    await takeFromTribe(tx, tribeId, 'mithril', hired * MERCENARY_COST.mithril)
    await tx
      .update(tribes)
      .set({ mercenaries: sql`${tribes.mercenaries} + ${hired}` })
      .where(eq(tribes.id, tribeId))
    await notifyTribe(
      tx,
      tribeId,
      'headquartersManage',
      `Gracz ${playerTag(actor)} zaciągnął do klanu najemników: ${hired}.`,
    )
    return done(`Zaciągnąłeś najemników: ${hired}.`)
  }),

  defence: hqPage.query(async ({ ctx }) => {
    const { allies, ...overview } = await defenceOverview(ctx.db, ctx.membership.tribeId)
    const names = await tribeNames(
      ctx.db,
      allies.map(({ army }) => army.tribeId),
    )
    return {
      ...overview,
      allies: allies.map(({ army, support }) => ({
        id: army.id,
        name: army.name,
        tribe: names.get(army.tribeId)!,
        ...addUp([army, support]),
      })),
    }
  }),

  armies: hqPage.query(async ({ ctx }) => {
    const { db, membership } = ctx
    const own = await armiesOf(db, membership.tribeId)
    const names = await tribeNames(
      db,
      own.map((army) => army.targetTribeId),
    )
    return Promise.all(
      own.map(async (army) => {
        const allies = army.returning ? [] : await alliesOf(db, army)
        const ready = [army, ...allies].filter((one) => ['ready', 'stationed'].includes(armyStatus(one)))
        return {
          ...summary(army),
          password: army.password,
          target: names.get(army.targetTribeId)!,
          canAttack: armyStatus(army) === 'ready' && isLeadingArmy(army, allies),
          allies: allies.map(summary),
          joined: {
            mercenaries: ready.reduce((sum, one) => sum + one.mercenaries, 0),
            ...addUp(ready),
          },
        }
      }),
    )
  }),

  /** Dane do formularza nowej armii. */
  muster: hqPage.query(async ({ ctx }) => {
    const { tribeId, tribe } = ctx.membership
    const others = await ctx.db.select({ id: tribes.id, name: tribes.name }).from(tribes).orderBy(tribes.id)
    return {
      freeGenerals: Math.max(0, tribe.generals - (await armiesOf(ctx.db, tribeId)).length),
      freeMercenaries: await freeMercenaries(ctx.db, tribeId),
      weapons: gearCount(await freeGear(ctx.db, tribeId), 'weapon'),
      targets: others.filter(({ id }) => id !== tribeId),
    }
  }),

  createArmy: hqAction
    .input(
      z.object({
        mercenaries: rules.amount,
        name: rules.text(40, 'Nazwa armii'),
        password: z.string().trim().max(60).default(''),
        targetTribeId: rules.id,
        mission: z.enum(Object.keys(ARMY_MISSIONS) as [ArmyMission, ...ArmyMission[]]),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const { tribeId, tribe } = membership
      if (input.targetTribeId === tribeId) fail('Nie możesz wysłać armii do własnego klanu.')
      const target = must(
        (await tribeNames(tx, [input.targetTribeId])).get(input.targetTribeId),
        'Nie ma takiego klanu.',
      )
      const armies = await armiesOf(tx, tribeId)
      if (armies.length >= tribe.generals) fail('Nie posiadasz odpowiedniej liczby generałów.')
      if (armies.some((army) => army.targetTribeId === target.id && army.mission === input.mission)) {
        fail('Tylko jedna twoja armia może stacjonować w tym klanie lub go atakować.')
      }
      const gear = await freeGear(tx, tribeId)
      const weapons = gearCount(gear, 'weapon')
      if (!weapons) fail('Nie posiadasz broni, aby stworzyć armię.')
      const mercenaries = Math.min(input.mercenaries, await freeMercenaries(tx, tribeId), weapons)
      if (!mercenaries) fail('Nie masz wolnych najemników.')

      const size = armySize(mercenaries)
      const short = (what: string) => `Nie posiadasz wystarczającej ilości ${what}, aby wysłać armię!`
      await payFromTribe(tx, tribeId, { gold: ARMY_GOLD_PER_MERCENARY * mercenaries }, short('złota'))
      await payFromTribe(tx, tribeId, { mithril: size.mithril }, short('mithrilu'))

      const equipment = GEAR_TYPES.map((type) => ({ type, ...bestGear(gear, type, mercenaries) }))
      const power = (type: string) => equipment.find((part) => part.type === type)!.power
      const [army] = await tx
        .insert(tribeArmies)
        .values({
          tribeId,
          targetTribeId: target.id,
          name: input.name,
          password: input.password || `${input.name}${rng.int(1, 100)}`,
          mission: input.mission,
          mercenaries,
          attack: mercenaries + power('weapon'),
          defence: mercenaries + power('armor') + power('helmet') + power('shield') + power('legs'),
          arrivesAt: new Date(Date.now() + ARMY_TRAVEL_SECONDS * 1000),
        })
        .returning()
      for (const { taken } of equipment) {
        if (!taken.length) continue
        await takeGear(tx, tribeId, taken)
        await tx.insert(tribeGear).values(taken.map((pile) => ({ ...pile, tribeId, armyId: army!.id })))
      }
      const name = escapeBBCode(input.name)
      await notifyTribe(
        tx,
        tribeId,
        'headquartersManage',
        `Gracz ${playerTag(actor)} wysłał armię [b]${name}[/b] (${mercenaries} najemników) do klanu ${tribeLink(target)}: ${ARMY_MISSIONS[input.mission].toLowerCase()}.`,
      )
      return done(`Stworzyłeś nową armię: ${name} (${size.label}, ${mercenaries} najemników).`)
    }),

  retreat: hqAction.input(z.object({ armyId: rules.id })).mutation(async ({ ctx, input }) => {
    const { tx, membership } = ctx
    const army = await ownArmy(tx, membership.tribeId, input.armyId)
    if (army.returning) fail('Ta armia już wraca do domu.')
    const travelMs = ARMY_TRAVEL_SECONDS * 1000
    const left = Math.max(0, army.arrivesAt.getTime() - Date.now())
    // Zawrócona z drogi wraca tak długo, jak długo szła.
    await tx
      .update(tribeArmies)
      .set({ returning: true, arrivesAt: new Date(Date.now() + travelMs - left) })
      .where(eq(tribeArmies.id, army.id))
    return done('Wycofałeś swoją armię.')
  }),

  attack: hqAction.input(z.object({ armyId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const army = await ownArmy(tx, membership.tribeId, input.armyId)
    if (armyStatus(army) !== 'ready') fail('Ta armia nie dotarła jeszcze pod wrogi klan.')
    if (!isLeadingArmy(army, await alliesOf(tx, army))) {
      fail('Rozkaz do ataku wydaje klan, którego armia dotarła na miejsce jako pierwsza.')
    }
    const { message, tone } = await storm(tx, actor, army)
    return done(message, { tone })
  }),
})

async function ownArmy(tx: Executor, tribeId: number, armyId: number): Promise<TribeArmy> {
  const [army] = await tx
    .select()
    .from(tribeArmies)
    .where(and(eq(tribeArmies.id, armyId), eq(tribeArmies.tribeId, tribeId)))
    .for('update')
  return must(army, 'Nie ma takiej armii.')
}
