import { escapeBBCode, formatNumber, playerTag, rules } from '@orodlin/shared'
import { and, asc, desc, eq, isNull, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { addPotion, type Owner, ownItem, ownPotion, removeItem, removePotion } from '../../core/inventory.ts'
import { describeItem } from '../../core/items.ts'
import { addLog } from '../../core/log.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { type Item, items, type Potion, players, potions, tribeMembers } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { buildingAction, buildingPage } from './access.ts'
import { notifyTribe } from './service.ts'

/** Obdarować można klanowicza, a także kandydata, który dopiero czeka na przyjęcie. */
async function fellowMember(tx: Tx, tribeId: number, playerId: number) {
  const [player] = await tx
    .select({ id: players.id, name: players.name })
    .from(tribeMembers)
    .innerJoin(players, eq(players.id, tribeMembers.playerId))
    .where(and(eq(tribeMembers.playerId, playerId), eq(tribeMembers.tribeId, tribeId)))
  return must(player, 'Ten gracz nie jest w twoim klanie!')
}

/** Komu można wydać rzecz: klanowicze i kandydaci. */
async function recipients(tx: Executor, tribeId: number) {
  const rows = await tx
    .select({ playerId: tribeMembers.playerId })
    .from(tribeMembers)
    .where(eq(tribeMembers.tribeId, tribeId))
    .orderBy(desc(tribeMembers.active), asc(tribeMembers.joinedAt), asc(tribeMembers.playerId))
  const refs = await playerRefs(
    tx,
    rows.map(({ playerId }) => playerId),
  )
  return rows.map(({ playerId }) => refs.get(playerId)!)
}

/** Zbrojownia nie patrzy na te cechy: rzecz dołożona do stosu przejmuje je po leżących już na nim. */
const STACK_KEYS = [
  'name',
  'type',
  'power',
  'agilityPenalty',
  'speedBonus',
  'durability',
  'maxDurability',
  'reinforced',
  'poison',
] as const
/**
 * Przekłada rzecz między graczem a klanem. Rzecz, która przeszła przez klan, jest warta 1 sztukę złota.
 * Kołczany dołożone do takich samych zlewają się w jeden, więc oddane naraz tracą wszystkie poza jednym.
 */
async function moveItem(tx: Tx, owner: Owner, item: Item, amount: number): Promise<void> {
  const spec = { ...(await removeItem(tx, item, amount)), value: 1 }
  const [stack] = await tx
    .select({ id: items.id })
    .from(items)
    .where(
      and(
        'ownerId' in owner
          ? and(eq(items.ownerId, owner.ownerId), eq(items.place, 'backpack'), eq(items.value, 1))
          : eq(items.tribeId, owner.tribeId),
        item.poisonKind ? eq(items.poisonKind, item.poisonKind) : isNull(items.poisonKind),
        ...STACK_KEYS.map((key) => eq(items[key], item[key] as never)),
      ),
    )
    .limit(1)
    .for('update')
  if (!stack) await tx.insert(items).values({ ...spec, ...owner, amount })
  else
    await tx
      .update(items)
      .set(
        item.type === 'arrows'
          ? { durability: sql`${items.durability} + ${item.durability}` }
          : { amount: sql`${items.amount} + ${amount}` },
      )
      .where(eq(items.id, stack.id))
}

const describePotion = (potion: Pick<Potion, 'name' | 'power'>): string =>
  `[b]${escapeBBCode(potion.name)}[/b] (moc: ${potion.power})`
const pieces = (amount: number, what: string): string => `${formatNumber(amount)} szt. ${what}`

export const armoryRouter = router({
  overview: buildingPage('armory').query(async ({ ctx }) => {
    const { membership, db, me } = ctx
    const canGive = membership.can('armoryManage')
    return {
      canGive,
      items: await db
        .select()
        .from(items)
        .where(eq(items.tribeId, membership.tribeId))
        .orderBy(asc(items.type), desc(items.power), asc(items.name)),
      backpack: await db
        .select()
        .from(items)
        .where(and(eq(items.ownerId, me.id), eq(items.place, 'backpack')))
        .orderBy(asc(items.name), desc(items.power)),
      members: canGive ? await recipients(db, membership.tribeId) : [],
    }
  }),

  donate: buildingAction('armory')
    .input(z.object({ itemId: rules.id, amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const item = await ownItem(tx, actor.id, input.itemId, 'backpack')
      await moveItem(tx, { tribeId: membership.tribeId }, item, input.amount)
      const what = pieces(input.amount, describeItem(item))
      await notifyTribe(
        tx,
        membership.tribeId,
        'armoryManage',
        `Gracz ${playerTag(actor)} dodał do zbrojowni klanu: ${what}.`,
      )
      return done(`Dodałeś do zbrojowni klanu: ${what}.`)
    }),

  give: buildingAction('armory')
    .input(z.object({ itemId: rules.id, amount: rules.amount, playerId: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      membership.require('armoryManage')
      const to = await fellowMember(tx, membership.tribeId, input.playerId)
      const [item] = await tx
        .select()
        .from(items)
        .where(and(eq(items.id, input.itemId), eq(items.tribeId, membership.tribeId)))
        .for('update')
      if (!item || item.amount < input.amount) return fail('Klan nie ma tylu przedmiotów!')
      await moveItem(tx, { ownerId: to.id }, item, input.amount)
      const what = pieces(input.amount, describeItem(item))
      await notifyTribe(
        tx,
        membership.tribeId,
        'armoryManage',
        `Gracz ${playerTag(actor)} przekazał ze zbrojowni graczowi ${playerTag(to)}: ${what}.`,
      )
      await addLog(tx, to.id, `Dostałeś od klanu: ${what}.`, 'tribe')
      return done(`Przekazałeś graczowi ${playerTag(to)}: ${what}.`)
    }),
})

/** Do apteki wchodzą tylko ci, którzy mogą nią zarządzać; nawet mikstury oddają przez nich. */
const pharmacistPage = buildingPage('drugstore').use(({ ctx, next }) => {
  ctx.membership.require('drugstoreManage')
  return next()
})
const pharmacistAction = buildingAction('drugstore').use(({ ctx, next }) => {
  ctx.membership.require('drugstoreManage')
  return next()
})

export const drugstoreRouter = router({
  overview: pharmacistPage.query(async ({ ctx }) => {
    const { membership, db, me } = ctx
    return {
      potions: await db
        .select()
        .from(potions)
        .where(eq(potions.tribeId, membership.tribeId))
        .orderBy(asc(potions.name), desc(potions.power)),
      backpack: await db
        .select()
        .from(potions)
        .where(and(eq(potions.ownerId, me.id), isNull(potions.marketPrice)))
        .orderBy(asc(potions.name), desc(potions.power)),
      members: await recipients(db, membership.tribeId),
    }
  }),

  donate: pharmacistAction
    .input(z.object({ potionId: rules.id, amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const potion = await ownPotion(tx, actor.id, input.potionId)
      const spec = await removePotion(tx, potion, input.amount)
      await addPotion(tx, { tribeId: membership.tribeId }, spec, input.amount)
      const what = pieces(input.amount, describePotion(potion))
      return done(`Dodałeś do apteki klanu: ${what}.`)
    }),

  give: pharmacistAction
    .input(z.object({ potionId: rules.id, amount: rules.amount, playerId: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const { tx, membership } = ctx
      const to = await fellowMember(tx, membership.tribeId, input.playerId)
      const [potion] = await tx
        .select()
        .from(potions)
        .where(and(eq(potions.id, input.potionId), eq(potions.tribeId, membership.tribeId)))
        .for('update')
      if (!potion || potion.amount < input.amount) return fail('Klan nie ma tylu mikstur tego typu!')
      const spec = await removePotion(tx, potion, input.amount)
      await addPotion(tx, { ownerId: to.id }, spec, input.amount)
      const what = pieces(input.amount, describePotion(potion))
      await addLog(tx, to.id, `Dostałeś od klanu: ${what}.`, 'tribe')
      return done(`Przekazałeś graczowi ${playerTag(to)}: ${what}.`)
    }),
})
