import { escapeBBCode, formatNumber, playerTag, rules } from '@orodlin/shared'
import { and, asc, desc, eq, isNull } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { addItem, addPotion, ownItem, ownPotion, removeItem, removePotion } from '../../core/inventory.ts'
import { describeItem } from '../../core/items.ts'
import { addLog } from '../../core/log.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { items, type Potion, players, potions, tribeMembers } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { buildingAction, buildingPage, type Membership } from './access.ts'
import { activeMemberIds, notifyTribe } from './service.ts'

async function fellowMember(tx: Tx, tribeId: number, playerId: number) {
  const [player] = await tx
    .select({ id: players.id, name: players.name })
    .from(tribeMembers)
    .innerJoin(players, eq(players.id, tribeMembers.playerId))
    .where(
      and(
        eq(tribeMembers.playerId, playerId),
        eq(tribeMembers.tribeId, tribeId),
        eq(tribeMembers.active, true),
      ),
    )
  return must(player, 'Ten gracz nie jest w twoim klanie!')
}

/** Komu można wydać rzecz; pusta lista dla osób bez uprawnień. */
async function recipients(tx: Executor, membership: Membership, allowed: boolean) {
  if (!allowed) return []
  const ids = await activeMemberIds(tx, membership.tribeId)
  const refs = await playerRefs(tx, ids)
  return ids.map((id) => refs.get(id)!)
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
      members: await recipients(db, membership, canGive),
    }
  }),

  donate: buildingAction('armory')
    .input(z.object({ itemId: rules.id, amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const item = await ownItem(tx, actor.id, input.itemId, 'backpack')
      const spec = await removeItem(tx, item, input.amount)
      await addItem(tx, { tribeId: membership.tribeId }, spec, { amount: input.amount })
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
      const spec = await removeItem(tx, item, input.amount)
      await addItem(tx, { ownerId: to.id }, spec, { amount: input.amount })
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

export const drugstoreRouter = router({
  overview: buildingPage('drugstore').query(async ({ ctx }) => {
    const { membership, db, me } = ctx
    const canGive = membership.can('drugstoreManage')
    return {
      canGive,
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
      members: await recipients(db, membership, canGive),
    }
  }),

  donate: buildingAction('drugstore')
    .input(z.object({ potionId: rules.id, amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const potion = await ownPotion(tx, actor.id, input.potionId)
      const spec = await removePotion(tx, potion, input.amount)
      await addPotion(tx, { tribeId: membership.tribeId }, spec, input.amount)
      const what = pieces(input.amount, describePotion(potion))
      await notifyTribe(
        tx,
        membership.tribeId,
        'drugstoreManage',
        `Gracz ${playerTag(actor)} dodał do apteki klanu: ${what}.`,
      )
      return done(`Dodałeś do apteki klanu: ${what}.`)
    }),

  give: buildingAction('drugstore')
    .input(z.object({ potionId: rules.id, amount: rules.amount, playerId: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      membership.require('drugstoreManage')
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
      await notifyTribe(
        tx,
        membership.tribeId,
        'drugstoreManage',
        `Gracz ${playerTag(actor)} przekazał z apteki graczowi ${playerTag(to)}: ${what}.`,
      )
      await addLog(tx, to.id, `Dostałeś od klanu: ${what}.`, 'tribe')
      return done(`Przekazałeś graczowi ${playerTag(to)}: ${what}.`)
    }),
})
