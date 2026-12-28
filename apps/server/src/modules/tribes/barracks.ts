import { BARRACKS_PLACES_PER_LEVEL, plural, rules } from '@orodlin/shared'
import { and, asc, count, eq, inArray, ne } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { ownItem, removeItem } from '../../core/inventory.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { items, tribeBuildings, tribeMembers } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { publicClass } from '../character/service.ts'
import { buildingAction, buildingPage } from './access.ts'
import { fighters, freeGear, storeGear } from './military.ts'
import { GEAR_TYPES, type GearType } from './schema.ts'

const chosenMembers = z.object({
  playerIds: z.array(rules.id).min(1, 'Zaznacz przynajmniej jednego klanowicza.').max(1000),
})

async function moveMembers(tx: Tx, tribeId: number, playerIds: number[], inBarracks: boolean) {
  return tx
    .update(tribeMembers)
    .set({ inBarracks })
    .where(
      and(
        eq(tribeMembers.tribeId, tribeId),
        eq(tribeMembers.active, true),
        ne(tribeMembers.inBarracks, inBarracks),
        inArray(tribeMembers.playerId, playerIds),
      ),
    )
    .returning({ playerId: tribeMembers.playerId })
}
/** Podczas rozbudowy koszar ich ostatnie skrzydło stoi puste. */
async function barracksPlaces(tx: Executor, tribeId: number): Promise<number> {
  const [row] = await tx
    .select()
    .from(tribeBuildings)
    .where(and(eq(tribeBuildings.tribeId, tribeId), eq(tribeBuildings.type, 'barracks')))
  const level = row ? row.amount - (row.finished ? 0 : 1) : 0
  return level * BARRACKS_PLACES_PER_LEVEL
}
const members = (total: number) => `${total} ${plural(total, 'klanowicza', 'klanowiczów', 'klanowiczów')}`

/** Koszary: lista gotowych do walki; w bitwie klanów i tak biorą udział wszyscy klanowicze. */
export const barracksRouter = router({
  overview: buildingPage('barracks').query(async ({ ctx }) => {
    const { membership, db } = ctx
    const roster = await fighters(db, membership.tribeId)
    const refs = await playerRefs(
      db,
      roster.map((member) => member.id),
    )
    return {
      canManage: membership.can('barracksManage'),
      places: await barracksPlaces(db, membership.tribeId),
      members: await Promise.all(
        roster.map(async (member) => ({
          ...member,
          class: await publicClass(db, member),
          player: refs.get(member.id)!,
        })),
      ),
    }
  }),

  add: buildingAction('barracks')
    .input(chosenMembers)
    .mutation(async ({ ctx, input }) => {
      const { tx, membership } = ctx
      membership.require('barracksManage')
      const moved = await moveMembers(tx, membership.tribeId, input.playerIds, true)
      if (!moved.length) fail('Zaznaczeni klanowicze są już w koszarach.')
      const [occupied] = await tx
        .select({ total: count() })
        .from(tribeMembers)
        .where(and(eq(tribeMembers.tribeId, membership.tribeId), eq(tribeMembers.inBarracks, true)))
      if (occupied!.total > (await barracksPlaces(tx, membership.tribeId))) {
        fail('Koszary nie pomieszczą więcej graczy.')
      }
      return done(`Skierowałeś do koszar ${members(moved.length)}.`)
    }),

  remove: buildingAction('barracks')
    .input(chosenMembers)
    .mutation(async ({ ctx, input }) => {
      const { tx, membership } = ctx
      membership.require('barracksManage')
      const moved = await moveMembers(tx, membership.tribeId, input.playerIds, false)
      if (!moved.length) fail('Zaznaczonych klanowiczów nie ma w koszarach.')
      return done(`Zwolniłeś z koszar ${members(moved.length)}.`)
    }),
})

const isGear = (type: string): type is GearType => (GEAR_TYPES as readonly string[]).includes(type)

/** Magazyn wojskowy: sprzęt oddany najemnikom na zawsze. */
export const storageRouter = router({
  overview: buildingPage('storage').query(async ({ ctx }) => ({
    gear: await freeGear(ctx.db, ctx.membership.tribeId),
    backpack: await ctx.db
      .select()
      .from(items)
      .where(
        and(eq(items.ownerId, ctx.me.id), eq(items.place, 'backpack'), inArray(items.type, [...GEAR_TYPES])),
      )
      .orderBy(asc(items.type), asc(items.minLevel), asc(items.name)),
  })),

  donate: buildingAction('storage')
    .input(
      z.object({
        items: z
          .array(z.object({ itemId: rules.id, amount: rules.amount }))
          .min(1, 'Wybierz przynajmniej jeden przedmiot.')
          .max(500),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      let total = 0
      for (const { itemId, amount } of input.items) {
        const item = await ownItem(tx, actor.id, itemId, 'backpack')
        if (!isGear(item.type)) return fail('Najemnicy nie przyjmą takiego przedmiotu.')
        const given = Math.min(amount, item.amount)
        await removeItem(tx, item, given)
        // Dla najemnika liczy się tylko poziom przedmiotu, nie jego siła.
        await storeGear(tx, membership.tribeId, item.type, item.minLevel, given)
        total += given
      }
      return done(`Przekazałeś najemnikom ${total} ${plural(total, 'sztukę', 'sztuki', 'sztuk')} uzbrojenia.`)
    }),
})
