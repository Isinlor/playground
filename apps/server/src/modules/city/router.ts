import { CITY_EXITS, escapeBBCode, formatNumber, isTown, rules, VISIT_MARKERS } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { z } from 'zod'
import { must } from '../../core/errors.ts'
import { removeItem } from '../../core/inventory.ts'
import { items } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { unvisitedKinds } from '../../core/visits.ts'
import type { Executor } from '../../db/client.ts'
import { announcements } from './schema.ts'
import { latestAnnouncements } from './service.ts'

const PRICE_PER_LEVEL = 500
/** Nagroda z podziemnego labiryntu; posiadacz widzi w stolicy zakończenie opowieści. */
const QUEST_STAFF = 'Różdżka Nubii'

const questStaff = async (tx: Executor, playerId: number) => {
  const [staff] = await tx
    .select()
    .from(items)
    .where(and(eq(items.ownerId, playerId), eq(items.name, QUEST_STAFF)))
    .orderBy(items.id)
    .limit(1)
  return staff
}

export const cityRouter = router({
  overview: page.meta({ at: 'town' }).query(async ({ ctx }) => {
    const { me, db } = ctx
    const unseen = new Set(await unvisitedKinds(db, me.id))
    return {
      town: isTown(me.location) ? me.location : ('altara' as const),
      announcements: await latestAnnouncements(db),
      announcementPrice: me.level * PRICE_PER_LEVEL,
      canRemoveAnnouncements: ctx.permissions.has('princeStuff'),
      news: Object.entries(VISIT_MARKERS)
        .filter(([, kinds]) => kinds.some((kind) => unseen.has(kind)))
        .map(([place]) => place),
      staffQuest: me.location === 'altara' && (await questStaff(db, me.id)) !== undefined,
    }
  }),

  announce: action
    .meta({ at: ['altara', 'ardulith'] })
    .input(z.object({ title: rules.text(80, 'Tytuł'), body: rules.text(255, 'Tekst') }))
    .mutation(async ({ ctx, input }) => {
      const price = ctx.actor.row.level * PRICE_PER_LEVEL
      await ctx.actor.pay(price)
      // W ogłoszeniach znaczniki BBCode są wyłączone.
      await ctx.tx.insert(announcements).values({
        authorId: ctx.actor.id,
        title: escapeBBCode(input.title),
        body: escapeBBCode(input.body),
      })
      return done(`Ogłoszenie zostało dodane za ${formatNumber(price)} sztuk złota.`)
    }),

  removeAnnouncement: action
    .meta({ can: 'princeStuff' })
    .input(z.object({ id: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const [row] = await ctx.tx.delete(announcements).where(eq(announcements.id, input.id)).returning()
      must(row, 'Nie ma takiego ogłoszenia.')
      return done('Ogłoszenie zostało usunięte.')
    }),

  leave: action
    .meta({ at: 'town' })
    .input(z.object({ to: z.enum(['mountains', 'beach', 'cave']) }))
    .mutation(async ({ ctx, input }) => {
      const { location } = ctx.actor.row
      const exit = isTown(location) ? CITY_EXITS[location].find((e) => e.to === input.to) : undefined
      must(exit, 'Stąd nie prowadzi tam żadna droga.')
      await ctx.actor.update({ location: input.to })
      const paths = { mountains: '/gory', beach: '/plaza', cave: '/grota-piratow' } as const
      return done('Opuszczasz miasto.', { goto: paths[input.to], destination: input.to })
    }),

  finishStaffQuest: action
    .meta({ at: 'altara' })
    .input(z.object({ choice: z.enum(['give', 'keep']) }))
    .mutation(async ({ ctx, input }) => {
      const staff = must(await questStaff(ctx.tx, ctx.actor.id), 'Nie masz różdżki Nubii.')
      // Różdżki leżące w jednym stosie przepadają razem.
      await removeItem(ctx.tx, staff, staff.amount)
      if (input.choice === 'keep') {
        await ctx.actor.earn(10_000)
        return done('Otrzymujesz 10 000 sztuk złota.', { choice: input.choice })
      }
      await ctx.actor.earn(100_000)
      const levels = await ctx.actor.gainExp(10_000)
      return done(`Otrzymujesz 100 000 sztuk złota i 10 000 punktów doświadczenia. ${levels}`.trim(), {
        choice: input.choice,
      })
    }),
})
