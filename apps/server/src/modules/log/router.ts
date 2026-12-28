import { LOG_CATEGORIES, playerTag, rules } from '@orodlin/shared'
import { and, asc, count, desc, eq, inArray, isNull, lt, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { logEntries, players } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { sendMail } from '../mail/service.ts'

const PER_PAGE = 30
/** Dziennik czyści się po większych porcjach czasu: tydzień, dwa tygodnie, 30 dni. */
const AGES = [7, 14, 30] as const

const view = page.meta({ incomplete: true })
const act = action.meta({ incomplete: true, during: '*' })

export const logRouter = router({
  entries: view
    .input(
      z.object({
        show: z.enum([...LOG_CATEGORIES, 'all', 'saved']).default('all'),
        sort: z.enum(['date', 'category']).default('date'),
        descending: z.boolean().default(true),
        page: z.number().int().positive().default(1),
      }),
    )
    .query(async ({ ctx, input }) => {
      const mine = eq(logEntries.playerId, ctx.me.id)
      const shown = and(
        mine,
        input.show === 'all'
          ? undefined
          : input.show === 'saved'
            ? eq(logEntries.saved, true)
            : eq(logEntries.category, input.show),
      )
      const direction = input.descending ? desc : asc
      const entries = await ctx.db
        .select()
        .from(logEntries)
        .where(shown)
        .orderBy(
          ...(input.sort === 'category' ? [direction(logEntries.category)] : []),
          input.sort === 'date' ? direction(logEntries.createdAt) : desc(logEntries.createdAt),
          desc(logEntries.id),
        )
        .limit(PER_PAGE)
        .offset((input.page - 1) * PER_PAGE)
      const [total] = await ctx.db.select({ count: count() }).from(logEntries).where(shown)
      const categories = await ctx.db
        .select({
          category: logEntries.category,
          unread: sql<number>`count(*) filter (where ${logEntries.readAt} is null)`.mapWith(Number),
          saved: sql<number>`count(*) filter (where ${logEntries.saved})`.mapWith(Number),
        })
        .from(logEntries)
        .where(mine)
        .groupBy(logEntries.category)
      return {
        entries,
        pages: Math.max(1, Math.ceil(total!.count / PER_PAGE)),
        /** Tylko kategorie, w których gracz ma jakieś wpisy. */
        categories: categories.map(({ category, unread }) => ({ category, unread })),
        savedCount: categories.reduce((sum, c) => sum + c.saved, 0),
      }
    }),

  /** Wpisy pokazane na ekranie przestają być nowe. */
  markRead: act
    .input(z.object({ ids: z.array(rules.id).min(1).max(PER_PAGE) }))
    .mutation(async ({ ctx, input }) => {
      await ctx.tx
        .update(logEntries)
        .set({ readAt: new Date() })
        .where(
          and(
            eq(logEntries.playerId, ctx.actor.id),
            inArray(logEntries.id, input.ids),
            isNull(logEntries.readAt),
          ),
        )
      return done('')
    }),

  setSaved: act.input(z.object({ id: rules.id, saved: z.boolean() })).mutation(async ({ ctx, input }) => {
    const [entry] = await ctx.tx
      .update(logEntries)
      .set({ saved: input.saved })
      .where(and(eq(logEntries.id, input.id), eq(logEntries.playerId, ctx.actor.id)))
      .returning({ id: logEntries.id })
    must(entry, 'To nie Twój wpis!')
    return done(input.saved ? 'Wpis zapisany.' : 'Wpis nie jest już zapisany.')
  }),

  deleteMany: act
    .input(z.object({ ids: z.array(rules.id).min(1, 'Nie zaznaczyłeś żadnego wpisu.').max(500) }))
    .mutation(async ({ ctx, input }) => {
      await ctx.tx
        .delete(logEntries)
        .where(and(eq(logEntries.playerId, ctx.actor.id), inArray(logEntries.id, input.ids)))
      return done('Wybrane wpisy zostały wykasowane.')
    }),

  deleteOlder: act.input(z.object({ days: z.literal(AGES) })).mutation(async ({ ctx, input }) => {
    await ctx.tx
      .delete(logEntries)
      .where(
        and(
          eq(logEntries.playerId, ctx.actor.id),
          eq(logEntries.saved, false),
          lt(logEntries.createdAt, sql`now() - make_interval(days => ${input.days})`),
        ),
      )
    return done('Wykasowałeś stare wpisy.')
  }),

  /** Zapisane wpisy przetrwają czyszczenie; po to się je zapisuje. */
  clear: act.mutation(async ({ ctx }) => {
    await ctx.tx
      .delete(logEntries)
      .where(and(eq(logEntries.playerId, ctx.actor.id), eq(logEntries.saved, false)))
    return done('Dziennik wyczyszczony.')
  }),

  sendToOfficer: act
    .input(z.object({ id: rules.id, officerId: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const [entry] = await tx
        .select()
        .from(logEntries)
        .where(and(eq(logEntries.id, input.id), eq(logEntries.playerId, actor.id)))
      const { body, createdAt } = must(entry, 'Nie ma takiego wpisu!')
      if (!(await permissionsOf(tx, input.officerId)).has('princeStuff')) {
        fail('Ten gracz nie jest ani władcą, ani księciem!')
      }
      const [officer] = await tx
        .select({ name: players.name })
        .from(players)
        .where(eq(players.id, input.officerId))
      const writtenAt = createdAt.toLocaleString('pl-PL', { timeZone: 'Europe/Warsaw' })
      await sendMail(tx, {
        from: actor.id,
        to: input.officerId,
        subject: 'Fragment dziennika',
        body: `${writtenAt}\n${body}`,
      })
      await addLog(
        tx,
        input.officerId,
        `Gracz ${playerTag(actor)} o ID ${actor.id} wysłał Ci fragment swojego dziennika na pocztę.`,
        'staff',
      )
      return done(`${actor.gendered('Wysłałeś', 'Wysłałaś')} wpis do: ${officer!.name}.`)
    }),
})
