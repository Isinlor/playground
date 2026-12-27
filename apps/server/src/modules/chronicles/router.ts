import { rules, stripBBCode } from '@orodlin/shared'
import { desc, eq, inArray } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { must } from '../../core/errors.ts'
import { withAuthors } from '../../core/player-ref.ts'
import { getSettings } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { markNew } from '../../core/visits.ts'
import { ancientRouter } from './ancient.ts'
import { chronicleEntries, chronicleProposals } from './schema.ts'
import { eventChronicle } from './service.ts'

const EXCERPT_WORDS = 20
const annalist = action.meta({ can: 'annalistStuff' })
const byId = z.object({ id: rules.id })
const chosen = z.object({ ids: z.array(rules.id).min(1, 'Zaznacz coś na liście.') })
const count = (label: string) =>
  z
    .number({ error: `${label}: podaj liczbę` })
    .int()
    .positive()
    .max(100_000)
const entry = z.object({
  era: count('Era'),
  day: count('Dzień'),
  title: rules.text(100, 'Tytuł'),
  body: rules.text(100_000, 'Treść'),
})
const excerpt = (body: string) => {
  const words = stripBBCode(body).split(/\s+/)
  return words.slice(0, EXCERPT_WORDS).join(' ') + (words.length > EXCERPT_WORDS ? '…' : '')
}

export const chroniclesRouter = router({
  index: page.query(async ({ ctx }) => {
    const rows = await ctx.db
      .select()
      .from(chronicleEntries)
      .orderBy(desc(chronicleEntries.era), desc(chronicleEntries.day), desc(chronicleEntries.id))
    return {
      entries: rows.map(({ body, authorId, ...row }) => ({ ...row, excerpt: excerpt(body) })),
      canWrite: ctx.permissions.has('annalistStuff'),
      ...(await getSettings(ctx.db, 'era', 'day')),
    }
  }),

  events: page.query(({ ctx }) => eventChronicle(ctx.db)),

  show: page.input(byId).query(async ({ ctx, input }) => {
    const rows = await ctx.db.select().from(chronicleEntries).where(eq(chronicleEntries.id, input.id))
    must(rows[0], 'Nie ma takiego zapisu w kronikach.')
    return { ...(await withAuthors(ctx.db, rows))[0]!, canWrite: ctx.permissions.has('annalistStuff') }
  }),

  propose: action
    .input(
      z.object({
        days: rules.text(10, 'Dzień'),
        title: rules.text(60, 'Krótka nazwa'),
        body: rules.text(20_000, 'Opis'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      await ctx.tx.insert(chronicleProposals).values({
        days: input.days,
        title: await censor(ctx.tx, input.title, ctx.permissions),
        body: await censor(ctx.tx, input.body, ctx.permissions),
        authorId: ctx.actor.id,
      })
      return done('Dane wprowadzono pomyślnie.', { goto: '/kroniki' })
    }),

  // --- dla kronikarzy ------------------------------------------------------------------
  proposals: page
    .meta({ can: 'annalistStuff' })
    .query(async ({ ctx }) =>
      withAuthors(
        ctx.db,
        await ctx.db.select().from(chronicleProposals).orderBy(desc(chronicleProposals.id)),
      ),
    ),

  write: annalist.input(entry).mutation(async ({ ctx, input }) => {
    await ctx.tx.insert(chronicleEntries).values({ ...input, authorId: ctx.actor.id })
    await markNew(ctx.tx, 'chronicles')
    return done('Dane wprowadzono pomyślnie.', { goto: '/kroniki' })
  }),

  /** Zapis w kronikach powstaje z propozycji; kronikarz podaje jeden dzień i może poprawić tekst. */
  accept: annalist.input(entry.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    const [proposal] = await ctx.tx
      .delete(chronicleProposals)
      .where(eq(chronicleProposals.id, id))
      .returning()
    must(proposal, 'Nie ma takiej propozycji.')
    await ctx.tx.insert(chronicleEntries).values({ ...fields, authorId: proposal!.authorId })
    await markNew(ctx.tx, 'chronicles')
    return done('Wydarzenie trafiło do kronik.')
  }),

  dismiss: annalist.input(chosen).mutation(async ({ ctx, input }) => {
    await ctx.tx.delete(chronicleProposals).where(inArray(chronicleProposals.id, input.ids))
    return done('Usunięto wybrane propozycje.')
  }),

  dismissAll: annalist.mutation(async ({ ctx }) => {
    await ctx.tx.delete(chronicleProposals)
    return done('Usunięto wszystkie propozycje.')
  }),

  edit: annalist.input(entry.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    const [row] = await ctx.tx
      .update(chronicleEntries)
      .set(fields)
      .where(eq(chronicleEntries.id, id))
      .returning()
    must(row, 'Nie ma takiego zapisu w kronikach.')
    return done('Dane wprowadzono pomyślnie.', { goto: `/kroniki/${id}` })
  }),

  remove: annalist.input(chosen).mutation(async ({ ctx, input }) => {
    await ctx.tx.delete(chronicleEntries).where(inArray(chronicleEntries.id, input.ids))
    return done('Usunięto wybrane zapisy.', { goto: '/kroniki' })
  }),

  ancient: ancientRouter,
})
