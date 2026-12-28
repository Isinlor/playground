import { rules } from '@orodlin/shared'
import { and, count, desc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { must } from '../../core/errors.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { notes } from './schema.ts'

const NOTES_PER_PAGE = 25
const body = rules.text(10_000, 'Notatka')
const ownNote = (playerId: number, noteId: number) => and(eq(notes.id, noteId), eq(notes.playerId, playerId))

export const notesRouter = router({
  list: page.input(z.object({ page: rules.id })).query(async ({ ctx, input }) => {
    const mine = eq(notes.playerId, ctx.me.id)
    const [total] = await ctx.db.select({ count: count() }).from(notes).where(mine)
    return {
      pages: Math.max(1, Math.ceil(total!.count / NOTES_PER_PAGE)),
      notes: await ctx.db
        .select({ id: notes.id, body: notes.body, updatedAt: notes.updatedAt })
        .from(notes)
        .where(mine)
        .orderBy(desc(notes.updatedAt), desc(notes.id))
        .limit(NOTES_PER_PAGE)
        .offset((input.page - 1) * NOTES_PER_PAGE),
    }
  }),

  add: action.input(z.object({ body })).mutation(async ({ ctx, input }) => {
    await ctx.tx.insert(notes).values({ playerId: ctx.actor.id, body: await censor(ctx.tx, input.body) })
    return done('Notatka dodana pomyślnie.')
  }),

  edit: action.input(z.object({ id: rules.id, body })).mutation(async ({ ctx, input }) => {
    const [note] = await ctx.tx
      .update(notes)
      .set({ body: await censor(ctx.tx, input.body), updatedAt: new Date() })
      .where(ownNote(ctx.actor.id, input.id))
      .returning()
    must(note, 'Nie ma takiego wpisu!')
    return done('Notatka zmieniona pomyślnie.')
  }),

  remove: action.input(z.object({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const [note] = await ctx.tx.delete(notes).where(ownNote(ctx.actor.id, input.id)).returning()
    must(note, 'Nie ma takiego wpisu!')
    return done(`${ctx.actor.gendered('Skasowałeś', 'Skasowałaś')} wpis.`)
  }),
})
