import { rules } from '@orodlin/shared'
import { desc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { must } from '../../core/errors.ts'
import { withAuthors } from '../../core/player-ref.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { markNew } from '../../core/visits.ts'
import { changes } from './schema.ts'

const LATEST = 15
const change = z.object({ place: rules.text(100, 'Lokacja'), body: rules.text(5000, 'Zmiana') })
const maintainer = action.meta({ can: 'maintainChanges' })

export const changesRouter = router({
  list: page.query(async ({ ctx }) => ({
    changes: await withAuthors(
      ctx.db,
      await ctx.db.select().from(changes).orderBy(desc(changes.id)).limit(LATEST),
    ),
    canMaintain: ctx.permissions.has('maintainChanges'),
  })),

  add: maintainer.input(change).mutation(async ({ ctx, input }) => {
    const body = await censor(ctx.tx, input.body)
    await ctx.tx.insert(changes).values({ ...input, body, authorId: ctx.actor.id })
    await markNew(ctx.tx, 'changes')
    return done('Dodano informację o zmianach.')
  }),

  edit: maintainer.input(change.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, place } = input
    const body = await censor(ctx.tx, input.body)
    const [row] = await ctx.tx.update(changes).set({ place, body }).where(eq(changes.id, id)).returning()
    must(row, 'Nie ma takiego wpisu.')
    return done('Wpis o nowościach został zmieniony pomyślnie.')
  }),

  remove: maintainer.input(z.object({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const [row] = await ctx.tx.delete(changes).where(eq(changes.id, input.id)).returning()
    must(row, 'Nie ma takiego wpisu.')
    return done('Wpis o nowościach został usunięty pomyślnie.')
  }),
})
