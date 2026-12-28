import { rules } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { must } from '../../core/errors.ts'
import { playersWith } from '../../core/permissions.ts'
import { playerRefs, withAuthors } from '../../core/player-ref.ts'
import { playerRoles, roles } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { COURT_KINDS, courtStatements, courtTexts } from './schema.ts'

const visitor = page.meta({ at: ['altara', 'ardulith', 'town3', 'jail'], staffAnywhere: 'judgeStuff' })
const judge = action.meta({ can: 'judgeStuff' })
const courtText = z.object({ title: rules.text(200, 'Tytuł'), body: rules.text(100_000, 'Treść') })
const byId = z.object({ id: rules.id })

/** Osoby z daną rangą (nazwa z tabeli rang), po imieniu. */
async function holdersOf(tx: Executor, role: string, alsoIds: number[] = []) {
  const rows = await tx
    .select({ id: playerRoles.playerId })
    .from(playerRoles)
    .innerJoin(roles, eq(roles.id, playerRoles.roleId))
    .where(eq(roles.maleName, role))
  const refs = await playerRefs(tx, [...rows.map((row) => row.id), ...alsoIds])
  return [...refs.values()].sort((a, b) => a.name.localeCompare(b.name, 'pl'))
}

export const courtRouter = router({
  home: visitor.query(async ({ ctx }) => ({
    judges: await holdersOf(ctx.db, 'Sędzia', await playersWith(ctx.db, 'judgeStuff')),
    aldermen: await holdersOf(ctx.db, 'Ławnik'),
    lawyers: await holdersOf(ctx.db, 'Prawnik'),
    canJudge: ctx.permissions.has('judgeStuff'),
  })),

  texts: visitor.input(z.object({ kind: z.enum(COURT_KINDS) })).query(async ({ ctx, input }) => ({
    canJudge: ctx.permissions.has('judgeStuff'),
    texts: await ctx.db
      .select({ id: courtTexts.id, title: courtTexts.title, updatedAt: courtTexts.updatedAt })
      .from(courtTexts)
      .where(eq(courtTexts.kind, input.kind))
      .orderBy(asc(courtTexts.id)),
  })),

  text: visitor.input(byId).query(async ({ ctx, input }) => {
    const [text] = await ctx.db.select().from(courtTexts).where(eq(courtTexts.id, input.id))
    const statements = await ctx.db
      .select()
      .from(courtStatements)
      .where(eq(courtStatements.textId, input.id))
      .orderBy(asc(courtStatements.id))
    return {
      ...must(text, 'Nie ma takiego tekstu.'),
      statements: await withAuthors(ctx.db, statements),
      canJudge: ctx.permissions.has('judgeStuff'),
    }
  }),

  add: judge.input(courtText.extend({ kind: z.enum(COURT_KINDS) })).mutation(async ({ ctx, input }) => {
    const body = await censor(ctx.tx, input.body)
    const [text] = await ctx.tx
      .insert(courtTexts)
      .values({ ...input, body })
      .returning()
    return done('Dodano tekst.', { goto: `/sad/${text!.id}` })
  }),

  edit: judge.input(courtText.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    const [text] = await ctx.tx
      .update(courtTexts)
      .set({ ...fields, body: await censor(ctx.tx, input.body), updatedAt: new Date() })
      .where(eq(courtTexts.id, id))
      .returning()
    must(text, 'Nie ma takiego tekstu.')
    return done('Zmieniono tekst.')
  }),

  addStatement: judge
    .input(z.object({ textId: rules.id, body: rules.text(10_000, 'Wypowiedź') }))
    .mutation(async ({ ctx, input }) => {
      const [text] = await ctx.tx
        .select()
        .from(courtTexts)
        .where(and(eq(courtTexts.id, input.textId), eq(courtTexts.kind, 'case')))
      must(text, 'Rozprawa toczy się tylko w sprawach.')
      const body = await censor(ctx.tx, input.body)
      await ctx.tx.insert(courtStatements).values({ ...input, body, authorId: ctx.actor.id })
      return done('Wypowiedź dodana!')
    }),

  removeStatement: judge.input(byId).mutation(async ({ ctx, input }) => {
    const [row] = await ctx.tx.delete(courtStatements).where(eq(courtStatements.id, input.id)).returning()
    must(row, 'Nie ma takiej wypowiedzi.')
    return done('Wypowiedź skasowana!')
  }),
})
