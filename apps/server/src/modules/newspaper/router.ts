import { type Permission, rules } from '@orodlin/shared'
import { and, count, desc, eq, inArray, isNull, max, ne, sql } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { fail, forbid, must } from '../../core/errors.ts'
import { withAuthors } from '../../core/player-ref.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { markNew, markVisited } from '../../core/visits.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { comments } from '../news/schema.ts'
import { withCommentCounts } from '../news/service.ts'
import { articles, newspaperIssues, newspaperVisits, SECTIONS } from './schema.ts'

/** Wizyta trwa pół godziny; dopiero po niej „nowe komentarze” liczą się od nowa. */
const VISIT_MINUTES = 30
const byId = z.object({ id: rules.id })
const article = z.object({
  section: z.enum(SECTIONS, { error: 'Wybierz dział' }),
  title: rules.text(200, 'Tytuł'),
  body: rules.text(100_000, 'Treść'),
})
const editor = action.meta({ can: 'editorStuff' })

function requireSection(section: string, permissions: Set<Permission>): void {
  if (section === 'rulers' && !permissions.has('adminStuff')) forbid('W tym dziale piszą tylko władcy.')
}
const latestIssue = async (tx: Executor) => {
  const [issue] = await tx.select().from(newspaperIssues).orderBy(desc(newspaperIssues.id)).limit(1)
  return issue ?? null
}
const inPrintOrder = <T extends { id: number; section: (typeof SECTIONS)[number] }>(rows: T[]): T[] =>
  rows.sort((a, b) => SECTIONS.indexOf(a.section) - SECTIONS.indexOf(b.section) || a.id - b.id)

/** Spis treści numeru; `null` to numer przygotowywany w redakcji. */
async function contents(tx: Executor, issueId: number | null) {
  const rows = await tx
    .select({
      id: articles.id,
      section: articles.section,
      title: articles.title,
      authorId: articles.authorId,
      views: articles.views,
    })
    .from(articles)
    .where(issueId === null ? isNull(articles.issueId) : eq(articles.issueId, issueId))
  return withAuthors(tx, inPrintOrder(rows))
}
async function pendingArticle(tx: Tx, id: number) {
  const [row] = await tx
    .select()
    .from(articles)
    .where(and(eq(articles.id, id), isNull(articles.issueId)))
    .for('update')
  return must(row, 'Nie ma takiego artykułu w przygotowywanym numerze.')
}

export const newspaperRouter = router({
  home: page.query(async ({ ctx }) => ({
    latest: (await latestIssue(ctx.db))?.id ?? null,
    canEdit: ctx.permissions.has('editorStuff'),
  })),

  issue: page.input(byId).query(async ({ ctx, input }) => {
    const { db } = ctx
    const [issue] = await db.select().from(newspaperIssues).where(eq(newspaperIssues.id, input.id))
    must(issue, 'Nie ma takiego numeru.')
    const list = await withCommentCounts(db, 'article', await contents(db, input.id))
    const [visit] = await db.select().from(newspaperVisits).where(eq(newspaperVisits.playerId, ctx.me.id))
    const lastComments = await db
      .select({ articleId: comments.articleId, at: max(comments.createdAt) })
      .from(comments)
      .where(
        inArray(
          comments.articleId,
          list.map((row) => row.id),
        ),
      )
      .groupBy(comments.articleId)
    const fresh = new Set(
      lastComments.filter((row) => row.at! > (visit?.previousAt ?? new Date(0))).map((row) => row.articleId),
    )
    return {
      ...issue!,
      articles: list.map((row) => ({ ...row, newComments: fresh.has(row.id) })),
    }
  }),

  /** Otwarcie gazety: gasi znacznik nowego numeru i zapamiętuje porę wizyty. */
  visit: action.meta({ during: '*' }).mutation(async ({ ctx }) => {
    const now = new Date()
    await ctx.tx
      .insert(newspaperVisits)
      .values({ playerId: ctx.actor.id, visitedAt: now })
      .onConflictDoUpdate({
        target: newspaperVisits.playerId,
        set: {
          visitedAt: now,
          previousAt: sql`case
            when ${newspaperVisits.visitedAt} < now() - make_interval(mins => ${VISIT_MINUTES})
            then ${newspaperVisits.visitedAt} else ${newspaperVisits.previousAt} end`,
        },
      })
    await markVisited(ctx.tx, ctx.actor.id, 'newspaper')
    return done('Otwierasz gazetę.')
  }),

  archive: page.query(async ({ ctx }) => {
    const latest = await latestIssue(ctx.db)
    if (!latest) return []
    return ctx.db
      .select({
        id: newspaperIssues.id,
        publishedAt: newspaperIssues.publishedAt,
        articles: count(articles.id),
      })
      .from(newspaperIssues)
      .leftJoin(articles, eq(articles.issueId, newspaperIssues.id))
      .where(ne(newspaperIssues.id, latest.id))
      .groupBy(newspaperIssues.id)
      .orderBy(desc(newspaperIssues.id))
  }),

  article: page.input(byId).query(async ({ ctx, input }) => {
    const { db } = ctx
    const rows = await db.select().from(articles).where(eq(articles.id, input.id))
    const found = must(rows[0], 'Nie ma takiego artykułu.')
    if (found.issueId === null && !ctx.permissions.has('editorStuff')) {
      forbid('Ten artykuł nie został jeszcze opublikowany.')
    }
    const issue = await contents(db, found.issueId)
    const position = issue.findIndex((row) => row.id === found.id)
    const neighbour = (offset: number) => {
      const row = issue[position + offset]
      return row ? { id: row.id, title: row.title } : null
    }
    const [signed] = await withAuthors(db, rows)
    return { ...signed!, previous: neighbour(-1), next: neighbour(1) }
  }),

  read: action
    .meta({ during: '*' })
    .input(byId)
    .mutation(async ({ ctx, input }) => {
      await ctx.tx
        .update(articles)
        .set({ views: sql`${articles.views} + 1` })
        .where(and(eq(articles.id, input.id), sql`${articles.issueId} is not null`))
      return done('Czytasz artykuł.')
    }),

  /** List do redakcji albo artykuł napisany przez redaktora: jedno i drugie czeka na najbliższy numer. */
  send: action.input(article).mutation(async ({ ctx, input }) => {
    requireSection(input.section, ctx.permissions)
    await ctx.tx.insert(articles).values({
      section: input.section,
      title: await censor(ctx.tx, input.title, ctx.permissions),
      body: await censor(ctx.tx, input.body, ctx.permissions),
      authorId: ctx.actor.id,
    })
    return ctx.permissions.has('editorStuff')
      ? done('Artykuł został dodany.', { goto: '/gazeta/redakcja' })
      : done('Poczta została wysłana.', { goto: '/gazeta' })
  }),

  // --- redakcja --------------------------------------------------------------------
  draft: page.meta({ can: 'editorStuff' }).query(({ ctx }) => contents(ctx.db, null)),

  edit: editor.input(article.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    const before = await pendingArticle(ctx.tx, id)
    if (before.section !== input.section) requireSection(input.section, ctx.permissions)
    await ctx.tx
      .update(articles)
      .set({ ...fields, editorId: ctx.actor.id })
      .where(eq(articles.id, id))
    return done('Artykuł został zmodyfikowany.', { goto: '/gazeta/redakcja' })
  }),

  remove: editor.input(byId).mutation(async ({ ctx, input }) => {
    await pendingArticle(ctx.tx, input.id)
    await ctx.tx.delete(articles).where(eq(articles.id, input.id))
    return done('Artykuł został wykasowany.')
  }),

  release: editor.mutation(async ({ ctx }) => {
    const waiting = await ctx.tx.select().from(articles).where(isNull(articles.issueId)).for('update')
    if (!waiting.length) fail('Nie ma żadnych artykułów do nowego numeru.')
    const [issue] = await ctx.tx.insert(newspaperIssues).values({}).returning()
    await ctx.tx.update(articles).set({ issueId: issue!.id }).where(isNull(articles.issueId))
    await markNew(ctx.tx, 'newspaper')
    return done(`${ctx.actor.gendered('Opublikowałeś', 'Opublikowałaś')} najnowszy numer Głosu Orodlinu.`, {
      goto: `/gazeta/numer/${issue!.id}`,
    })
  }),
})
