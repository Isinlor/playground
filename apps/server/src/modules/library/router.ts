import { rules } from '@orodlin/shared'
import {
  and,
  asc,
  avg,
  count,
  desc,
  eq,
  exists,
  gt,
  inArray,
  isNotNull,
  isNull,
  not,
  type SQL,
  sql,
  sum,
} from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { playersWith } from '../../core/permissions.ts'
import { players } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { withCommentCounts } from '../news/service.ts'
import { libraryRatings, libraryReads, librarySeries, libraryTexts, TEXT_KINDS } from './schema.ts'

const LAST_ADDED = 5
const TEXTS_PER_PAGE = 30
/** Popularny jest tekst przeczytany więcej niż raz. */
const POPULAR_VIEWS = 1
const byId = z.object({ id: rules.id })
const kind = z.enum(TEXT_KINDS, { error: 'Wybierz typ tekstu' })
const work = z.object({
  kind,
  title: rules.text(150, 'Tytuł'),
  body: rules.text(500_000, 'Treść'),
})
const accepted = isNotNull(libraryTexts.acceptedAt)
const librarian = action.meta({ can: 'librarianStuff' })

const cover = {
  id: libraryTexts.id,
  kind: libraryTexts.kind,
  title: libraryTexts.title,
  authorId: libraryTexts.authorId,
  authorName: libraryTexts.authorName,
  views: libraryTexts.views,
  acceptedAt: libraryTexts.acceptedAt,
}
const ORDER = {
  newest: [desc(libraryTexts.acceptedAt), desc(libraryTexts.id)],
  oldest: [asc(libraryTexts.acceptedAt), asc(libraryTexts.id)],
  titleUp: [asc(sql`lower(${libraryTexts.title})`)],
  titleDown: [desc(sql`lower(${libraryTexts.title})`)],
  popular: [desc(libraryTexts.views), desc(libraryTexts.id)],
} as const

async function averageScore(tx: Executor, where: SQL | undefined): Promise<number | null> {
  const [row] = await tx
    .select({ score: avg(libraryRatings.score) })
    .from(libraryRatings)
    .where(where)
  return row?.score ? Math.round(Number(row.score) * 10) / 10 : null
}
async function lockText(tx: Tx, id: number) {
  const [text] = await tx.select().from(libraryTexts).where(eq(libraryTexts.id, id)).for('update')
  return must(text, 'Nie ma takiego tekstu!')
}
async function tellAuthor(tx: Tx, authorId: number | null, body: string): Promise<void> {
  if (authorId) await addLog(tx, authorId, body)
}
const ownSeries = (tx: Executor, playerId: number) =>
  tx
    .select({ id: librarySeries.id, title: librarySeries.title })
    .from(librarySeries)
    .where(eq(librarySeries.authorId, playerId))
    .orderBy(librarySeries.title)

export const libraryRouter = router({
  home: page.query(async ({ ctx }) => {
    const { db } = ctx
    const counts = await db
      .select({ kind: libraryTexts.kind, count: count() })
      .from(libraryTexts)
      .where(accepted)
      .groupBy(libraryTexts.kind)
    const [queue] = await db
      .select({ count: count() })
      .from(libraryTexts)
      .where(isNull(libraryTexts.acceptedAt))
    return {
      counts: TEXT_KINDS.map((kind) => ({
        kind,
        count: counts.find((row) => row.kind === kind)?.count ?? 0,
      })),
      waiting: queue!.count,
      lastAdded: await db
        .select(cover)
        .from(libraryTexts)
        .where(accepted)
        .orderBy(...ORDER.newest)
        .limit(LAST_ADDED),
      canManage: ctx.permissions.has('librarianStuff'),
    }
  }),

  /** Półka z tekstami: wybranego typu, autora albo serii. */
  texts: page
    .input(
      z.object({
        kind: kind.nullable(),
        authorId: rules.id.nullable(),
        seriesId: rules.id.nullable(),
        sort: z.enum(['newest', 'oldest', 'titleUp', 'titleDown', 'popular']),
        filter: z.enum(['all', 'unread', 'read']),
        page: rules.id,
      }),
    )
    .query(async ({ ctx, input }) => {
      const { db } = ctx
      const readByMe = exists(
        db
          .select()
          .from(libraryReads)
          .where(and(eq(libraryReads.textId, libraryTexts.id), eq(libraryReads.playerId, ctx.me.id))),
      )
      const where = and(
        accepted,
        input.kind ? eq(libraryTexts.kind, input.kind) : undefined,
        input.authorId ? eq(libraryTexts.authorId, input.authorId) : undefined,
        input.seriesId ? eq(libraryTexts.seriesId, input.seriesId) : undefined,
        input.sort === 'popular' ? gt(libraryTexts.views, POPULAR_VIEWS) : undefined,
        input.filter === 'read' ? readByMe : undefined,
        input.filter === 'unread' ? not(readByMe) : undefined,
      )
      const [total] = await db.select({ count: count() }).from(libraryTexts).where(where)
      const rows = await db
        .select({
          ...cover,
          series: librarySeries.title,
          seriesId: libraryTexts.seriesId,
          read: sql<boolean>`${readByMe}`,
          score: sql<number | null>`(
            select round(avg(${libraryRatings.score}), 1)::float from ${libraryRatings}
            where ${libraryRatings.textId} = ${libraryTexts.id})`,
        })
        .from(libraryTexts)
        .leftJoin(librarySeries, eq(librarySeries.id, libraryTexts.seriesId))
        .where(where)
        .orderBy(...ORDER[input.sort])
        .limit(TEXTS_PER_PAGE)
        .offset((input.page - 1) * TEXTS_PER_PAGE)
      return {
        total: total!.count,
        pages: Math.max(1, Math.ceil(total!.count / TEXTS_PER_PAGE)),
        texts: await withCommentCounts(db, 'text', rows),
      }
    }),

  authors: page.input(z.object({ kind })).query(({ ctx, input }) =>
    ctx.db
      .select({
        authorId: libraryTexts.authorId,
        authorName: libraryTexts.authorName,
        texts: count(),
        views: sum(libraryTexts.views).mapWith(Number),
      })
      .from(libraryTexts)
      .where(and(accepted, eq(libraryTexts.kind, input.kind)))
      .groupBy(libraryTexts.authorId, libraryTexts.authorName)
      .orderBy(libraryTexts.authorName),
  ),

  series: page.input(z.object({ kind })).query(({ ctx, input }) =>
    ctx.db
      .select({
        id: librarySeries.id,
        title: librarySeries.title,
        authorId: sql<number | null>`min(${libraryTexts.authorId})`,
        authorName: sql<string>`min(${libraryTexts.authorName})`,
        texts: count(),
        views: sum(libraryTexts.views).mapWith(Number),
      })
      .from(librarySeries)
      .innerJoin(libraryTexts, eq(libraryTexts.seriesId, librarySeries.id))
      .where(and(accepted, eq(libraryTexts.kind, input.kind)))
      .groupBy(librarySeries.id)
      .orderBy(librarySeries.title),
  ),

  author: page.input(byId).query(async ({ ctx, input }) => {
    const [author] = await ctx.db
      .select({ id: players.id, name: players.name })
      .from(players)
      .where(eq(players.id, input.id))
    return must(author, 'Nie ma takiego autora.')
  }),

  oneSeries: page.input(byId).query(async ({ ctx, input }) => {
    const [series] = await ctx.db.select().from(librarySeries).where(eq(librarySeries.id, input.id))
    return { ...must(series, 'Nie ma takiej serii.'), mine: series!.authorId === ctx.me.id }
  }),

  text: page.input(byId).query(async ({ ctx, input }) => {
    const { db } = ctx
    const canManage = ctx.permissions.has('librarianStuff')
    const [text] = await db
      .select({ text: libraryTexts, series: librarySeries.title })
      .from(libraryTexts)
      .leftJoin(librarySeries, eq(librarySeries.id, libraryTexts.seriesId))
      .where(and(eq(libraryTexts.id, input.id), canManage ? undefined : accepted))
    must(text, 'Nie ma takiego tekstu!')
    const ratings = eq(libraryRatings.textId, input.id)
    const [mine] = await db
      .select({ score: libraryRatings.score })
      .from(libraryRatings)
      .where(and(ratings, eq(libraryRatings.playerId, ctx.me.id)))
    const librarians = await playersWith(db, 'librarianStuff')
    return {
      ...text!.text,
      series: text!.series,
      score: await averageScore(db, ratings),
      librariansScore: librarians.length
        ? await averageScore(db, and(ratings, inArray(libraryRatings.playerId, librarians)))
        : null,
      myScore: mine?.score ?? null,
      isMine: text!.text.authorId === ctx.me.id,
      canManage,
    }
  }),

  read: action
    .meta({ during: '*' })
    .input(byId)
    .mutation(async ({ ctx, input }) => {
      const [text] = await ctx.tx
        .update(libraryTexts)
        .set({ views: sql`${libraryTexts.views} + 1` })
        .where(and(eq(libraryTexts.id, input.id), accepted))
        .returning()
      must(text, 'Nie ma takiego tekstu!')
      await ctx.tx
        .insert(libraryReads)
        .values({ textId: input.id, playerId: ctx.actor.id })
        .onConflictDoNothing()
      return done('Otwierasz księgę.')
    }),

  rate: action
    .input(z.object({ id: rules.id, score: z.number({ error: 'Wybierz ocenę' }).int().min(1).max(10) }))
    .mutation(async ({ ctx, input }) => {
      const text = await lockText(ctx.tx, input.id)
      if (!text.acceptedAt) fail('Ten tekst czeka jeszcze na decyzję bibliotekarza.')
      if (text.authorId === ctx.actor.id) fail('Nie możesz oceniać własnych tekstów.')
      await ctx.tx
        .insert(libraryRatings)
        .values({ textId: input.id, playerId: ctx.actor.id, score: input.score })
        .onConflictDoUpdate({
          target: [libraryRatings.textId, libraryRatings.playerId],
          set: { score: input.score },
        })
      return done('Twoja ocena została zapisana.')
    }),

  mySeries: page.query(({ ctx }) => ownSeries(ctx.db, ctx.me.id)),

  add: action
    .input(
      work.extend({
        /** Istniejąca seria gracza albo tytuł nowej; oba puste = tekst poza serią. */
        seriesId: rules.id.nullable(),
        newSeries: z.string().trim().max(150, 'Nazwa serii: najwyżej 150 znaków'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { tx, actor } = ctx
      const series = await ownSeries(tx, actor.id)
      let { seriesId } = input
      if (seriesId !== null) {
        must(
          series.find((own) => own.id === seriesId),
          'Możesz kontynuować tylko własne serie.',
        )
      } else if (input.newSeries) {
        const title = await censor(tx, input.newSeries, ctx.permissions)
        if (series.some((own) => own.title.toLowerCase() === title.toLowerCase())) {
          fail('Masz już serię o tej nazwie. Wybierz ją z listy.')
        }
        const [created] = await tx.insert(librarySeries).values({ authorId: actor.id, title }).returning()
        seriesId = created!.id
      }
      await tx.insert(libraryTexts).values({
        kind: input.kind,
        title: await censor(tx, input.title, ctx.permissions),
        body: await censor(tx, input.body, ctx.permissions),
        authorId: actor.id,
        authorName: actor.name,
        seriesId,
      })
      for (const id of await playersWith(tx, 'librarianStuff')) {
        await addLog(tx, id, 'Nowy tekst pojawił się do zatwierdzenia w bibliotece.')
      }
      return done(
        `${actor.gendered('Dodałeś', 'Dodałaś')} już tekst do listy oczekujących. Teraz zajmie się nim Bibliotekarz.`,
        { goto: '/biblioteka' },
      )
    }),

  // --- panel bibliotekarza -----------------------------------------------------------
  waiting: page.meta({ can: 'librarianStuff' }).query(({ ctx }) =>
    ctx.db
      .select({ ...cover, createdAt: libraryTexts.createdAt })
      .from(libraryTexts)
      .where(isNull(libraryTexts.acceptedAt))
      .orderBy(asc(libraryTexts.id)),
  ),

  edit: librarian.input(work.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    await lockText(ctx.tx, id)
    await ctx.tx.update(libraryTexts).set(fields).where(eq(libraryTexts.id, id))
    return done('Zmodyfikowano tekst.')
  }),

  accept: librarian.input(byId).mutation(async ({ ctx, input }) => {
    const text = await lockText(ctx.tx, input.id)
    if (text.acceptedAt) fail('Ten tekst jest już w bibliotece.')
    await ctx.tx.update(libraryTexts).set({ acceptedAt: new Date() }).where(eq(libraryTexts.id, input.id))
    await tellAuthor(
      ctx.tx,
      text.authorId,
      `Bibliotekarz przeczytał nadesłany przez Ciebie utwór [b]${text.title}[/b] i postanowił go zaakceptować. Możesz zobaczyć go [url=/biblioteka/tekst/${text.id}]tutaj[/url].`,
    )
    return done('Tekst dodany do biblioteki!', { goto: '/biblioteka/poczekalnia' })
  }),

  remove: librarian.input(byId).mutation(async ({ ctx, input }) => {
    const text = await lockText(ctx.tx, input.id)
    await ctx.tx.delete(libraryTexts).where(eq(libraryTexts.id, input.id))
    await tellAuthor(
      ctx.tx,
      text.authorId,
      `Bibliotekarz przeczytał nadesłany przez Ciebie utwór [b]${text.title}[/b] i postanowił go odrzucić.`,
    )
    return done('Tekst wykasowany!', { goto: '/biblioteka/poczekalnia' })
  }),

  withdraw: librarian.input(byId).mutation(async ({ ctx, input }) => {
    const text = await lockText(ctx.tx, input.id)
    if (!text.acceptedAt) fail('Ten tekst już czeka na zatwierdzenie.')
    await ctx.tx.update(libraryTexts).set({ acceptedAt: null }).where(eq(libraryTexts.id, input.id))
    await tellAuthor(
      ctx.tx,
      text.authorId,
      `Twój tekst [b]${text.title}[/b] został przeniesiony przez bibliotekarza z powrotem do oczekujących na zatwierdzenie.`,
    )
    return done('Tekst został przeniesiony do oczekujących.', { goto: '/biblioteka/poczekalnia' })
  }),

  /** Przypisuje komuś innemu cały dorobek autora wskazanego tekstu (np. po powrocie pod nowym ID). */
  reassign: librarian
    .input(z.object({ id: rules.id, playerId: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const text = await lockText(ctx.tx, input.id)
      const [heir] = await ctx.tx.select().from(players).where(eq(players.id, input.playerId))
      must(heir, 'Nie ma takiego gracza.')
      const sameAuthor =
        text.authorId === null
          ? and(isNull(libraryTexts.authorId), eq(libraryTexts.authorName, text.authorName))
          : eq(libraryTexts.authorId, text.authorId)
      const moved = await ctx.tx
        .update(libraryTexts)
        .set({ authorId: heir!.id, authorName: heir!.name })
        .where(sameAuthor)
        .returning({ seriesId: libraryTexts.seriesId })
      const seriesIds = moved.map((row) => row.seriesId).filter((id) => id !== null)
      if (seriesIds.length) {
        await ctx.tx
          .update(librarySeries)
          .set({ authorId: heir!.id })
          .where(inArray(librarySeries.id, seriesIds))
      }
      return done(`Teksty zostały przypisane do gracza ${heir!.name}.`)
    }),
})
