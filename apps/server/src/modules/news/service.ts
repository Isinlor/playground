import { and, count, desc, eq, inArray, isNotNull } from 'drizzle-orm'
import { type PlayerRef, withAuthors } from '../../core/player-ref.ts'
import { markNew } from '../../core/visits.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { libraryTexts } from '../library/schema.ts'
import { articles } from '../newspaper/schema.ts'
import { polls } from '../polls/schema.ts'
import { comments, gossip, updates } from './schema.ts'

/** Podpis pod wieściami, które ogłasza sama gra. */
const HERALD: PlayerRef = { id: 0, name: 'Herold', tag: '', tagSuffix: '' }

/** Ogłasza wieść. `authorId: null` to wieść od gry, np. o zwycięstwie nad strażnikiem portalu. */
export async function publishUpdate(
  tx: Tx,
  update: { title: string; body: string; authorId: number | null; fable?: boolean },
): Promise<number> {
  const [row] = await tx.insert(updates).values(update).returning()
  await markNew(tx, 'updates')
  return row!.id
}

export async function latestUpdates(tx: Executor, limit: number) {
  const rows = await tx.select().from(updates).orderBy(desc(updates.id)).limit(limit)
  return signUpdates(tx, rows)
}
export async function signUpdates<T extends { authorId: number | null }>(tx: Executor, rows: T[]) {
  const signed = await withAuthors(tx, rows)
  return signed.map((row) => (row.authorId === null ? { ...row, author: HERALD } : row))
}

// --- komentarze --------------------------------------------------------------------
export const COMMENT_SUBJECTS = ['gossip', 'update', 'article', 'text', 'poll'] as const
export type CommentSubject = (typeof COMMENT_SUBJECTS)[number]

const FOREIGN_KEYS = {
  gossip: 'gossipId',
  update: 'updateId',
  article: 'articleId',
  text: 'textId',
  poll: 'pollId',
} as const satisfies Record<CommentSubject, keyof typeof comments.$inferSelect>

export const commentTarget = (subject: CommentSubject, id: number) => ({ [FOREIGN_KEYS[subject]]: id })
export const commentsOn = (subject: CommentSubject, id: number) => eq(comments[FOREIGN_KEYS[subject]], id)

/** Liczba komentarzy pod każdym z podanych tekstów. */
export async function commentCounts(
  tx: Executor,
  subject: CommentSubject,
  ids: number[],
): Promise<Map<number, number>> {
  if (!ids.length) return new Map()
  const key = comments[FOREIGN_KEYS[subject]]
  const rows = await tx
    .select({ id: key, count: count() })
    .from(comments)
    .where(inArray(key, ids))
    .groupBy(key)
  return new Map(rows.map((row) => [row.id!, row.count]))
}
/** Dołącza do wierszy liczbę komentarzy. */
export async function withCommentCounts<T extends { id: number }>(
  tx: Executor,
  subject: CommentSubject,
  rows: T[],
): Promise<(T & { comments: number })[]> {
  const counts = await commentCounts(
    tx,
    subject,
    rows.map((row) => row.id),
  )
  return rows.map((row) => ({ ...row, comments: counts.get(row.id) ?? 0 }))
}

/** Sprawdza, czy tekst jest dostępny dla czytelników. Zwraca null, gdy nie ma go czym komentować. */
export async function findSubject(
  tx: Executor,
  subject: CommentSubject,
  id: number,
): Promise<{ fable: boolean } | null> {
  switch (subject) {
    case 'gossip': {
      const [row] = await tx
        .select({ fable: gossip.fable })
        .from(gossip)
        .where(and(eq(gossip.id, id), isNotNull(gossip.publishedAt)))
      return row ?? null
    }
    case 'update': {
      const [row] = await tx.select({ fable: updates.fable }).from(updates).where(eq(updates.id, id))
      return row ?? null
    }
    case 'article':
      return found(
        tx
          .select({ id: articles.id })
          .from(articles)
          .where(and(eq(articles.id, id), isNotNull(articles.issueId))),
      )
    case 'text':
      return found(
        tx
          .select({ id: libraryTexts.id })
          .from(libraryTexts)
          .where(and(eq(libraryTexts.id, id), isNotNull(libraryTexts.acceptedAt))),
      )
    case 'poll':
      return found(tx.select({ id: polls.id }).from(polls).where(eq(polls.id, id)))
  }
}
const found = async (rows: PromiseLike<unknown[]>) => ((await rows).length ? { fable: false } : null)
