import { sql } from 'drizzle-orm'
import { check, index, integer, pgTable, primaryKey, smallint, text } from 'drizzle-orm/pg-core'
import { at, authorRef, createdAt, id, playerRef } from '../../core/schema.ts'

export const TEXT_KINDS = ['tale', 'poetry', 'book', 'workshop'] as const
export type TextKind = (typeof TEXT_KINDS)[number]

/** Cykl utworów jednego autora. */
export const librarySeries = pgTable(
  'library_series',
  { id: id(), authorId: authorRef(), title: text('title').notNull() },
  (t) => [index('library_series_author_idx').on(t.authorId)],
)
export const libraryTexts = pgTable(
  'library_texts',
  {
    id: id(),
    kind: text('kind').$type<TextKind>().notNull(),
    title: text('title').notNull(),
    body: text('body').notNull(),
    authorId: authorRef(),
    /** Zapamiętane imię: autor, który opuścił krainę, zostaje na okładce. */
    authorName: text('author_name').notNull(),
    seriesId: integer('series_id').references(() => librarySeries.id, { onDelete: 'set null' }),
    /** null = tekst czeka na decyzję bibliotekarza. */
    acceptedAt: at('accepted_at'),
    views: integer('views').notNull().default(0),
    createdAt: createdAt(),
  },
  (t) => [
    index('library_texts_kind_idx').on(t.kind, t.acceptedAt),
    index('library_texts_author_idx').on(t.authorId),
    index('library_texts_series_idx').on(t.seriesId),
  ],
)
export type LibraryText = typeof libraryTexts.$inferSelect
const textRef = () =>
  integer('text_id')
    .notNull()
    .references(() => libraryTexts.id, { onDelete: 'cascade' })

export const libraryRatings = pgTable(
  'library_ratings',
  { textId: textRef(), playerId: playerRef().notNull(), score: smallint('score').notNull() },
  (t) => [
    primaryKey({ columns: [t.textId, t.playerId] }),
    check('library_ratings_score_check', sql`${t.score} between 1 and 10`),
  ],
)
export const libraryReads = pgTable(
  'library_reads',
  { textId: textRef(), playerId: playerRef().notNull() },
  (t) => [primaryKey({ columns: [t.textId, t.playerId] })],
)
