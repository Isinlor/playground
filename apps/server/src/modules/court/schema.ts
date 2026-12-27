import { index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { at, authorRef, createdAt, id } from '../../core/schema.ts'

export const COURT_KINDS = ['rule', 'case', 'verdict'] as const
export type CourtKind = (typeof COURT_KINDS)[number]

/** Przepisy, toczące się sprawy i wyroki. */
export const courtTexts = pgTable(
  'court_texts',
  {
    id: id(),
    kind: text('kind').$type<CourtKind>().notNull(),
    title: text('title').notNull(),
    body: text('body').notNull(),
    updatedAt: at('updated_at').notNull().defaultNow(),
  },
  (t) => [index('court_texts_kind_idx').on(t.kind)],
)
/** Wypowiedzi sądu w toku rozprawy. */
export const courtStatements = pgTable(
  'court_statements',
  {
    id: id(),
    textId: integer('text_id')
      .notNull()
      .references(() => courtTexts.id, { onDelete: 'cascade' }),
    authorId: authorRef(),
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('court_statements_text_idx').on(t.textId)],
)
