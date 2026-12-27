import { integer, pgTable, text } from 'drizzle-orm/pg-core'
import { createdAt, id, players } from '../../core/schema.ts'

/** Wieści ogłaszane przez władze i heroldów. */
export const newsUpdates = pgTable('news_updates', {
  id: id(),
  authorId: integer('author_id').references(() => players.id, { onDelete: 'set null' }),
  /** Podpis ogłoszenia, gdy nie napisał go gracz. */
  signature: text('signature').notNull().default(''),
  title: text('title').notNull(),
  body: text('body').notNull(),
  createdAt: createdAt(),
})
