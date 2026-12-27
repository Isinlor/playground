import { index, pgTable, text } from 'drizzle-orm/pg-core'
import { createdAt, id, playerRef } from '../../core/schema.ts'

/** Płatne ogłoszenia mieszkańców wyświetlane w miastach. */
export const announcements = pgTable(
  'announcements',
  {
    id: id(),
    authorId: playerRef('author_id').notNull(),
    title: text('title').notNull(),
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('announcements_created_idx').on(t.createdAt)],
)
