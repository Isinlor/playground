import { pgTable, text } from 'drizzle-orm/pg-core'
import { authorRef, createdAt, id } from '../../core/schema.ts'

/** Spis zmian widocznych dla graczy. */
export const changes = pgTable('changes', {
  id: id(),
  authorId: authorRef(),
  /** Miejsce w grze, którego dotyczy zmiana. */
  place: text('place').notNull(),
  body: text('body').notNull(),
  createdAt: createdAt(),
})
