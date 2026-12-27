import { index, pgTable, text } from 'drizzle-orm/pg-core'
import { at, id, playerRef } from '../../core/schema.ts'

/** Prywatny notatnik gracza. */
export const notes = pgTable(
  'notes',
  {
    id: id(),
    playerId: playerRef().notNull(),
    body: text('body').notNull(),
    updatedAt: at('updated_at').notNull().defaultNow(),
  },
  (t) => [index('notes_player_idx').on(t.playerId, t.updatedAt)],
)
