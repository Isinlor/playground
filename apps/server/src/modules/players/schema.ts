import { index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { createdAt, id, playerRef } from '../../core/schema.ts'

/** Wpisy reputacji; reputacja gracza to suma ich punktów (mogą być ujemne). */
export const reputationEntries = pgTable(
  'reputation_entries',
  {
    id: id(),
    playerId: playerRef().notNull(),
    points: integer('points').notNull(),
    description: text('description').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('reputation_entries_player_idx').on(t.playerId)],
)
