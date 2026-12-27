import { index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { createdAt, id, playerRef, players } from '../../core/schema.ts'

/** Zakładki profilu, które gracz pisze o swojej postaci. */
export const profileSections = pgTable(
  'profile_sections',
  {
    id: id(),
    playerId: playerRef().notNull(),
    title: text('title').notNull(),
    /** BBCode; nigdy surowy HTML. */
    content: text('content').notNull().default(''),
    position: integer('position').notNull(),
  },
  (t) => [index('profile_sections_player_idx').on(t.playerId, t.position)],
)

/** Historia zmian imion (dawny plik `change_name_log`). */
export const nameChanges = pgTable(
  'name_changes',
  {
    id: id(),
    playerId: playerRef().notNull(),
    oldName: text('old_name').notNull(),
    newName: text('new_name').notNull(),
    /** Kto z władz zmienił imię; null = sam gracz. */
    changedById: integer('changed_by_id').references(() => players.id, { onDelete: 'set null' }),
    reason: text('reason').notNull().default(''),
    createdAt: createdAt(),
  },
  (t) => [index('name_changes_player_idx').on(t.playerId)],
)
