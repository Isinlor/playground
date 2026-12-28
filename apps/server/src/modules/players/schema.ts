import { sql } from 'drizzle-orm'
import { boolean, index, integer, pgTable, primaryKey, text, uniqueIndex } from 'drizzle-orm/pg-core'
import { at, createdAt, id, playerRef, players } from '../../core/schema.ts'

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

/** Zdobyte osiągnięcia; ich opisy i progi są w `content/achievements.json`. */
export const playerAchievements = pgTable(
  'player_achievements',
  {
    playerId: playerRef().notNull(),
    key: text('key').notNull(),
    earnedAt: at('earned_at').notNull().defaultNow(),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.key] }), index('player_achievements_key_idx').on(t.key)],
)

/** Ile razy inni otworzyli profil gracza. */
export const profileVisits = pgTable('profile_visits', {
  playerId: playerRef().primaryKey(),
  visits: integer('visits').notNull().default(0),
})

/** Podania o uznanie postaci za fabularną, rozpatrywane przez Mistrzów Gry. */
export const characterVerifications = pgTable(
  'character_verifications',
  {
    id: id(),
    playerId: playerRef().notNull(),
    /** Kto zajął się podaniem; null = jeszcze nikt. */
    verifierId: integer('verifier_id').references(() => players.id, { onDelete: 'set null' }),
    accepted: boolean('accepted'),
    comment: text('comment').notNull().default(''),
    createdAt: createdAt(),
    decidedAt: at('decided_at'),
  },
  (t) => [
    uniqueIndex('character_verifications_pending_unique').on(t.playerId).where(sql`${t.decidedAt} is null`),
  ],
)
