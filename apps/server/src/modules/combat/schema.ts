import type { Stat } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import { check, doublePrecision, index, integer, jsonb, pgTable, primaryKey, text } from 'drizzle-orm/pg-core'
import { createdAt, id, playerRef, players } from '../../core/schema.ts'

/** Ile każdej cechy gracz wyćwiczył w szkole. Zostaje mu to po odzyskaniu Astralnych Punktów. */
export const trainedStats = pgTable(
  'trained_stats',
  {
    playerId: playerRef().notNull(),
    stat: text('stat').$type<Stat>().notNull(),
    amount: doublePrecision('amount').notNull(),
  },
  (t) => [
    primaryKey({ columns: [t.playerId, t.stat] }),
    check('trained_stats_amount_check', sql`${t.amount} >= 0`),
  ],
)

export type FightWinner = 'attacker' | 'defender' | 'none'
/**
 * Historia pojedynków. Każda walka ma dwa wpisy, po jednym w historii każdego z walczących,
 * więc restart postaci czyści tylko jej własną historię.
 */
export const fightLogs = pgTable(
  'fight_logs',
  {
    id: id(),
    ownerId: playerRef('owner_id').notNull(),
    attackerId: integer('attacker_id').references(() => players.id, { onDelete: 'set null' }),
    defenderId: integer('defender_id').references(() => players.id, { onDelete: 'set null' }),
    winner: text('winner').$type<FightWinner>().notNull(),
    /** Przebieg walki cios po ciosie (BBCode), jeśli właściciel wpisu chce go dostawać. */
    report: jsonb('report').$type<string[]>(),
    createdAt: createdAt(),
  },
  (t) => [index('fight_logs_owner_idx').on(t.ownerId, t.id)],
)
