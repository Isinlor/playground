import { integer, pgTable, primaryKey, text } from 'drizzle-orm/pg-core'
import { playerRef } from '../../core/schema.ts'
import { outpostBeasts } from '../outposts/schema.ts'

/** Ucieczki łotrzyka z lochów. Dopóki straż pamięta ostatnią, następny wyrok jest dłuższy. */
export const rogueEscapes = pgTable('rogue_escapes', {
  playerId: playerRef().primaryKey(),
  attempts: integer('attempts').notNull().default(0),
  successes: integer('successes').notNull().default(0),
  /** Ile resetów straż będzie jeszcze pamiętać ostatnią ucieczkę. */
  rememberedResets: integer('remembered_resets').notNull().default(0),
  /** Resety, których łotrzyk nie odsiedział przed ucieczką. */
  unservedResets: integer('unserved_resets').notNull().default(0),
})

/** Przestępstwa, których ofiarą jest gracz. */
export const PLAYER_OFFENCES = [
  'player_theft',
  'stall_theft',
  'player_espionage',
  'player_assassination',
] as const
/**
 * Przestępstwa pamiętane do resetu: przy powtarzaniu na tej samej ofierze stają się coraz trudniejsze,
 * a ofiary udanego skrytobójstwa nikt nie zdoła wskrzesić.
 */
export type OffenceKind = (typeof PLAYER_OFFENCES)[number] | 'tribe_theft' | 'tribe_espionage'

/** Ile razy od ostatniego resetu łotrzyk próbował szczęścia u tej samej ofiary (dawne `rogue_data`). */
export const rogueOffences = pgTable(
  'rogue_offences',
  {
    rogueId: playerRef('rogue_id').notNull(),
    kind: text('kind').$type<OffenceKind>().notNull(),
    /** Gracz albo klan, zależnie od rodzaju przestępstwa. */
    targetId: integer('target_id').notNull(),
    times: integer('times').notNull().default(1),
  },
  (t) => [primaryKey({ columns: [t.rogueId, t.kind, t.targetId] })],
)

/** Bestie w cudzych strażnicach, które łotrzyk wypatrzył; tylko na takie może się zaczaić. */
export const rogueKnownBeasts = pgTable(
  'rogue_known_beasts',
  {
    rogueId: playerRef('rogue_id').notNull(),
    beastId: integer('beast_id')
      .notNull()
      .references(() => outpostBeasts.id, { onDelete: 'cascade' }),
  },
  (t) => [primaryKey({ columns: [t.rogueId, t.beastId] })],
)
