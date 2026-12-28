import { integer, pgTable, primaryKey, text } from 'drizzle-orm/pg-core'
import { playerRef } from '../../core/schema.ts'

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

/** Przestępstwa, które przy powtarzaniu na tej samej ofierze stają się coraz trudniejsze. */
export type OffenceKind =
  | 'player_theft'
  | 'tribe_theft'
  | 'stall_theft'
  | 'player_espionage'
  | 'tribe_espionage'
  | 'player_assassination'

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
