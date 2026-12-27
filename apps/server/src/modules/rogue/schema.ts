import { integer, pgTable } from 'drizzle-orm/pg-core'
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
