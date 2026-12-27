import type { CharacterClass } from '@orodlin/shared'
import { pgTable, text } from 'drizzle-orm/pg-core'
import { playerRef } from '../../core/schema.ts'

/** Łotrzyk ukrywa swoją profesję: inni widzą podaną tu fałszywą klasę. */
export const rogueDisguises = pgTable('rogue_disguises', {
  playerId: playerRef().primaryKey(),
  class: text('class').$type<CharacterClass>().notNull(),
})
