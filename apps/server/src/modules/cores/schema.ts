import { index, integer, pgTable, real, text } from 'drizzle-orm/pg-core'
import { id, playerRef } from '../../core/schema.ts'

/** Gdzie przebywa chowaniec: na polanie właściciela, w jego strażnicy albo na rynku. */
export type CorePlace = 'glade' | 'outpost' | 'market'

export const playerCores = pgTable(
  'player_cores',
  {
    id: id(),
    ownerId: playerRef('owner_id').notNull(),
    /** Numer gatunku z `content/core-species.json`. */
    speciesId: integer('species_id').notNull(),
    name: text('name').notNull().default(''),
    attack: real('attack').notNull(),
    defence: real('defence').notNull(),
    speed: real('speed').notNull(),
    place: text('place').$type<CorePlace>().notNull().default('glade'),
  },
  (t) => [index('player_cores_owner_idx').on(t.ownerId)],
)
