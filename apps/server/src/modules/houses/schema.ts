import type { Town } from '@orodlin/shared'
import { integer, pgTable, text, uniqueIndex } from 'drizzle-orm/pg-core'
import { id, playerRef } from '../../core/schema.ts'

const STARTING_BUILD_POINTS = 10

/** Domy graczy: najwyżej jeden w każdym mieście. */
export const houses = pgTable(
  'houses',
  {
    id: id(),
    ownerId: playerRef('owner_id').notNull(),
    town: text('town').$type<Town>().notNull(),
    /** Punkty budowlane, za które rozbudowuje się dom. */
    buildPoints: integer('build_points').notNull().default(STARTING_BUILD_POINTS),
  },
  (t) => [uniqueIndex('houses_owner_town_unique').on(t.ownerId, t.town)],
)
