import { sql } from 'drizzle-orm'
import { check, pgTable, smallint } from 'drizzle-orm/pg-core'
import { playerRef } from '../../core/schema.ts'

/** Licencje drwalskie: 1 = sosny, 2 = także leszczyny, 3 = także cisy, 4 = także wiązy. */
export const lumberLicences = pgTable(
  'lumber_licences',
  {
    playerId: playerRef().primaryKey(),
    level: smallint('level').notNull(),
  },
  (t) => [check('lumber_licences_level_check', sql`${t.level} between 1 and 4`)],
)
