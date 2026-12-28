import { sql } from 'drizzle-orm'
import { boolean, check, index, integer, pgTable, primaryKey, text } from 'drizzle-orm/pg-core'
import { at, playerRef } from '../../core/schema.ts'

/** Zadania, które gracz ma już za sobą: ukończone albo porzucone. */
export const takenQuests = pgTable(
  'taken_quests',
  {
    playerId: playerRef().notNull(),
    quest: text('quest').notNull(),
    takenAt: at('taken_at').notNull().defaultNow(),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.quest] }), index('taken_quests_quest_idx').on(t.quest)],
)

/** Ustawienia zmienione przez władze. Zadanie bez wiersza działa według swoich ustawień domyślnych. */
export const questSettings = pgTable(
  'quest_settings',
  {
    quest: text('quest').primaryKey(),
    enabled: boolean('enabled').notNull(),
    place: text('place').notNull(),
    /** Szansa w procentach przy każdych odwiedzinach miejsca. */
    chance: integer('chance').notNull(),
    /** Jedyny dzień roku, w którym zadanie się pojawia, np. „12-06”. */
    day: text('day'),
  },
  (t) => [
    check('quest_settings_chance_check', sql`${t.chance} between 0 and 100`),
    check('quest_settings_day_check', sql`${t.day} ~ '^[0-1][0-9]-[0-3][0-9]$'`),
  ],
)
