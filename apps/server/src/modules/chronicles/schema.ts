import { index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { authorRef, createdAt, id } from '../../core/schema.ts'

/** Zapisy kronik: kto, co i w którym dniu ery. */
export const chronicleEntries = pgTable(
  'chronicle_entries',
  {
    id: id(),
    era: integer('era').notNull(),
    day: integer('day').notNull(),
    title: text('title').notNull(),
    body: text('body').notNull(),
    authorId: authorRef(),
    createdAt: createdAt(),
  },
  (t) => [index('chronicle_entries_day_idx').on(t.era, t.day)],
)
/** Wydarzenia zgłoszone kronikarzom przez graczy. */
export const chronicleProposals = pgTable('chronicle_proposals', {
  id: id(),
  /** Dzień lub dni słowami gracza, np. „112-115”. */
  days: text('days').notNull(),
  title: text('title').notNull(),
  body: text('body').notNull(),
  authorId: authorRef(),
  createdAt: createdAt(),
})
/** Dziennik zdarzeń losowych, z którego powstają statystyki w kronikach. */
export const worldEventLog = pgTable(
  'world_event_log',
  {
    id: id(),
    name: text('name').notNull(),
    era: integer('era').notNull(),
    /** Ilu graczy dotknęło zdarzenie. */
    players: integer('players').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('world_event_log_name_idx').on(t.name)],
)
