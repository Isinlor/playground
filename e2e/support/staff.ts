import { desc, eq } from 'drizzle-orm'
import type { Game, Session } from './fixtures.ts'

/** Rangi z `roles.json`. */
export const RANK = {
  administrator: 1,
  resident: 2,
  adventurer: 3,
  viceroy: 4,
  prince: 5,
  judge: 8,
  lawyer: 9,
  juror: 10,
  builder: 11,
  gameMaster: 13,
  chiefBuilder: 22,
} as const

/** Najmniejszy możliwy obrazek. */
export const PNG = Buffer.from(
  'iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mNk+M9QDwADhgGAWjR9awAAAABJRU5ErkJggg==',
  'base64',
)

/** Wpisy, które osoba z władz zostawiła w dzienniku władz, od najnowszego. */
export const actionsOf = (game: Game, official: Session) => {
  const { staffActions } = game.schema
  return game.db
    .select()
    .from(staffActions)
    .where(eq(staffActions.actorId, official.id))
    .orderBy(desc(staffActions.id))
}
/** Dziennik gracza, od najnowszego wpisu. */
export const logOf = (game: Game, playerId: number) => {
  const { logEntries } = game.schema
  return game.db
    .select()
    .from(logEntries)
    .where(eq(logEntries.playerId, playerId))
    .orderBy(desc(logEntries.id))
}
