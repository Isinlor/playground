import { and, eq, lt, or, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { logEntries } from '../../core/schema.ts'
import { env } from '../../env.ts'

/** Liczą się całe dni: wpis z dnia granicznego zostaje, niezależnie od godziny. */
const olderThan = (days: number) =>
  lt(
    logEntries.createdAt,
    sql`(date_trunc('day', now() at time zone ${env.TZ_GAME}) - make_interval(days => ${days}))
      at time zone ${env.TZ_GAME}`,
  )

export const hooks: ModuleHooks = {
  /** Niezapisane wpisy żyją trzy tygodnie, a raporty szpiegów tylko trzy dni. */
  async daily(tx) {
    await tx
      .delete(logEntries)
      .where(
        and(
          eq(logEntries.saved, false),
          or(olderThan(21), and(eq(logEntries.category, 'espionage'), olderThan(3))),
        ),
      )
  },
  async resetPlayer(tx, playerId) {
    await tx.delete(logEntries).where(eq(logEntries.playerId, playerId))
  },
  async newEra(tx) {
    await tx.delete(logEntries)
  },
}
