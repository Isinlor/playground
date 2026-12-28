import { and, eq, lt, or, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { logEntries } from '../../core/schema.ts'

const olderThan = (interval: string) => lt(logEntries.createdAt, sql`now() - ${interval}::interval`)

export const hooks: ModuleHooks = {
  /** Niezapisane wpisy żyją trzy tygodnie, a wywiadowcze tylko trzy dni. */
  async daily(tx) {
    await tx
      .delete(logEntries)
      .where(
        and(
          eq(logEntries.saved, false),
          or(olderThan('3 weeks'), and(eq(logEntries.category, 'rogue'), olderThan('3 days'))),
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
