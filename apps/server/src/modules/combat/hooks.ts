import { and, eq, isNotNull, lt } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { setSetting } from '../../core/settings.ts'
import { fightLogs, trainedStats } from './schema.ts'

/** Tyle po resecie nikt nikogo nie atakuje, by wszyscy zdążyli dojść do siebie. */
const TRUCE_MS = 5 * 60_000
/** Po tylu dniach z historii znikają szczegółowe zapisy walk (sam wynik zostaje). */
const REPORT_DAYS = 14

export const hooks: ModuleHooks = {
  every: async (tx) => {
    await setSetting(tx, 'truceUntil', new Date(Date.now() + TRUCE_MS).toISOString())
  },
  daily: async (tx) => {
    const cutoff = new Date(Date.now() - REPORT_DAYS * 24 * 3600_000)
    await tx
      .update(fightLogs)
      .set({ report: null })
      .where(and(isNotNull(fightLogs.report), lt(fightLogs.createdAt, cutoff)))
  },
  /** Restart cofa cechy, ale nie pamięć o treningach: wracają, gdy młody gracz rozdzieli AP od nowa. */
  resetPlayer: async (tx, playerId) => {
    await tx.delete(fightLogs).where(eq(fightLogs.ownerId, playerId))
  },
  newEra: async (tx) => {
    for (const table of [trainedStats, fightLogs]) await tx.delete(table)
  },
}
