import { eq } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { growHerbs } from './farm.ts'
import { geologistReports } from './mines.ts'
import { farms, mineDeposits, mineSearches } from './schema.ts'

const BELONGINGS = [farms, mineDeposits, mineSearches]

export const hooks: ModuleHooks = {
  every: growHerbs,
  daily: geologistReports,

  /** Restart postaci zabiera farmy razem z uprawami oraz kopalnie. */
  async resetPlayer(tx, playerId) {
    for (const table of BELONGINGS) await tx.delete(table).where(eq(table.playerId, playerId))
  },
  async newEra(tx) {
    for (const table of BELONGINGS) await tx.delete(table)
  },
}
