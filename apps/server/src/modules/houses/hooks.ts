import { eq, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { houses } from './schema.ts'
import { giveUpHouses } from './service.ts'

const POINTS_PER_RESET = 2

export const hooks: ModuleHooks = {
  async every(tx) {
    await tx.update(houses).set({ buildPoints: sql`${houses.buildPoints} + ${POINTS_PER_RESET}` })
  },
  async daily(tx) {
    await tx.update(houses).set({ lodgerMovedOut: false }).where(eq(houses.lodgerMovedOut, true))
  },
  resetPlayer: giveUpHouses,
  async newEra(tx) {
    await tx.delete(houses)
  },
}
