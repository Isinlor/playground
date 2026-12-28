import { isNotNull } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { awardAchievements } from './achievements.ts'
import { characterVerifications } from './schema.ts'

export const hooks: ModuleHooks = {
  every: awardAchievements,
  /** Reputacja, osiągnięcia i rangi zostają; znikają tylko rozpatrzone podania do Mistrzów Gry. */
  async newEra(tx) {
    await tx.delete(characterVerifications).where(isNotNull(characterVerifications.decidedAt))
  },
}
