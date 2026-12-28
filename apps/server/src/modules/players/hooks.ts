import type { ModuleHooks } from '../../core/hooks.ts'
import { awardAchievements } from './achievements.ts'

export const hooks: ModuleHooks = {
  every: awardAchievements,
}
