import type { ModuleHooks } from '../../core/hooks.ts'
import { takenQuests } from './schema.ts'

export const hooks: ModuleHooks = {
  /** Restart postaci nie pozwala przejść zadań jeszcze raz, ale w nowej erze wszystko zaczyna się od początku. */
  async newEra(tx) {
    await tx.delete(takenQuests)
  },
}
