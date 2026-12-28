import type { ModuleHooks } from '../../core/hooks.ts'
import { inactivityReminders } from './inactivity.ts'
import { deliver } from './letters.ts'

export const hooks: ModuleHooks = {
  async daily(tx) {
    deliver(await inactivityReminders(tx))
  },
}
