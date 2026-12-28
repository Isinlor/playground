import type { ModuleHooks } from '../../core/hooks.ts'
import { announcements } from './schema.ts'

export const hooks: ModuleHooks = {
  async newEra(tx) {
    await tx.delete(announcements)
  },
}
