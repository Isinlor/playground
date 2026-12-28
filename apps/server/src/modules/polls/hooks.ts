import type { ModuleHooks } from '../../core/hooks.ts'
import { polls } from './schema.ts'
import { passDay } from './service.ts'

export const hooks: ModuleHooks = {
  daily: passDay,
  async newEra(tx) {
    await tx.delete(polls)
  },
}
