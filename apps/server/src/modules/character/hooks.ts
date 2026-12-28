import { eq } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { rogueDisguises } from './schema.ts'

export const hooks: ModuleHooks = {
  async resetPlayer(tx, playerId) {
    await tx.delete(rogueDisguises).where(eq(rogueDisguises.playerId, playerId))
  },
  async newEra(tx) {
    await tx.delete(rogueDisguises)
  },
}
