import { eq } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { playerSpells } from '../../core/schema.ts'

export const hooks: ModuleHooks = {
  resetPlayer: async (tx, playerId) => {
    await tx.delete(playerSpells).where(eq(playerSpells.playerId, playerId))
  },
  newEra: async (tx) => {
    await tx.delete(playerSpells)
  },
}
