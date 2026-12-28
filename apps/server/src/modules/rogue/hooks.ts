import { eq, gt, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { rogueEscapes, rogueOffences } from './schema.ts'

export const hooks: ModuleHooks = {
  async every(tx) {
    await tx.delete(rogueOffences)
    await tx
      .update(rogueEscapes)
      .set({ rememberedResets: sql`${rogueEscapes.rememberedResets} - 1` })
      .where(gt(rogueEscapes.rememberedResets, 0))
  },
  async resetPlayer(tx, playerId) {
    await tx.delete(rogueEscapes).where(eq(rogueEscapes.playerId, playerId))
  },
}
