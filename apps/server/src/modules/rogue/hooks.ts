import { and, eq, gt, inArray, or, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { PLAYER_OFFENCES, rogueEscapes, rogueKnownBeasts, rogueOffences } from './schema.ts'

export const hooks: ModuleHooks = {
  async every(tx) {
    // Razem z próbami znikają zamachy, więc dusze ofiar mogą wrócić do ciał.
    await tx.delete(rogueOffences)
    await tx
      .update(rogueEscapes)
      .set({ rememberedResets: sql`${rogueEscapes.rememberedResets} - 1` })
      .where(gt(rogueEscapes.rememberedResets, 0))
  },
  async resetPlayer(tx, playerId) {
    await tx.delete(rogueEscapes).where(eq(rogueEscapes.playerId, playerId))
    await tx.delete(rogueKnownBeasts).where(eq(rogueKnownBeasts.rogueId, playerId))
    await tx
      .delete(rogueOffences)
      .where(
        or(
          eq(rogueOffences.rogueId, playerId),
          and(eq(rogueOffences.targetId, playerId), inArray(rogueOffences.kind, [...PLAYER_OFFENCES])),
        ),
      )
  },
  async newEra(tx) {
    for (const table of [rogueEscapes, rogueKnownBeasts, rogueOffences]) await tx.delete(table)
  },
}
