import { and, eq } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { encounters } from '../../core/schema.ts'
import { QUEST_KIND } from './journey.ts'
import { takenQuests } from './schema.ts'

export const hooks: ModuleHooks = {
  /** Restart postaci przerywa zadanie, ale nie pozwala przejść ukończonych jeszcze raz. */
  async resetPlayer(tx, playerId, hard) {
    await tx.delete(encounters).where(and(eq(encounters.playerId, playerId), eq(encounters.kind, QUEST_KIND)))
    if (hard) await tx.delete(takenQuests).where(eq(takenQuests.playerId, playerId))
  },
}
