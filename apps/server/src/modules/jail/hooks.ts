import { eq, lte, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { jailSentences, players } from '../../core/schema.ts'

/** Wolniejszą regenerację więźniów opisuje reset w `core/resets.ts`. */
export const hooks: ModuleHooks = {
  async every(tx) {
    await tx.update(jailSentences).set({ duration: sql`${jailSentences.duration} - 1` })
    await tx
      .update(players)
      .set({
        location: sql`case when ${jailSentences.arrestedAt} in ('ardulith', 'mountains') then 'ardulith' else 'altara' end`,
      })
      .from(jailSentences)
      .where(sql`${jailSentences.playerId} = ${players.id} and ${jailSentences.duration} <= 0`)
    await tx.delete(jailSentences).where(lte(jailSentences.duration, 0))
  },
  /** O świcie wszyscy więźniowie są zdrowi, ale bez dodatku z błogosławieństwa. */
  async daily(tx) {
    await tx.update(players).set({ hp: players.maxHp }).where(eq(players.location, 'jail'))
  },
}
