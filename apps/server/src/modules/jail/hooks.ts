import { eq, lte, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { ENERGY_CAP } from '../../core/resets.ts'
import { jailSentences, players } from '../../core/schema.ts'

/** Pełne zdrowie więźnia razem z błogosławieństwem, które je podnosi. */
const fullHealth = sql`(${players.maxHp} + case when ${players.blessing} = 'hp' then ${players.blessingValue} else 0 end)`

/** Zwykła regeneracja omija więźniów; w celi zdrowie i energia wracają znacznie wolniej. */
export const hooks: ModuleHooks = {
  async every(tx) {
    await tx
      .update(players)
      .set({ hp: sql`least(${players.hp} + ceil(${players.maxHp} / 4.0), ${fullHealth})` })
      .where(eq(players.location, 'jail'))
    // Tylko łotrzyk dostaje trochę energii, by miał siłę obmyślać ucieczkę.
    await tx
      .update(players)
      .set({
        energy: sql`least(${players.energy} + ${players.maxEnergy} / 5, ${ENERGY_CAP} * ${players.maxEnergy})`,
      })
      .from(jailSentences)
      .where(sql`${jailSentences.playerId} = ${players.id} and ${jailSentences.canEscape}`)
    await tx.update(jailSentences).set({ duration: sql`${jailSentences.duration} - 1` })
    await tx
      .update(players)
      .set({ location: sql`${jailSentences.returnTo}` })
      .from(jailSentences)
      .where(sql`${jailSentences.playerId} = ${players.id} and ${jailSentences.duration} <= 0`)
    await tx.delete(jailSentences).where(lte(jailSentences.duration, 0))
  },
  async daily(tx) {
    await tx.update(players).set({ hp: fullHealth }).where(eq(players.location, 'jail'))
  },
}
