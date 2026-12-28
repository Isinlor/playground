import { eq, lte, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { ENERGY_CAP } from '../../core/resets.ts'
import { jailSentences, players } from '../../core/schema.ts'

/** Błogosławieństwo zdrowia dolicza się co reset, także ponad pełne zdrowie. */
const blessing = sql`(case when ${players.blessing} = 'hp' then ${players.blessingValue} else 0 end)`

/** Zwykła regeneracja omija więźniów; w celi zdrowie i energia wracają znacznie wolniej. */
export const hooks: ModuleHooks = {
  async every(tx) {
    await tx
      .update(players)
      .set({ hp: sql`least(${players.hp} + round(${players.maxHp} / 4.0), ${players.maxHp}) + ${blessing}` })
      .where(eq(players.location, 'jail'))
    // Tylko łotrzyk dostaje trochę energii, by miał siłę obmyślać ucieczkę.
    await tx
      .update(players)
      .set({
        energy: sql`least(round((${players.energy} + ${players.maxEnergy} / 5)::numeric, 2), ${ENERGY_CAP} * ${players.maxEnergy})`,
      })
      .from(jailSentences)
      .where(sql`${jailSentences.playerId} = ${players.id} and ${jailSentences.canEscape}`)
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
