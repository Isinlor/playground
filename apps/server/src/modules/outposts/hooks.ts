import { OUTPOST_UNITS, type OutpostArmy, type OutpostUnit, outpostUpkeep } from '@orodlin/shared'
import { asc } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import type { Tx } from '../../db/client.ts'
import { type Outpost, outposts } from './schema.ts'
import { beastsOf, razeOutpost, removeOutpost, updateOutpost, veteransOf } from './service.ts'

const TURNS_PER_RESET = 2
const REST = 100
const allOutposts = (tx: Tx) => tx.select().from(outposts).orderBy(asc(outposts.playerId)).for('update')

/** Dodatkowe Punkty Akcji za liczne wojsko: po jednym za każde potrojenie dwóch setek. */
export function extraTurns(soldiers: number): number {
  const hundreds = Math.ceil((soldiers + 1) / 200)
  let extra = 0
  while (3 ** extra < hundreds) extra++
  return extra
}

async function restArmies(tx: Tx): Promise<void> {
  for (const outpost of await allOutposts(tx)) {
    const extra = extraTurns(outpost.warriors + outpost.archers)
    await updateOutpost(tx, outpost.playerId, {
      turns: outpost.turns + TURNS_PER_RESET + (extra ? rng.float() * extra : 0),
      fatigue: Math.max(outpost.fatigue - REST, 0),
      attacks: 0,
    })
  }
}

/** Kolejność odejść: łucznicy, najlepsi obrońcy, zostają do samego końca. */
const DISMISSAL_ORDER: readonly OutpostUnit[] = ['warriors', 'catapults', 'barricades', 'archers']
/**
 * Wojsko, na które starczyło żołdu. Ostatnia grupa zostaje w ułamku, bo dług nie dzieli się równo przez jej
 * żołd; ułamek zaokrągla się dopiero przy zapisie.
 */
export function dismissUnpaid(outpost: Pick<Outpost, OutpostUnit>, debt: number): OutpostArmy {
  const { warriors, archers, catapults, barricades } = outpost
  const army = { warriors, archers, catapults, barricades }
  let left = debt
  for (const unit of DISMISSAL_ORDER) {
    const { wage } = OUTPOST_UNITS[unit]
    const paid = Math.min(left, army[unit] * wage)
    army[unit] -= paid / wage
    left -= paid
  }
  return army
}

async function payArmies(tx: Tx): Promise<void> {
  for (const outpost of await allOutposts(tx)) {
    const { playerId } = outpost
    const specials = (await beastsOf(tx, playerId)).length + (await veteransOf(tx, playerId)).length
    const cost = outpostUpkeep(outpost, specials, outpost.upkeepBonus)
    const paid = Math.min(cost, outpost.gold)
    const army = dismissUnpaid(outpost, cost - paid)
    if (paid < cost) {
      await addLog(
        tx,
        playerId,
        'Twoja strażnica niszczeje, a nieopłaceni żołnierze opuszczają cię!',
        'fight',
      )
    }
    // Bez załogi strażnica z dnia na dzień popada w ruinę.
    const size = army.warriors + army.archers < 1 ? outpost.size - 1 : outpost.size
    if (!size) {
      await razeOutpost(tx, playerId)
      await addLog(tx, playerId, 'Opuszczona przez żołnierzy strażnica popadła w ruinę.', 'fight')
      continue
    }
    if (size < outpost.size) {
      await addLog(
        tx,
        playerId,
        `W twojej strażnicy nie ma żadnych żołnierzy. Jej rozmiar zmalał do ${size}.`,
        'fight',
      )
    }
    await updateOutpost(tx, playerId, {
      warriors: Math.round(army.warriors),
      archers: Math.round(army.archers),
      catapults: Math.round(army.catapults),
      barricades: Math.round(army.barricades),
      size,
      gold: outpost.gold - paid,
    })
  }
}

export const hooks: ModuleHooks = {
  every: restArmies,
  daily: payArmies,
  resetPlayer: (tx, playerId) => removeOutpost(tx, playerId),
  async newEra(tx) {
    await tx.delete(outposts)
  },
}
