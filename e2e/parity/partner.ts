import type { LegacyPlayer } from './legacy.ts'
import type { ModernPlayer } from './modern.ts'
import type { Pair, Scenario } from './scenario.ts'
import { BASE_PLAYER, EMPTY, flatten, type State } from './state.ts'

/** Drugi gracz w scenariuszu: sprzedawca, współlokator, obdarowany. Każda para z próby ma własnego. */

const partners = new Map<LegacyPlayer | ModernPlayer, LegacyPlayer | ModernPlayer>()
const ID_OFFSET = 100

export function partnerOf<P extends LegacyPlayer | ModernPlayer>(player: P): P {
  const partner = partners.get(player)
  if (!partner) throw new Error('Scenariusz nie zaprosił drugiego gracza')
  return partner as P
}
const partnerPair = ({ legacy, modern }: Pair): Pair => ({
  legacy: partnerOf(legacy),
  modern: partnerOf(modern),
})

/** Ustawia drugiego gracza przed każdą próbą; używać jako `before`. */
export const withPartner =
  (state: Partial<State>): NonNullable<Scenario['before']> =>
  async (pair) => {
    if (!partners.has(pair.legacy)) {
      const { LegacyPlayer } = await import('./legacy.ts')
      const { ModernPlayer } = await import('./modern.ts')
      const name = `Partner ${pair.legacy.name}`
      const legacy = new LegacyPlayer(pair.legacy.id + ID_OFFSET, name)
      const modern = new ModernPlayer(name)
      await legacy.create()
      await modern.create()
      partners.set(pair.legacy, legacy)
      partners.set(pair.modern, modern)
    }
    const { legacy, modern } = partnerPair(pair)
    const full = { ...EMPTY, ...state, player: { ...BASE_PLAYER, ...state.player } }
    await Promise.all([legacy.put(full), modern.put(full)])
  }

/** Stan drugiego gracza po akcji; używać jako `extra`. */
export const partnerState: NonNullable<Scenario['extra']> = async (pair) => {
  const { legacy, modern } = partnerPair(pair)
  const flat = async (player: LegacyPlayer | ModernPlayer) =>
    Object.fromEntries([...flatten(await player.take())].map(([key, value]) => [`partner: ${key}`, value]))
  return { legacy: await flat(legacy), modern: await flat(modern) }
}
