import { STAT_GENITIVE, type Stat } from '@orodlin/shared'
import type { Item, Player } from '../../core/schema.ts'

type CraftStats = Record<Stat, number>
/** Pierścienie siły, inteligencji i zręczności; tylko te rozpoznaje kuźnia i tartak. */
export const TRAIT_RINGS: readonly Stat[] = ['strength', 'intelligence', 'agility']

/**
 * Cechy, z których korzysta warsztat: własne i z założonych pierścieni. Warsztat zna tylko
 * wymienione cechy, a każdy inny pierścień dodaje zręczność - tak liczyła oryginalna gra.
 */
export function craftStats(
  player: Pick<Player, Stat>,
  equipped: readonly Pick<Item, 'type' | 'name' | 'power'>[],
  known: readonly Stat[],
): CraftStats {
  const { strength, agility, intelligence, willpower, speed, endurance } = player
  const stats = { strength, agility, intelligence, willpower, speed, endurance }
  for (const { type, name, power } of equipped) {
    if (type !== 'ring') continue
    const stat = known.find((candidate) => name.endsWith(` ${STAT_GENITIVE[candidate]}`))
    stats[stat ?? 'agility'] += power
  }
  return stats
}
