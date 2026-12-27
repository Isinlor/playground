import type { Skill, Stat } from '@orodlin/shared'
import type { Player } from '../../core/schema.ts'

/** O ile dzieli się sumę cech z danej grupy, zanim doda się ją do punktów rankingowych. */
const DIVISORS: [number, (Stat | Skill)[]][] = [
  [40, ['agility', 'strength', 'intelligence', 'willpower', 'speed', 'endurance', 'herbalism']],
  [
    4,
    [
      'smithing',
      'fletching',
      'jewelling',
      'alchemy',
      'attack',
      'shooting',
      'magic',
      'breeding',
      'robbery',
      'smelting',
    ],
  ],
  [6, ['dodge', 'lumberjacking']],
  [8, ['leadership']],
  [20, ['mining']],
  [50, ['espionage']],
]

/** Punkty rankingowe: poziom oraz ważona suma cech i umiejętności. */
export const rankPoints = (player: Pick<Player, Stat | Skill | 'level'>): number =>
  DIVISORS.reduce(
    (points, [divisor, keys]) => points + keys.reduce((sum, key) => sum + player[key], 0) / divisor,
    player.level,
  )
