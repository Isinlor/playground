import type { Skill, Stat } from '@orodlin/shared'
import type { Player } from '../../core/schema.ts'

/** Ile punktów cechy lub umiejętności waży tyle co jeden poziom postaci. */
export const RANK_WEIGHTS: Record<Stat | Skill, number> = {
  agility: 40,
  strength: 40,
  intelligence: 40,
  willpower: 40,
  speed: 40,
  endurance: 40,
  herbalism: 40,
  smithing: 4,
  fletching: 4,
  jewelling: 4,
  alchemy: 4,
  attack: 4,
  shooting: 4,
  magic: 4,
  breeding: 4,
  robbery: 4,
  smelting: 4,
  dodge: 6,
  lumberjacking: 6,
  leadership: 8,
  mining: 20,
  espionage: 50,
}

/** Punkty rankingowe: poziom oraz ważona suma cech i umiejętności. */
export const rankPoints = (player: Pick<Player, Stat | Skill | 'level'>): number =>
  Object.entries(RANK_WEIGHTS).reduce(
    (points, [key, weight]) => points + player[key as Stat | Skill] / weight,
    player.level,
  )
