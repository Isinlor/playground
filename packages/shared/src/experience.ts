import type { CharacterClass, Race } from './enums.ts'

/** Punkty doświadczenia potrzebne, by awansować z podanego poziomu. */
export const expForNextLevel = (level: number): number =>
  Math.round(level ** 2 * Math.log(Math.E + (level - 1) / 100) * 50)

const HP_BY_RACE: Record<Race, number> = { human: 9, elf: 8, dwarf: 11, hobbit: 7, lizardman: 10, gnome: 7 }
const HP_BY_CLASS: Record<CharacterClass, number> = {
  artisan: -1,
  warrior: 1,
  mage: -2,
  barbarian: 2,
  rogue: 0,
}

export interface LevelUp {
  exp: number
  level: number
  levels: number
  ap: number
  maxHp: number
  maxEnergy: number
}

/** Rozlicza zdobyte doświadczenie; odpowiednik dawnego `Player::checkExp`. */
export function applyExperience(
  current: { level: number; exp: number; race: Race | null; class: CharacterClass | null },
  gained: number,
): LevelUp {
  let { level } = current
  let exp = current.exp + gained
  let ap = 0
  let levels = 0
  let needed = expForNextLevel(level)
  while (exp >= needed) {
    ap += 10 + Math.floor(0.35 * level)
    exp -= needed
    level++
    levels++
    needed = expForNextLevel(level)
  }
  const isArtisan = current.class === 'artisan'
  if (isArtisan) ap = Math.floor(ap / 2)
  const hpPerLevel =
    (current.race ? HP_BY_RACE[current.race] : 0) + (current.class ? HP_BY_CLASS[current.class] : 0)
  return {
    exp,
    level,
    levels,
    ap,
    maxHp: hpPerLevel * levels,
    maxEnergy: Math.round(levels * (isArtisan ? 0.5 : 0.4) * 100) / 100,
  }
}
