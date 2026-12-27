import type { CharacterClass, Race, Stat } from '@orodlin/shared'

/** Rozwój cech: ile daje godzina w szkole, a ile Astralny Punkt. */

type Gains = Record<Stat, number>
const FAST = 1.2
const MEDIUM = 0.86
const SLOW = 0.67

const TRAINING_BY_RACE: Record<Race, Pick<Gains, 'strength' | 'agility' | 'speed' | 'endurance'>> = {
  human: { strength: MEDIUM, agility: MEDIUM, speed: MEDIUM, endurance: MEDIUM },
  elf: { strength: SLOW, agility: FAST, speed: FAST, endurance: SLOW },
  dwarf: { strength: FAST, agility: SLOW, speed: SLOW, endurance: FAST },
  hobbit: { strength: SLOW, agility: FAST, speed: SLOW, endurance: FAST },
  lizardman: { strength: FAST, agility: SLOW, speed: FAST, endurance: SLOW },
  gnome: { strength: SLOW, agility: MEDIUM, speed: SLOW, endurance: MEDIUM },
}
/** Inteligencji i siły woli uczy się każda klasa po swojemu. */
const STUDY_BY_CLASS: Record<CharacterClass, number> = {
  warrior: SLOW,
  mage: FAST,
  barbarian: MEDIUM,
  rogue: MEDIUM,
  artisan: MEDIUM,
}
/** Przyrost cech za jeden trening. */
export function trainingGains(race: Race, characterClass: CharacterClass): Gains {
  const study = STUDY_BY_CLASS[characterClass]
  return { ...TRAINING_BY_RACE[race], intelligence: study, willpower: race === 'gnome' ? SLOW : study }
}

const AP_BY_RACE: Record<Race, Gains> = {
  human: { strength: 2.5, agility: 2.5, speed: 2.5, endurance: 2.5, intelligence: 2.5, willpower: 2.5 },
  elf: { strength: 2, agility: 2.8, speed: 2.9, endurance: 2, intelligence: 2.6, willpower: 2.7 },
  dwarf: { strength: 3, agility: 2.3, speed: 2.1, endurance: 2.8, intelligence: 2.3, willpower: 2.5 },
  hobbit: { strength: 2, agility: 2.8, speed: 2.3, endurance: 2.5, intelligence: 2.5, willpower: 3 },
  lizardman: { strength: 2.8, agility: 2.6, speed: 2.7, endurance: 2.3, intelligence: 2.3, willpower: 2.3 },
  gnome: { strength: 2.1, agility: 2.5, speed: 2.1, endurance: 2.5, intelligence: 2.9, willpower: 2.3 },
}
const AP_CLASS_BIAS: Record<CharacterClass, Partial<Gains>> = {
  warrior: { endurance: 0.15, willpower: -0.15 },
  barbarian: { strength: 0.15, intelligence: -0.15 },
  rogue: { agility: 0.15, endurance: -0.15 },
  mage: { strength: -0.15, intelligence: 0.15 },
  artisan: {},
}
/** Przyrost cech za jeden Astralny Punkt. */
export function apGains(race: Race, characterClass: CharacterClass): Gains {
  const gains = { ...AP_BY_RACE[race] }
  for (const [stat, bias] of Object.entries(AP_CLASS_BIAS[characterClass]) as [Stat, number][]) {
    gains[stat] = Math.round((gains[stat] + bias) * 100) / 100
  }
  return gains
}

/** Wszystkie Astralne Punkty, jakie postać dostała od narodzin do podanego poziomu. */
export function totalAp(level: number, characterClass: CharacterClass): number {
  let total = 0
  for (let i = 0; i < level; i++) total += 10 + Math.floor(0.35 * i)
  return characterClass === 'artisan' ? Math.floor(total / 2) + 5 : total
}
