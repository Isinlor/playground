import type { ItemType } from './enums.ts'
import type { Resource } from './resources.ts'
import { phpRound } from './rounding.ts'

/** Zasady strażnic potrzebne i serwerowi, i podglądowi kosztów w interfejsie. */
export const OUTPOST_PRICE = 500
export const OUTPOST_FATIGUE_LIMIT = 100
export const OUTPOST_ATTACKS_PER_RESET = 3
export const VETERAN_PRICE = 1000
export const VETERAN_MORALE = 25

export const OUTPOST_BONUSES = {
  attack: 'Siła ataku',
  defence: 'Obrona',
  tax: 'Wpływy z danin',
  losses: 'Straty w bitwie',
  upkeep: 'Koszt utrzymania',
} as const
export type OutpostBonus = keyof typeof OUTPOST_BONUSES
/** Premie procentowe, których nie da się podnieść powyżej tej wartości. */
export const OUTPOST_BONUS_LIMITS: Partial<Record<OutpostBonus, number>> = { tax: 50, losses: 50, upkeep: 50 }
/** Tyle punktów premii daje na start sama klasa postaci. */
export const OUTPOST_FREE_BONUS = 5

export const OUTPOST_UNITS = {
  warriors: { label: 'piechurów', effect: '+3 atak, +1 obrona', price: 25, attack: 3, defence: 1, wage: 9 },
  archers: { label: 'łuczników', effect: '+1 atak, +3 obrona', price: 25, attack: 1, defence: 3, wage: 9 },
  barricades: { label: 'barykad', effect: '+3 obrona', price: 35, attack: 0, defence: 3, wage: 1 },
  catapults: { label: 'katapult', effect: '+3 atak', price: 35, attack: 3, defence: 0, wage: 3 },
} as const
export type OutpostUnit = keyof typeof OUTPOST_UNITS
export type OutpostArmy = Record<OutpostUnit, number>

/** Żołnierze i machiny zajmują osobne miejsca. */
export const OUTPOST_TROOPS: readonly OutpostUnit[] = ['warriors', 'archers']
export const OUTPOST_MACHINES: readonly OutpostUnit[] = ['barricades', 'catapults']
export const troopPlaces = (size: number): number => size * 20
export const machinePlaces = (size: number): number => size * 10
/** Legowiska bestii i kwatery weteranów dzielą wspólny limit. */
export const specialPlaces = (size: number): number => Math.floor(size / 10)

const SPECIAL_WAGE = 50
/** Żołd wypłacany raz dziennie. */
export function outpostUpkeep(army: OutpostArmy, specials: number, upkeepBonus: number): number {
  const wages = (Object.keys(OUTPOST_UNITS) as OutpostUnit[]).reduce(
    (sum, unit) => sum + army[unit] * OUTPOST_UNITS[unit].wage,
    specials * SPECIAL_WAGE,
  )
  return phpRound(wages * (1 - upkeepBonus / 100))
}

export type OutpostImprovement = 'size' | 'lairs' | 'barracks'
export interface ImprovementCost {
  /** Ze skarbca strażnicy. */
  gold: number
  /** Z plecaka gracza. */
  resources: Partial<Record<Resource, number>>
}
/** Koszt powiększenia o `by`, gdy obecnie jest `current`; każdy kolejny poziom jest droższy. */
export function improvementCost(kind: OutpostImprovement, current: number, by: number): ImprovementCost {
  if (kind === 'size') {
    return {
      gold: 125 * by * (2 * current + by + 3),
      resources: { mithril: 10 * by, pine: by * current + (by * (by - 1)) / 2 },
    }
  }
  const meteor = (by * (2 * current + by + 1)) / 2
  return {
    gold: 25 * by * (2 * current + by + 3),
    resources: { meteor, [kind === 'lairs' ? 'crystal' : 'adamantium']: 5 * meteor },
  }
}

/** O ile najwyżej można się teraz rozbudować. */
export function affordableImprovement(
  kind: OutpostImprovement,
  current: number,
  gold: number,
  resources: Partial<Record<Resource, number>>,
  limit = Number.POSITIVE_INFINITY,
): number {
  let by = 0
  while (by < limit) {
    const cost = improvementCost(kind, current, by + 1)
    const short =
      cost.gold > gold ||
      Object.entries(cost.resources).some(([name, amount]) => amount > (resources[name as Resource] ?? 0))
    if (short) break
    by++
  }
  return by
}

export const outpostMorale = (morale: number): 'Bojowe' | 'Neutralne' | 'Bunt' =>
  morale > 49 ? 'Bojowe' : morale > -49 ? 'Neutralne' : 'Bunt'

/** Czy strażnica nie jest zdecydowanie mniejsza od atakującej. */
export const isWorthyTarget = (mySize: number, targetSize: number): boolean => mySize <= 2 * targetSize

export const VETERAN_SLOTS = {
  weapon: { label: 'Broń', item: 'weapon' },
  bow: { label: 'Łuk', item: 'bow' },
  armor: { label: 'Zbroja', item: 'armor' },
  shield: { label: 'Tarcza', item: 'shield' },
  helmet: { label: 'Hełm', item: 'helmet' },
  legs: { label: 'Nagolenniki', item: 'legs' },
  ring1: { label: 'Pierwszy pierścień', item: 'ring' },
  ring2: { label: 'Drugi pierścień', item: 'ring' },
} as const satisfies Record<string, { label: string; item: ItemType }>
export type VeteranSlot = keyof typeof VETERAN_SLOTS
export const VETERAN_SLOT_KEYS = Object.keys(VETERAN_SLOTS) as VeteranSlot[]
const ATTACK_SLOTS: readonly VeteranSlot[] = ['weapon', 'bow', 'ring1', 'ring2']
const DEFENCE_SLOTS: readonly VeteranSlot[] = ['armor', 'shield', 'helmet', 'legs', 'ring1', 'ring2']

/** Atak i obrona weterana wynikające z ekwipunku. */
export function veteranPower(gear: Partial<Record<VeteranSlot, number>>): {
  attack: number
  defence: number
} {
  const sum = (slots: readonly VeteranSlot[]) => slots.reduce((total, slot) => total + (gear[slot] ?? 0), 0)
  return { attack: sum(ATTACK_SLOTS), defence: sum(DEFENCE_SLOTS) }
}
/** Ekwipunek oddany do strażnicy jest dwa razy słabszy. Z łuku liczy się szybkość. */
export const veteranItemPower = (item: { type: ItemType; power: number; speedBonus: number }): number =>
  Math.round((item.type === 'bow' ? item.speedBonus : item.power) / 2)

export const beastPrice = (speciesId: number): number => 100 * speciesId
/** Chowaniec oddany do strażnicy: ćwiartka ataku i obrony oraz dziesiąta część szybkości. */
export const beastStats = (core: { speciesId: number; attack: number; defence: number; speed: number }) => ({
  attack: Math.floor(core.attack / 4 + core.speed / 10),
  defence: Math.floor(core.defence / 4 + core.speed / 10),
  morale: 3 * core.speciesId,
})
