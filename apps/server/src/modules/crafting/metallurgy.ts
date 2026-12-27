import type { ItemType, Resource } from '@orodlin/shared'
import { rng } from '../../core/rng.ts'
import { METAL_TRAITS, METALS, type Metal } from './smithing.ts'

export const MAX_SMELTER_LEVEL = METALS.length
/** Koszt kolejnych poziomów huty. Każdy pozwala wytapiać następny metal. */
export const SMELTER_COSTS = [1000, 5000, 20_000, 60_000, 120_000]
const MAX_CHANCE = 95

/** Rudy i węgiel na jedną sztabkę oraz trudność wytopu. */
export const SMELTING: Record<Metal, { ores: Partial<Record<Resource, number>>; difficulty: number }> = {
  copper: { ores: { copper_ore: 2, coal: 1 }, difficulty: 48 },
  bronze: { ores: { copper_ore: 1, tin_ore: 1, coal: 2 }, difficulty: 80 },
  brass: { ores: { copper_ore: 2, zinc_ore: 1, coal: 2 }, difficulty: 112 },
  iron: { ores: { iron_ore: 2, coal: 3 }, difficulty: 136 },
  steel: { ores: { iron_ore: 3, coal: 7 }, difficulty: 160 },
}
/** Numer metalu od 1 (miedź) do 5 (stal): taki poziom huty jest potrzebny do pracy z nim. */
export const metalRank = (metal: Metal): number => METALS.indexOf(metal) + 1

/** Metal wynika z końcówki nazwy; przedmioty bez niej (np. łupy) traktuje się jak miedziane. */
export const metalInName = (name: string): Metal | null =>
  METALS.find((metal) => name.endsWith(` ${METAL_TRAITS[metal].suffix}`)) ?? null
export const metalOf = (name: string): Metal => metalInName(name) ?? 'copper'

export const SMITH_ITEMS = [
  'weapon',
  'helmet',
  'armor',
  'shield',
  'legs',
] as const satisfies readonly ItemType[]
export type SmithItem = (typeof SMITH_ITEMS)[number]

// --- wytapianie sztabek ------------------------------------------------------------
const MIN_ENERGY_PER_BAR = 0.05
const round2 = (value: number): number => Math.round(value * 100) / 100

/** Im wprawniejszy hutnik i pospolitszy metal, tym mniej energii idzie na sztabkę. */
export function energyPerBar(metal: Metal, skill: number): number {
  const index = METALS.indexOf(metal)
  const speed = 0.25 / (2 * index + 1) + skill / (80 + 60 * index)
  return Math.max(MIN_ENERGY_PER_BAR, round2(0.01 / speed))
}

export const affordableBars = (metal: Metal, stock: Record<Resource, number>): number =>
  Math.min(
    ...Object.entries(SMELTING[metal].ores).map(([ore, needed]) =>
      Math.floor(stock[ore as Resource] / needed),
    ),
  )

export interface Melt {
  attempts: number
  bars: number
  energy: number
  skill: number
  exp: number
}
/** Wytapia sztabki po kolei, aż skończy się zamówienie albo energia. Wprawa rośnie w trakcie. */
export function meltOre(metal: Metal, bars: number, skill: number, energy: number): Melt {
  const melt: Melt = { attempts: 0, bars: 0, energy: 0, skill: 0, exp: 0 }
  const chance = 100 + skill - SMELTING[metal].difficulty
  while (melt.attempts < bars) {
    const cost = energyPerBar(metal, skill + melt.skill)
    if (round2(melt.energy + cost) > energy) break
    melt.attempts++
    melt.energy = round2(melt.energy + cost)
    if (Math.min(chance + melt.skill, MAX_CHANCE) > rng.int(1, 100)) {
      melt.bars++
      melt.skill = melt.energy / 100
    }
  }
  melt.exp = melt.bars * (2 * metalRank(metal) - 1)
  return melt
}

// --- przetapianie ekwipunku --------------------------------------------------------
/** Z udanych przetopień odzyskuje się najwyżej 80% sztabek zużytych na przedmiot. */
const MAX_RECOVERY = 0.8

export const scrapCosts = (metal: Metal, type: ItemType, level: number) => ({
  coal: metalRank(metal),
  energy: round2(0.2 * metalRank(metal) * level * (type === 'armor' ? 2 : 1)),
})
const scrapChance = (metal: Metal, level: number, skill: number): number =>
  Math.min(MAX_CHANCE, 30 - 0.5 * level + (70 * skill) / (level * (metalRank(metal) + 10)))

/** Ile sztabek odzyska hutnik z `count` przedmiotów, z których każdy kosztował `barsEach`. */
export function scrapItems(
  metal: Metal,
  level: number,
  count: number,
  barsEach: number,
  skill: number,
): number {
  const chance = scrapChance(metal, level, skill)
  let melted = 0
  for (let i = 0; i < count; i++) if (chance > rng.int(1, 100)) melted++
  const bars = melted * barsEach
  const recovered = Math.ceil(((skill / metalRank(metal)) * bars) / 10)
  if (recovered <= bars * MAX_RECOVERY) return recovered
  const limit = Math.ceil(bars * MAX_RECOVERY)
  // Jedyna sztabka wraca tylko w połowie przypadków.
  return limit === 1 ? rng.int(0, 1) : limit
}
export const scrapExp = (metal: Metal, energy: number, recovered: number, maxBars: number): number =>
  Math.max(Math.floor(energy * 2), Math.ceil((energy * 10 * metalRank(metal) * recovered) / maxBars))

// --- wzmacnianie ekwipunku ---------------------------------------------------------
export const REINFORCERS = ['adamantium', 'crystal', 'meteor'] as const satisfies readonly Resource[]
export type Reinforcer = (typeof REINFORCERS)[number]
interface ReinforcerTraits {
  /** Bryły na poziom przedmiotu. */
  perLevel: number
  /** Dzielnik szansy i siły wzmocnienia. */
  divisor: number
  power: boolean
  agility: boolean
  /** O co zostaje wzmocniony przedmiot (dopełniacz). */
  effect: string
}
export const REINFORCER_TRAITS: Record<Reinforcer, ReinforcerTraits> = {
  adamantium: { perLevel: 3, divisor: 1, power: true, agility: false, effect: 'siły' },
  crystal: { perLevel: 3, divisor: 1, power: false, agility: true, effect: 'zręczności' },
  meteor: { perLevel: 2, divisor: 2, power: true, agility: true, effect: 'siły i zręczności' },
}
/** Im szlachetniejszy metal, tym trudniej go wzmocnić, ale i więcej można się nauczyć. */
const RESISTANCE: Record<Metal, number> = { copper: 2, bronze: 5, brass: 8, iron: 10, steel: 15 }
const MAX_REINFORCE_CHANCE = 80

export const reinforceCost = (mineral: Reinforcer, type: ItemType, level: number): number =>
  level * REINFORCER_TRAITS[mineral].perLevel * (type === 'armor' ? 2 : 1)

/** Siła wzmocnienia, najwyżej 10 × poziom przedmiotu. */
export const reinforceStrength = (mineral: Reinforcer, level: number, skill: number): number =>
  Math.min(Math.ceil(skill / (20 * REINFORCER_TRAITS[mineral].divisor)), level * 10)

/** Skrajne wartości szansy; właściwa jest losowana spomiędzy nich. */
export function reinforceChances(metal: Metal, mineral: Reinforcer, skill: number): [number, number] {
  const { divisor } = REINFORCER_TRAITS[mineral]
  const ends = [skill / (50 * divisor), skill / (5 * RESISTANCE[metal] * divisor)]
  const [low, high] = ends.map(Math.floor).sort((a, b) => a - b)
  return [Math.min(low!, MAX_REINFORCE_CHANCE), Math.min(high!, MAX_REINFORCE_CHANCE)]
}
export const reinforceSucceeds = (metal: Metal, mineral: Reinforcer, skill: number): boolean =>
  rng.int(...reinforceChances(metal, mineral, skill)) > rng.int(0, 100)
export const reinforceExp = (metal: Metal, level: number): number =>
  Math.ceil((RESISTANCE[metal] * level) / 2)
