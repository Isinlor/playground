import type { PotionType, Stat } from '@orodlin/shared'
import type { NewPotion } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'

export interface Recipe {
  level: number
  /** Wzorcowa mikstura z katalogu apteki. */
  potion: NewPotion
}
export interface Alchemist {
  artisan: boolean
  level: number
  /** Umiejętność z premiami. */
  skill: number
  stats: Record<Stat, number>
}

/** Mikstury pierwszego poziomu kosztują 1 energii, pozostałe 1 + 0,2 × poziom. */
export const brewEnergy = (level: number): number => (level > 1 ? Math.round(10 + 2 * level) / 10 : 1)

/** Każdy rodzaj mikstury wymaga innych cech alchemika. */
function talent(type: PotionType, stats: Record<Stat, number>): number {
  const wits = Math.min(stats.willpower, stats.intelligence)
  const values: Record<PotionType, number> = {
    mana: stats.willpower,
    healing: stats.intelligence,
    poison: wits + stats.agility,
    antidote: wits + stats.speed,
  }
  return values[type] / 10
}

/** Szansa może przekroczyć 100: każde 50 ponad wynik rzutu to jeszcze jedna mikstura. */
export const brewChance = (recipe: Recipe, { level, skill, stats }: Alchemist): number =>
  Math.max(0, (level - recipe.level) * 5 + skill / 3 + talent(recipe.potion.type, stats))
const CHANCE_PER_EXTRA = 50

const STRONG_ROLL = 90
const strong = ({ level, potion }: Recipe, skill: number): number =>
  potion.type === 'poison'
    ? Math.min(Math.ceil(skill / 2), level * 4)
    : Math.min(Math.ceil(potion.power + skill), potion.power * 2)
const regular = ({ level, potion }: Recipe, skill: number): number =>
  potion.type === 'poison' ? Math.min(Math.ceil(skill / 2), level * 2) : potion.power
const weak = ({ level, potion }: Recipe, skill: number): number =>
  potion.type === 'poison' ? Math.min(Math.ceil(skill / 2), level) : Math.min(Math.ceil(skill), potion.power)

export interface Brew {
  potion: NewPotion
  amount: number
  exp: number
}
const brew = ({ potion }: Recipe, suffix: string, power: number, amount: number, exp: number): Brew => ({
  potion: { ...potion, name: potion.name + suffix, power },
  amount,
  exp,
})

/**
 * Jedna próba. Zawsze coś powstaje: przy niepowodzeniu jedna słabsza mikstura (K),
 * a rzemieślnikowi czasem udaje się mocniejsza (S).
 */
export function brewPotion(recipe: Recipe, alchemist: Alchemist): Brew {
  const roll = rng.int(1, 100)
  let amount = 0
  for (let chance = brewChance(recipe, alchemist); roll < chance; chance -= CHANCE_PER_EXTRA) amount++
  if (!amount) return brew(recipe, ' (K)', weak(recipe, alchemist.skill), 1, 1)

  // Każda kolejna mikstura z tej samej porcji ziół dodaje 10% doświadczenia.
  const exp = recipe.level * (1 + 0.1 * (amount - 1))
  const isStrong = alchemist.artisan && recipe.potion.type !== 'antidote' && rng.int(1, 100) >= STRONG_ROLL
  return isStrong
    ? brew(recipe, ' (S)', strong(recipe, alchemist.skill), amount, exp * 10)
    : brew(recipe, '', regular(recipe, alchemist.skill), amount, exp)
}
