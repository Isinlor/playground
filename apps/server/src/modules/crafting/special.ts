import type { Stat } from '@orodlin/shared'
import type { NewItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'

/** Rzemieślnik w chwili pracy: umiejętność z premiami i cechy z premiami pierścieni. */
export interface Maker {
  artisan: boolean
  skill: number
  stats: Record<Stat, number>
}

/** Zmiana cechy przedmiotu: smocze wzmacniają siłę, krasnoludzkie wytrzymałość, elfie lekkość. */
export type Trait = 'power' | 'durability' | 'agility' | 'speed'
export const TRAIT_STAT: Record<Trait, Stat> = {
  power: 'strength',
  durability: 'intelligence',
  agility: 'agility',
  speed: 'agility',
}

/** Rzut na przedmiot wyjątkowy: 20% szans i dodatkowo punkt za każde 100 umiejętności. */
const SPECIAL_THRESHOLD = 21
export const isSpecial = (skill: number): boolean =>
  Math.floor(rng.int(1, 100) - skill / 100) < SPECIAL_THRESHOLD

export const rollBonus = (skill: number): number => rng.int(Math.ceil(skill / 2), Math.ceil(skill))

/** Premia do wytrzymałości, siły strzał i szybkości łuku to najwyżej dziesięciokrotność tej cechy. */
export const BONUS_LIMIT = 10
/** Premia do cechy: rzut + 1/50 cechy gracza (z górną granicą); rzemieślnik dodaje 1/20 cechy ponad nią. */
export function traitBonus(maker: Maker, trait: Trait, bonus: number, max: number): number {
  const stat = maker.stats[TRAIT_STAT[trait]]
  return Math.min(bonus + stat / 50, max) + (maker.artisan ? stat / 20 : 0)
}

/** Naprawa każdego własnoręcznie zrobionego przedmiotu kosztuje tyle samo. */
export const CRAFTED_REPAIR_COST = 10

/** Doświadczenie za przedmiot wyjątkowy jest ponad stukrotne i rośnie z umiejętnością. */
export const expMultiplier = (special: boolean, skill: number): number => (special ? 100 + skill / 10 : 1)

/** Wynik jednej udanej próby. */
export interface Product {
  item: NewItem
  /** Czy liczy się jak przedmiot wyjątkowy, za który jest dużo więcej doświadczenia. */
  special: boolean
  /** Liczba strzał; tylko dla kołczanów. */
  arrows?: number
}
