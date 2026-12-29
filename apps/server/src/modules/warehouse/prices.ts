import type { Resource } from '@orodlin/shared'
import { mysqlRound } from '@orodlin/shared'
import type { WarehouseDay } from './schema.ts'

/** Towary w kolejności z cennika, z ceną skupu i zapasem na pierwszy dzień ery. */
export const GOODS: readonly { resource: Resource; price: number; stock: number }[] = [
  { resource: 'copper_ore', price: 2, stock: 50_000 },
  { resource: 'zinc_ore', price: 4, stock: 0 },
  { resource: 'tin_ore', price: 6, stock: 0 },
  { resource: 'iron_ore', price: 9, stock: 0 },
  { resource: 'copper', price: 7, stock: 10_000 },
  { resource: 'bronze', price: 18, stock: 0 },
  { resource: 'brass', price: 22, stock: 0 },
  { resource: 'iron', price: 35, stock: 0 },
  { resource: 'steel', price: 50, stock: 0 },
  { resource: 'coal', price: 1, stock: 100_000 },
  { resource: 'adamantium', price: 15, stock: 2_000 },
  { resource: 'meteor', price: 150, stock: 500 },
  { resource: 'crystal', price: 20, stock: 2_000 },
  { resource: 'pine', price: 7, stock: 20_000 },
  { resource: 'hazel', price: 12, stock: 0 },
  { resource: 'yew', price: 20, stock: 0 },
  { resource: 'elm', price: 40, stock: 0 },
  { resource: 'mithril', price: 20, stock: 10_000 },
  { resource: 'illani', price: 15, stock: 2_000 },
  { resource: 'illanias', price: 25, stock: 2_000 },
  { resource: 'nutari', price: 40, stock: 2_000 },
  { resource: 'dynallca', price: 50, stock: 2_000 },
  { resource: 'illani_seeds', price: 50, stock: 0 },
  { resource: 'illanias_seeds', price: 100, stock: 0 },
  { resource: 'nutari_seeds', price: 140, stock: 0 },
  { resource: 'dynallca_seeds', price: 180, stock: 0 },
]

/** Magazyn sprzedaje dwa razy drożej, niż skupuje. */
const MARKUP = 2
/** Cena w sztukach złota: `sell` dostaje gracz za sprzedaną sztukę, `buy` płaci za kupowaną. */
export const goldPrices = (price: number) => ({ sell: Math.round(price), buy: Math.round(price * MARKUP) })

/** Wpływ kolejnych dni na nową cenę, od dzisiejszego wstecz. */
const DAY_WEIGHTS = [0.14, 0.13, 0.12, 0.11, 0.1, 0.1, 0.09, 0.08, 0.07, 0.06]
/** Tyle dni historii pamięta magazyn. */
export const HISTORY_DAYS = DAY_WEIGHTS.length

const MIN_PRICE = 0.5
/** Towar, którego brakuje, drożeje; towar, którego nikt nie chce, tanieje w tym samym stosunku. */
const SCARCITY = 1.1

type Trade = Pick<WarehouseDay, 'price' | 'sold' | 'bought' | 'stock'>

/**
 * Cena skupu na następny dzień: średnia ważona cen z całej historii (od najnowszej), poprawionych
 * o przewagę kupujących lub sprzedających.
 */
export function nextPrice(history: readonly Trade[]): number {
  const turnover = history.reduce((sum, day) => sum + day.sold + day.bought, 0) || 1
  const trend = ({ sold, bought, stock }: Trade) => {
    if (sold === bought && stock === 0) return SCARCITY
    if (sold + bought === 0) return 1 / SCARCITY
    return 1 + (bought - sold) / turnover
  }
  // Krótsza historia nie zmienia wag pozostałych dni, więc brakujący dzień obniża cenę.
  const price = history.reduce((sum, day, index) => sum + DAY_WEIGHTS[index]! * day.price * trend(day), 0)
  return Math.max(MIN_PRICE, mysqlRound(price, 3))
}
