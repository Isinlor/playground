import { describe, expect, it } from 'vitest'
import { goldPrices, HISTORY_DAYS, nextPrice } from './prices.ts'

const day = { price: 100, sold: 0, bought: 0, stock: 0 }
const history = (...latest: Partial<typeof day>[]) =>
  Array.from({ length: HISTORY_DAYS }, (_, index) => ({ ...day, stock: 10, ...latest[index] }))

describe('nextPrice', () => {
  it('podnosi cenę towaru, którego nie ma', () => {
    expect(nextPrice(history().map((entry) => ({ ...entry, stock: 0 })))).toBe(110)
  })
  it('obniża cenę towaru, którego nikt nie rusza', () => {
    expect(nextPrice(history())).toBe(90.909)
  })
  it('traktuje wyprzedaną dostawę jak brak towaru', () => {
    // Dzisiaj 0,14 × 110, pozostałe dni 0,86 × 90,909.
    expect(nextPrice(history({ sold: 5, bought: 5, stock: 0 }))).toBe(93.582)
  })
  it('reaguje na przewagę kupujących i sprzedających, licząc obrót z całej historii', () => {
    // Obrót 100: dzisiaj cena rośnie o 60%, wczoraj spada o 20%.
    const trades = history({ bought: 60 }, { sold: 30, bought: 10 })
    expect(nextPrice(trades)).toBe(Math.round((0.14 * 160 + 0.13 * 80 + (0.73 * 100) / 1.1) * 1000) / 1000)
  })
  it('liczy brakujący dzień historii jak darmowy towar', () => {
    expect(nextPrice(history().slice(0, -1))).toBe(85.455)
  })
  it('nie schodzi poniżej pół sztuki złota', () => {
    expect(nextPrice(history().map((entry) => ({ ...entry, price: 0.5 })))).toBe(0.5)
  })
})

it('zaokrągla ceny do całych sztuk złota', () => {
  expect(goldPrices(0.5)).toEqual({ sell: 1, buy: 1 })
  expect(goldPrices(2.6)).toEqual({ sell: 3, buy: 5 })
})
