export const OFFERS = ['gold', 'mithril', 'faith', 'buildPoints', 'reputation', 'energy'] as const
export type Offer = (typeof OFFERS)[number]

/** Co dostaje się za jeden Valar. Złoto, mithril i energia drożeją z poziomem gracza i dniem ery. */
export const exchangeRates = (level: number, day: number): Record<Offer, number> => ({
  gold: level * 77 + day * 15,
  mithril: Math.round(level / 4) + 1,
  faith: 1,
  buildPoints: 0.1,
  reputation: 0.01,
  // Co 11 dni ery Valar jest wart o 0,1 energii więcej.
  energy: Math.round(1 + Math.floor(day / 11)) / 10,
})

/** Usuwa błędy zmiennoprzecinkowe (0,29 × 100 = 28,999…); kursy mają najwyżej dwa miejsca po przecinku. */
const clean = (value: number): number => Math.round(value * 100) / 100

/** Wymiana daje tylko całe punkty, a Valary, które nic by nie dały, zostają u gracza. */
export function exchange(points: number, rate: number): { spent: number; gained: number } {
  const gained = Math.floor(clean(points * rate))
  return { gained, spent: Math.ceil(clean(gained / rate)) }
}
