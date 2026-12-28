import { phpRound } from './rounding.ts'

export interface ValarExchange {
  /** Dokładna cena; tyle Valarów trzeba mieć, zanim zostaną zaokrąglone. */
  price: number
  spent: number
  gained: number
}

/**
 * Wymiana Valarów na `amount` dobra, którego za jeden Valar dostaje się `rate`. Valary są niepodzielne:
 * cenę się zaokrągla, a dostaje się tyle, ile jest za nią warte (czasem mniej, czasem więcej niż `amount`).
 */
export function exchangeValars(amount: number, rate: number): ValarExchange {
  const price = amount / rate
  const spent = phpRound(price)
  return { price, spent, gained: Math.floor(spent * rate) }
}
