const integer = new Intl.NumberFormat('pl-PL', { maximumFractionDigits: 0, useGrouping: 'always' })
const decimal = new Intl.NumberFormat('pl-PL', { maximumFractionDigits: 3, useGrouping: 'always' })

/** 1234567 → „1 234 567” (zwykłe spacje, żeby tekst dało się wyszukać i skopiować). */
export const formatNumber = (value: number): string => integer.format(value).replace(/\s/g, ' ')
export const formatDecimal = (value: number): string => decimal.format(value).replace(/\s/g, ' ')

/** Polska odmiana przez liczby: plural(5, 'dzień', 'dni', 'dni'). */
export function plural(n: number, one: string, few: string, many: string): string {
  const abs = Math.abs(n)
  if (abs === 1) return one
  const d = abs % 10
  const h = abs % 100
  return d >= 2 && d <= 4 && (h < 12 || h > 14) ? few : many
}

const ROMAN: [number, string][] = [
  [1000, 'M'],
  [900, 'CM'],
  [500, 'D'],
  [400, 'CD'],
  [100, 'C'],
  [90, 'XC'],
  [50, 'L'],
  [40, 'XL'],
  [10, 'X'],
  [9, 'IX'],
  [5, 'V'],
  [4, 'IV'],
  [1, 'I'],
]
export function toRoman(n: number): string {
  let rest = n
  let out = ''
  for (const [value, sign] of ROMAN) {
    while (rest >= value) {
      out += sign
      rest -= value
    }
  }
  return out || '0'
}

/** Niedokładność dzielenia ułamków, którą wybaczamy przy zaokrąglaniu w dół. */
const ROUNDING = 1e-9

/**
 * Odczytuje kwotę wpisaną przez gracza. Rozumie spacje („10 000”) oraz skróty:
 * „10k” = 10 000, „2kk” i „2m” = 2 000 000, „1,5k” = 1500. Zwraca null, gdy to nie liczba.
 * Nadmiar ponad wielokrotność `step` przepada (domyślnie zostają liczby całkowite).
 */
export function parseAmount(text: string, step = 1): number | null {
  const match = /^(\d+(?:[.,]\d+)?)(k{0,3}|m)$/i.exec(text.replace(/\s/g, ''))
  if (!match) return null
  const suffix = match[2]!.toLowerCase()
  const thousands = suffix === 'm' ? 2 : suffix.length
  const value = Number(match[1]!.replace(',', '.')) * 1000 ** thousands
  // Ułamki dziesiętne nie mają dokładnego zapisu: bez poprawki 1,15 co 0,05 dałoby 1,1.
  const steps = Math.floor(value / step + ROUNDING)
  return Number((steps * step).toFixed(6))
}
