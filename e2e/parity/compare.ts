import type { Flat } from './state.ts'

/** Porównanie dwóch prób: wartości stałe muszą być równe, losowe muszą pochodzić z tego samego rozkładu. */

export interface Difference {
  key: string
  legacy: string
  modern: string
  /** Prawdopodobieństwo, że taka różnica jest przypadkiem; 0 dla wartości stałych. */
  p: number
}
const EPSILON = 1e-6

/** Rozkład Kołmogorowa: szansa na tak duży odstęp dystrybuant przy tym samym źródle. */
function kolmogorov(lambda: number): number {
  if (lambda < 0.2) return 1
  let sum = 0
  for (let k = 1; k <= 100; k++) sum += 2 * (-1) ** (k - 1) * Math.exp(-2 * k * k * lambda * lambda)
  return Math.min(1, Math.max(0, sum))
}
export function sameDistribution(a: number[], b: number[]): number {
  const x = a.toSorted((m, n) => m - n)
  const y = b.toSorted((m, n) => m - n)
  let i = 0
  let j = 0
  let gap = 0
  while (i < x.length && j < y.length) {
    const at = Math.min(x[i]!, y[j]!)
    while (i < x.length && x[i]! <= at + EPSILON) i++
    while (j < y.length && y[j]! <= at + EPSILON) j++
    gap = Math.max(gap, Math.abs(i / x.length - j / y.length))
  }
  const n = Math.sqrt((x.length * y.length) / (x.length + y.length))
  return kolmogorov((n + 0.12 + 0.11 / n) * gap)
}
const mean = (list: number[]) => list.reduce((sum, value) => sum + value, 0) / list.length
const deviation = (list: number[]) => {
  const m = mean(list)
  return Math.sqrt(list.reduce((sum, value) => sum + (value - m) ** 2, 0) / Math.max(1, list.length - 1))
}
/** Dwustronny test średnich; dobrze wykrywa małe przesunięcia, których nie widać w dystrybuancie. */
function sameMean(a: number[], b: number[]): number {
  const error = Math.sqrt(deviation(a) ** 2 / a.length + deviation(b) ** 2 / b.length)
  if (!error) return Math.abs(mean(a) - mean(b)) < EPSILON ? 1 : 0
  const z = Math.abs(mean(a) - mean(b)) / error
  // Przybliżenie Abramowitza i Steguna dla ogona rozkładu normalnego.
  const t = 1 / (1 + 0.2316419 * z)
  const tail =
    (Math.exp((-z * z) / 2) / Math.sqrt(2 * Math.PI)) *
    (0.31938153 * t -
      0.356563782 * t ** 2 +
      1.781477937 * t ** 3 -
      1.821255978 * t ** 4 +
      1.330274429 * t ** 5)
  return Math.min(1, 2 * tail)
}
const round = (n: number) => Math.round(n * 1000) / 1000
const describe = (list: (number | string)[]): string => {
  const kinds = new Set(list)
  if (kinds.size === 1) return String(typeof list[0] === 'number' ? round(list[0]) : list[0])
  if (list.every((value) => typeof value === 'number')) {
    const numbers = list as number[]
    return `${round(mean(numbers))} ± ${round(deviation(numbers))} [${round(Math.min(...numbers))}…${round(Math.max(...numbers))}]`
  }
  const counts = new Map<number | string, number>()
  for (const value of list) counts.set(value, (counts.get(value) ?? 0) + 1)
  return [...counts]
    .sort((a, b) => b[1] - a[1])
    .slice(0, 4)
    .map(([value, count]) => `${value}: ${Math.round((100 * count) / list.length)}%`)
    .join(', ')
}

export function compare(legacy: Flat[], modern: Flat[], alpha = 1e-3): Difference[] {
  const keys = new Set([...legacy, ...modern].flatMap((flat) => [...flat.keys()]))
  const out: Difference[] = []
  for (const key of keys) {
    const text = [...legacy, ...modern].some((flat) => typeof flat.get(key) === 'string')
    const pick = (flats: Flat[]) => flats.map((flat) => flat.get(key) ?? (text ? '—' : 0))
    const a = pick(legacy)
    const b = pick(modern)
    let p: number
    if (text) {
      // Każda wartość z osobna, z poprawką na ich liczbę.
      const values = [...new Set([...a, ...b])]
      p = Math.min(
        1,
        values.length *
          Math.min(
            ...values.map((value) =>
              sameMean(
                a.map((v) => (v === value ? 1 : 0)),
                b.map((v) => (v === value ? 1 : 0)),
              ),
            ),
          ),
      )
    } else
      p = Math.min(sameDistribution(a as number[], b as number[]), sameMean(a as number[], b as number[]))
    if (p < alpha) out.push({ key, legacy: describe(a), modern: describe(b), p })
  }
  return out.sort((x, y) => x.p - y.p)
}
/** Opis tego, co akcja zmieniła, do przejrzenia przez człowieka. */
export function changes(before: Flat, after: Flat[]): string[] {
  const keys = new Set([before, ...after].flatMap((flat) => [...flat.keys()]))
  return [...keys]
    .filter((key) => after.some((flat) => flat.get(key) !== before.get(key)))
    .map((key) => `${key}: ${before.get(key) ?? 0} → ${describe(after.map((flat) => flat.get(key) ?? 0))}`)
}
