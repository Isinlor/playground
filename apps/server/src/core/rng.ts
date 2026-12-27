import { AsyncLocalStorage } from 'node:async_hooks'
import { randomInt } from 'node:crypto'

/**
 * Jedyne źródło losowości w grze. Testy mogą z góry ustawić kolejne wyniki dla
 * konkretnego gracza (`forceRolls`), dzięki czemu scenariusze są powtarzalne.
 */
const forced = new Map<string, number[]>()
const scope = new AsyncLocalStorage<string>()

export const withRngScope = <T>(key: string, fn: () => T): T => scope.run(key, fn)
export function forceRolls(key: string, values: number[]): void {
  if (values.length) forced.set(key, [...values])
  else forced.delete(key)
}
export const pendingRolls = (key: string): number[] => forced.get(key) ?? []

function takeForced(): number | undefined {
  const key = scope.getStore()
  return key === undefined ? undefined : forced.get(key)?.shift()
}

export const rng = {
  /** Liczba całkowita z przedziału [min, max], jak `rand()` w PHP. */
  int(min: number, max: number): number {
    const lo = Math.ceil(Math.min(min, max))
    const hi = Math.floor(Math.max(min, max))
    const preset = takeForced()
    if (preset !== undefined) {
      if (!Number.isInteger(preset) || preset < lo || preset > hi) {
        throw new Error(`Wymuszony rzut ${preset} poza zakresem [${lo}, ${hi}]`)
      }
      return preset
    }
    return hi <= lo ? lo : randomInt(lo, hi + 1)
  },
  /** Liczba rzeczywista z [0, 1). */
  float(): number {
    return takeForced() ?? randomInt(0, 2 ** 47) / 2 ** 47
  },
  pick<T>(list: readonly T[]): T {
    if (list.length === 0) throw new Error('rng.pick: pusta lista')
    return list[rng.int(0, list.length - 1)]!
  },
}
