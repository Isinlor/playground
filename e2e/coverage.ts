import { mkdirSync, writeFileSync } from 'node:fs'
import { BASE_URL, PORT } from './env.ts'

/** Co ma API i co z tego wykonała przeglądarka w jednej części testów. */
export interface Recorded {
  procedures: string[]
  calls: string[]
}
export const coverageFile = (port: number) => new URL(`./.coverage/${port}.json`, import.meta.url)

/** Wypisuje pokrycie; zwraca, czy każda z oczekiwanych akcji została wykonana. */
export function reportCoverage(wanted: string[], calls: ReadonlySet<string>): boolean {
  const missing = wanted.filter((name) => !calls.has(name))
  console.log(`\nPokrycie akcji: ${wanted.length - missing.length} z ${wanted.length}`)
  if (missing.length) console.error(`Akcje bez testu w przeglądarce:\n  ${missing.join('\n  ')}`)
  return missing.length === 0
}

/**
 * Pokrycie akcji: każda mutacja i każde zapytanie API musi zostać wykonane przez
 * przeglądarkę. `COVERAGE=bank,auth` sprawdza wybrane moduły, a `COVERAGE=save` zapisuje
 * wynik części, żeby `all.ts` sprawdziło całość.
 */
export default async function checkCoverage() {
  const scope = process.env.COVERAGE
  if (!scope) return
  const response = await fetch(`${BASE_URL}/__test/coverage`)
  const recorded = (await response.json()) as { procedures: string[]; calls: Record<string, number> }
  const calls = Object.keys(recorded.calls)
  if (scope === 'save') {
    mkdirSync(new URL('./.coverage/', import.meta.url), { recursive: true })
    writeFileSync(coverageFile(PORT), JSON.stringify({ procedures: recorded.procedures, calls }))
    return
  }
  const modules = scope.split(',')
  const wanted = recorded.procedures.filter((name) => modules.includes(name.split(/[:.]/)[1]!))
  if (!reportCoverage(wanted, new Set(calls))) throw new Error('Nie każda akcja ma test w przeglądarce.')
}
