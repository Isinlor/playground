import { BASE_URL } from './env.ts'

/**
 * Pokrycie akcji: każda mutacja i każde zapytanie API musi zostać wykonane przez
 * przeglądarkę. `COVERAGE=all` sprawdza całość, `COVERAGE=bank,auth` wybrane moduły.
 */
export default async function checkCoverage() {
  const scope = process.env.COVERAGE
  if (!scope) return
  const response = await fetch(`${BASE_URL}/__test/coverage`)
  const { procedures, calls } = (await response.json()) as {
    procedures: string[]
    calls: Record<string, number>
  }
  const modules = scope === 'all' ? null : scope.split(',')
  const wanted = procedures.filter((name) => !modules || modules.includes(name.split(/[:.]/)[1]!))
  const missing = wanted.filter((name) => !calls[name])
  console.log(`\nPokrycie akcji: ${wanted.length - missing.length} z ${wanted.length}`)
  if (missing.length) throw new Error(`Akcje bez testu w przeglądarce:\n  ${missing.join('\n  ')}`)
}
