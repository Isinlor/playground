/**
 * Porównuje nową grę z oryginałem w PHP, akcja po akcji:
 *
 *   LEGACY_HOST=$(e2e/parity/original/up.sh <katalog gry PHP>)   # stara gra w kontenerze
 *   pnpm parity:serve --fresh                                    # nowa gra, w osobnym terminalu
 *   LEGACY_HOST=… pnpm parity [fragment nazwy scenariusza…]
 *
 * Scenariusze z resetami potrzebują też nazwy kontenera starej gry w LEGACY_CONTAINER.
 *
 * `--areas combat,tribes` bierze tylko scenariusze z tych plików, więc kilka obszarów można porównywać naraz,
 * każdy z własną starą grą. `--trials` zmienia liczbę prób, `--first` numer pierwszej postaci w starej grze, a `--verbose` wypisuje,
 * co akcja zmieniła.
 */
process.env.E2E_PORT ??= '4395'

import { parseArgs } from 'node:util'
import { changes, compare } from './compare.ts'
import type { Outcome } from './modern.ts'
import type { Pair, Scenario } from './scenario.ts'
import { BASE_PLAYER, EMPTY, type Flat, flatten, type State } from './state.ts'

// Dopiero po ustawieniu portu, bo od niego zależy baza nowej gry.
const { LegacyPlayer, legacyDb, plainText } = await import('./legacy.ts')
const { ModernPlayer, sqlClient } = await import('./modern.ts')
const { setEvents } = await import('./events.ts')
const { scenarios } = await import('./scenario.ts')

const { values: options, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    trials: { type: 'string' },
    workers: { type: 'string', default: '4' },
    first: { type: 'string', default: '1001' },
    areas: { type: 'string', default: 'index' },
    verbose: { type: 'boolean', default: false },
  },
})
for (const area of options.areas.split(',')) await import(`./scenarios/${area}.ts`)

const NAMES = ['Aldona', 'Bertram', 'Celina', 'Dobromir', 'Eustachy', 'Felicja', 'Gertruda', 'Hipolit']
const first = Number(options.first)
const pairs: Pair[] = []
for (let i = 0; i < Number(options.workers); i++) {
  const name = `Parytet ${NAMES[i % NAMES.length]}${first === 1001 ? '' : ` ${String.fromCharCode(65 + (first % 26))}`}`
  const pair = { legacy: new LegacyPlayer(first + i, name), modern: new ModernPlayer(name) }
  await pair.legacy.create()
  await pair.modern.create()
  pairs.push(pair)
}

await setEvents()

const failures: string[] = []
const isOutcome = (value: unknown): value is Outcome => typeof value === 'object' && !!value && 'ok' in value
/** Stan gracza w obu grach razem z dodatkowymi cechami świata, o które prosi scenariusz. */
async function look(scenario: Scenario, pair: Pair): Promise<{ legacy: Flat; modern: Flat }> {
  const sides = {
    legacy: flatten(await pair.legacy.take()),
    modern: flatten(await pair.modern.take()),
  }
  const extra = await scenario.extra?.(pair)
  for (const side of ['legacy', 'modern'] as const) {
    for (const [key, value] of Object.entries(extra?.[side] ?? {})) if (value) sides[side].set(key, value)
  }
  return sides
}
async function run(scenario: Scenario): Promise<void> {
  const state: State = { ...EMPTY, ...scenario.state, player: { ...BASE_PLAYER, ...scenario.state.player } }
  const trials = scenario.trials ? Number(options.trials ?? scenario.trials) : 1
  const crew = scenario.serial ? pairs.slice(0, 1) : pairs
  const legacy: Flat[] = []
  const modern: Flat[] = []
  let start: { legacy: Flat; modern: Flat } | undefined
  let said = ''
  let answer = ''
  let left = trials
  let crashed = 0
  if (scenario.events) await setEvents(scenario.events)
  const work = await Promise.allSettled(
    crew.map(async (pair) => {
      while (left-- > 0) {
        await Promise.all([pair.legacy.put(state), pair.modern.put(state)])
        await scenario.before?.(pair)
        start ??= await look(scenario, pair)
        const [page, outcome] = await Promise.all([
          // Strona, która się przewróciła, też jest odmową; zdradza to dopiero nietknięty stan.
          scenario.refused || scenario.crashes
            ? scenario
                .legacy(pair.legacy, pair)
                .catch((error: Error) => (scenario.refused ? String(error) : error))
            : scenario.legacy(pair.legacy, pair),
          scenario.modern(pair.modern, pair),
        ])
        if (page instanceof Error) {
          if (++crashed > trials) throw page
          left++
          continue
        }
        said ||= typeof page === 'string' ? page : ''
        if (isOutcome(outcome)) answer ||= `${outcome.ok ? 'zgoda' : 'odmowa'}: ${outcome.message}`
        const after = await look(scenario, pair)
        await scenario.after?.(pair)
        legacy.push(after.legacy)
        modern.push(after.modern)
      }
    }),
  )
  if (scenario.events) await setEvents()
  // Dopiero gdy skończą wszyscy, bo ich postaci czekają na następny scenariusz.
  for (const result of work) if (result.status === 'rejected') throw result.reason
  const initial = compare([start!.legacy], [start!.modern])
  const all = compare(legacy, modern)
  const differences = all.filter(({ key }) => !(key in (scenario.accepted ?? {})))
  const moved = changes(start!.legacy, legacy)
  const idle = !moved.length !== !!scenario.refused
  const ok = !differences.length && !idle && !initial.length
  if (!ok) failures.push(scenario.name)
  console.log(
    `${ok ? '✓' : '✗'} ${scenario.name}${trials > 1 ? ` (${trials} prób${crashed ? `, bez ${crashed} przerwanych błędem PHP` : ''})` : ''}`,
  )
  if (initial.length) console.log('    stan początkowy się różni:', initial)
  if (idle) {
    console.log(`    PHP ${moved.length ? 'coś zmieniło, choć miało odmówić' : 'nic nie zmieniło'}`)
    console.log(`    PHP: ${plainText(said).slice(-600)}`)
    console.log(`    nowa: ${answer}`)
  }
  for (const { key, legacy: a, modern: b, p } of differences) {
    console.log(
      `    ${key}\n        PHP:  ${a}\n        nowa: ${b}${p ? `   (p=${p.toExponential(1)})` : ''}`,
    )
  }
  if (differences.length) console.log(`    nowa: ${answer.slice(0, 300)}`)
  if (options.verbose) for (const line of moved) console.log(`      · ${line}`)
}

const wanted = scenarios.filter(
  ({ name }) => !positionals.length || positionals.some((word) => name.includes(word)),
)
for (const scenario of wanted) {
  try {
    await run(scenario)
  } catch (error) {
    failures.push(scenario.name)
    const { stack, cause } = error instanceof Error ? error : { stack: error, cause: undefined }
    console.log(`✗ ${scenario.name}\n    ${stack}${cause ? `\n    ${cause}` : ''}`)
  }
}
console.log(`\n${wanted.length - failures.length} z ${wanted.length} scenariuszy zgodnych.`)
await legacyDb.end()
await sqlClient.end()
process.exit(failures.length ? 1 : 0)
