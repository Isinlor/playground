/**
 * Pełny przebieg testów (`pnpm e2e`). Klienta buduje raz, a potem uruchamia obok siebie niezależne części:
 * testy równoległe podzielone na `PARTS` i testy zmieniające cały świat. Każda ma własny serwer i własną bazę,
 * więc resety świata nie przeszkadzają pozostałym. Na końcu sprawdza pokrycie akcji ze wszystkich części razem.
 */
import { execFileSync, spawn } from 'node:child_process'
import { mkdirSync, readFileSync, rmSync } from 'node:fs'
import { availableParallelism } from 'node:os'
import { coverageFile, type Recorded, reportCoverage } from './coverage.ts'
import { PORT } from './env.ts'

const PARTS = Number(process.env.E2E_PARTS ?? 2)
const workers = process.env.E2E_WORKERS ?? String(Math.max(1, Math.floor(availableParallelism() / PARTS)))
const parts = [
  ...Array.from({ length: PARTS }, (_, index) => ({
    name: `część ${index + 1}`,
    args: ['--project=parallel', `--shard=${index + 1}/${PARTS}`],
  })),
  { name: 'świat', args: ['--project=global'] },
].map((part, index) => ({ ...part, port: PORT + index }))

const folder = new URL('.', import.meta.url).pathname
rmSync(new URL('./.coverage/', import.meta.url), { recursive: true, force: true })
mkdirSync(new URL('./.coverage/', import.meta.url), { recursive: true })
execFileSync('pnpm', ['--filter', '@orodlin/web', 'build', '--logLevel', 'warn'], {
  cwd: folder,
  stdio: 'inherit',
})

const runs = parts.map(({ name, args, port }) => {
  const child = spawn('pnpm', ['exec', 'playwright', 'test', '--trace', 'off', ...args], {
    cwd: folder,
    env: {
      ...process.env,
      E2E_PORT: String(port),
      E2E_WORKERS: workers,
      E2E_PREBUILT: 'true',
      COVERAGE: 'save',
    },
  })
  for (const stream of [child.stdout, child.stderr]) {
    let rest = ''
    stream.setEncoding('utf8').on('data', (chunk: string) => {
      const lines = (rest + chunk).split('\n')
      rest = lines.pop()!
      for (const line of lines) console.log(`[${name}] ${line}`)
    })
  }
  return new Promise<boolean>((resolve) => child.on('close', (code) => resolve(code === 0)))
})
const passed = await Promise.all(runs)

const failed = parts.filter((_, index) => !passed[index]).map((part) => part.name)
if (failed.length) {
  console.error(`\nNie przeszły: ${failed.join(', ')}`)
  process.exit(1)
}
const recorded = parts.map(({ port }) => JSON.parse(readFileSync(coverageFile(port), 'utf8')) as Recorded)
const calls = new Set(recorded.flatMap((part) => part.calls))
process.exit(reportCoverage(recorded[0]!.procedures, calls) ? 0 : 1)
