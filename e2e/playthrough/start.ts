/**
 * `pnpm playthrough`: świeży świat, własny serwer i cała rozgrywka do obu głównych celów. Trwa kilkanaście minut
 * i setki dni gry, więc nie należy do zwykłych testów. `PLAYTHROUGH_RESUME=1` wraca do przerwanej rozgrywki.
 */
import { execFileSync, spawn } from 'node:child_process'
import { setTimeout as sleep } from 'node:timers/promises'

process.env.E2E_PORT ??= '4390'
const { ADMIN_DATABASE_URL, BASE_URL, DATABASE_NAME, SERVER_ENV } = await import('../env.ts')
const folder = new URL('..', import.meta.url).pathname
const env = { ...process.env, ...SERVER_ENV }

if (!process.env.PLAYTHROUGH_RESUME) {
  execFileSync('node', ['--import', 'tsx', 'prepare.ts'], { cwd: folder, env, stdio: 'inherit' })
  // Baza jest jednorazowa: tysiące drobnych zapisów nie muszą czekać na dysk.
  const { createDb } = await import('@orodlin/server/db/client')
  const { sql } = createDb(ADMIN_DATABASE_URL, { max: 1 })
  await sql.unsafe(`alter database ${DATABASE_NAME} set synchronous_commit = off`)
  await sql.end()
}

const server = spawn('node', ['--import', 'tsx', 'src/main.ts'], {
  cwd: new URL('../../apps/server/', import.meta.url).pathname,
  env,
  stdio: ['ignore', 'ignore', 'inherit'],
})
const healthy = () =>
  fetch(`${BASE_URL}/api/health`).then(
    ({ ok }) => ok,
    () => false,
  )
for (let i = 0; i < 100 && !(await healthy()); i++) await sleep(200)

const game = spawn('node', ['--import', 'tsx', 'playthrough/run.ts'], { cwd: folder, env, stdio: 'inherit' })
const code = await new Promise<number | null>((resolve) => game.on('close', resolve))
server.kill()
process.exit(code ?? 1)
