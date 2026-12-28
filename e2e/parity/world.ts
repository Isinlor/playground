import { execFile } from 'node:child_process'
import { promisify } from 'node:util'
import { runReset } from '@orodlin/server/core/resets'
import { legacyHost } from './legacy.ts'

/** Zdarzenia całego świata: resety obu gier i pamięć podręczna starej. */

const run = promisify(execFile)
const docker = async (...args: string[]) => (await run('docker', args)).stdout.trim()

let container: Promise<string> | undefined
/** Kontener starej gry poznajemy po adresie, pod którym z nią rozmawiamy. */
async function findContainer(): Promise<string> {
  const ids = (await docker('ps', '-q')).split('\n')
  const format = '{{.Name}} {{range .NetworkSettings.Networks}}{{.IPAddress}} {{end}}'
  const rows = (await docker('inspect', '-f', format, ...ids)).split('\n').map((row) => row.split(' '))
  const found = rows.find((row) => row.includes(legacyHost))
  if (!found) throw new Error(`Żaden kontener nie ma adresu ${legacyHost}`)
  return found[0]!.slice(1)
}
const inContainer = async (...command: string[]) => {
  container ??= findContainer()
  return docker('exec', await container, ...command)
}

/** Stara gra pamięta wyniki niektórych zapytań nawet przez osiem godzin. */
export const forgetLegacyCache = () => inContainer('sh', '-c', 'rm -rf /data/cache/adodb/*')

/** `small` to jeden z dziesięciu resetów w ciągu dnia, `main` to nocna zmiana dnia. */
export async function legacyReset(kind: 'small' | 'main'): Promise<void> {
  const script = '/var/lib/orodlin/bin/reset.php'
  const said = await inContainer('php', '-f', script, kind === 'small' ? 'revive' : 'reset')
  if (/Fatal error|SQL syntax/.test(said)) throw new Error(`reset starej gry: ${said.slice(0, 500)}`)
}
export const modernReset = runReset
