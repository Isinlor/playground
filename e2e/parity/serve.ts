/** Serwer nowej gry do porównań: `node --import tsx parity/serve.ts [--fresh]` (`--fresh` tworzy bazę od zera). */
import { execFileSync } from 'node:child_process'

process.env.E2E_PORT ??= '4395'
// Osobny proces, bo przygotowanie kończy się zamknięciem połączeń z bazą.
if (process.argv.includes('--fresh')) {
  const prepare = new URL('../prepare.ts', import.meta.url).pathname
  execFileSync('node', ['--import', 'tsx', prepare], { stdio: 'inherit' })
}
await import('../env.ts')
process.chdir(new URL('../../apps/server', import.meta.url).pathname)
await import('@orodlin/server/main')
