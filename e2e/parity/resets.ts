import { execFile } from 'node:child_process'
import { promisify } from 'node:util'

/**
 * Resety całego świata: mały (co dwie godziny) i główny (raz na dobę). Scenariusz z resetem musi mieć
 * `serial: true`, bo reset dotyka wszystkich graczy naraz.
 */
const { runReset } = await import('@orodlin/server/core/resets')

/** Oryginał wykonuje reset skryptem uruchamianym z crona, więc trzeba wejść do jego kontenera. */
const CONTAINER = process.env.LEGACY_CONTAINER ?? 'orodlin-original'
const SCRIPT = '/var/lib/orodlin/bin/reset.php'
const run = promisify(execFile)

export const legacyReset = (kind: 'small' | 'main') =>
  run('docker', ['exec', CONTAINER, 'php', '-f', SCRIPT, kind === 'main' ? 'reset' : 'revive'])
export const modernReset = runReset
