import { Cron } from 'croner'
import { runReset } from './core/resets.ts'
import { env } from './env.ts'

/** Harmonogram z oryginału: główny reset o północy i dziesięć mniejszych w ciągu dnia. */
export const MAIN_RESET = '0 0 * * *'
export const SMALL_RESETS = '0 8,10,12,14,16,18,20,21,22,23 * * *'

export function startScheduler(): () => void {
  const options = {
    timezone: env.TZ_GAME,
    protect: true,
    catch: (error: unknown) => console.error('Reset nie powiódł się:', error),
  }
  const jobs = [
    new Cron(MAIN_RESET, options, () => runReset('main')),
    new Cron(SMALL_RESETS, options, () => runReset('small')),
  ]
  return () => {
    for (const job of jobs) job.stop()
  }
}

export function nextReset(): Date {
  const next = [MAIN_RESET, SMALL_RESETS].map(
    (c) => new Cron(c, { timezone: env.TZ_GAME, paused: true }).nextRun()!,
  )
  return new Date(Math.min(...next.map((date) => date.getTime())))
}
