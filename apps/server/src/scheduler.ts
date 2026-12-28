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

export const RESETS_PER_DAY = 11

/** Kiedy nastąpi któryś z kolejnych resetów; 1 to najbliższy. Pełne doby są doliczane bez wyliczania resetów. */
export function resetAfter(count: number): Date {
  const start = new Date()
  start.setUTCDate(start.getUTCDate() + Math.floor((count - 1) / RESETS_PER_DAY))
  const position = (count - 1) % RESETS_PER_DAY
  const times = [MAIN_RESET, SMALL_RESETS].flatMap((pattern) =>
    new Cron(pattern, { timezone: env.TZ_GAME, paused: true }).nextRuns(position + 1, start),
  )
  return times.sort((a, b) => a.getTime() - b.getTime())[position]!
}

export const nextReset = (): Date => resetAfter(1)
