import type { IncomingHttpHeaders } from 'node:http'

/**
 * Rejestr udanych wywołań API wykonanych przez przeglądarkę. Działa tylko z
 * TEST_SUPPORT; na jego podstawie testy E2E sprawdzają, że każda akcja gry
 * została wykonana przez interfejs.
 */
const calls = new Map<string, number>()

export function recordCall(type: string, path: string, headers: IncomingHttpHeaders): void {
  if (type !== 'subscription' && headers['x-orodlin-client'] !== 'web') return
  calls.set(`${type}:${path}`, (calls.get(`${type}:${path}`) ?? 0) + 1)
}
export const recordedCalls = (): Record<string, number> => Object.fromEntries(calls)
