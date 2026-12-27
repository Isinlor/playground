import { sql } from 'drizzle-orm'
import { type Executor, sqlClient } from '../db/client.ts'

/**
 * Powiadomienia na żywo oparte o LISTEN/NOTIFY. NOTIFY wykonane w transakcji
 * dociera do odbiorców dopiero po jej zatwierdzeniu, więc nikt nie zobaczy
 * wiadomości, która została wycofana. Działa też przy wielu instancjach serwera.
 */
const CHANNEL = 'orodlin_events'
type Listener = (payload: string) => void
const listeners = new Map<string, Set<Listener>>()
let started: Promise<unknown> | undefined

function start(): Promise<unknown> {
  started ??= sqlClient.listen(CHANNEL, (raw) => {
    const { topic, payload } = JSON.parse(raw) as { topic: string; payload: string }
    for (const listener of listeners.get(topic) ?? []) listener(payload)
  })
  return started
}

/** Ładunek musi być mały (limit NOTIFY to 8 kB): przesyłaj identyfikatory, nie treści. */
export async function publish(tx: Executor, topic: string, payload = ''): Promise<void> {
  await tx.execute(sql`select pg_notify(${CHANNEL}, ${JSON.stringify({ topic, payload })})`)
}

export async function* subscribe(topics: string[], signal: AbortSignal | undefined): AsyncGenerator<string> {
  await start()
  const queue: string[] = []
  let wake: (() => void) | undefined
  const listener: Listener = (payload) => {
    queue.push(payload)
    wake?.()
  }
  for (const topic of topics) {
    const set = listeners.get(topic) ?? new Set()
    listeners.set(topic, set.add(listener))
  }
  const onAbort = () => wake?.()
  signal?.addEventListener('abort', onAbort)
  try {
    while (!signal?.aborted) {
      while (queue.length) yield queue.shift()!
      if (signal?.aborted) break
      await new Promise<void>((resolve) => {
        wake = resolve
      })
    }
  } finally {
    signal?.removeEventListener('abort', onAbort)
    for (const topic of topics) {
      const set = listeners.get(topic)
      set?.delete(listener)
      if (set?.size === 0) listeners.delete(topic)
    }
  }
}

export const playerTopic = (playerId: number): string => `player:${playerId}`
export const chatTopic = (room: string): string => `chat:${room}`
