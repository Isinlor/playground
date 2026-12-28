import { and, eq, isNull } from 'drizzle-orm'
import { LegacyPlayer, legacyRows, legacyRun } from './legacy.ts'
import { ModernPlayer, modernDb, schema } from './modern.ts'
import type { Extra, Pair } from './scenario.ts'
import { BASE_PLAYER, EMPTY, type Flat, flatten, type State } from './state.ts'

/** Kolejne postacie potrzebne scenariuszowi: ofiara, kandydat do klanu, małżonek. */

const companions = new WeakMap<Pair, Map<number, Promise<Pair>>>()
/** `nth` postać towarzysząca parze ze scenariusza; zakładana raz, przy pierwszym użyciu. */
export function companion(pair: Pair, nth = 1): Promise<Pair> {
  const known = companions.get(pair) ?? new Map<number, Promise<Pair>>()
  companions.set(pair, known)
  const created = known.get(nth) ?? create(pair, nth)
  known.set(nth, created)
  return created
}
async function create(pair: Pair, nth: number): Promise<Pair> {
  const name = `${pair.modern.name} ${nth + 1}`
  const other = {
    legacy: new LegacyPlayer(pair.legacy.id + 100 * nth, name),
    modern: new ModernPlayer(name),
  }
  await other.legacy.create()
  await other.modern.create()
  return other
}

/** Ustawia postać w obu grach tak, jak robi to scenariusz z główną parą. */
export async function place(pair: Pair, state: Partial<State> = {}): Promise<void> {
  const full: State = { ...EMPTY, ...state, player: { ...BASE_PLAYER, ...state.player } }
  await Promise.all([pair.legacy.put(full), pair.modern.put(full)])
}

const prefixed = (prefix: string, flat: Flat) =>
  Object.fromEntries([...flat].map(([key, value]) => [`${prefix}: ${key}`, value]))
/** Stan innej postaci, do pola `extra` scenariusza. */
export async function watch(prefix: string, pair: Pair): Promise<Extra> {
  const [legacy, modern] = await Promise.all([pair.legacy.take(), pair.modern.take()])
  return { legacy: prefixed(prefix, flatten(legacy)), modern: prefixed(prefix, flatten(modern)) }
}
/** Liczba nowych wpisów w dzienniku: kto dowiedział się o zdarzeniu. */
export async function journal(who: string, pair: Pair): Promise<Extra> {
  const key = `${who}: wpisy w dzienniku`
  const [row] = await legacyRows<{ n: number }>(
    `SELECT COUNT(*) AS n FROM log WHERE owner=${pair.legacy.id} AND unread='F'`,
  )
  const modern = await modernDb
    .select({ id: schema.logEntries.id })
    .from(schema.logEntries)
    .where(and(eq(schema.logEntries.playerId, pair.modern.id), isNull(schema.logEntries.readAt)))
  return { legacy: { [key]: Number(row!.n) }, modern: { [key]: modern.length } }
}
export async function together(...parts: (Extra | Promise<Extra>)[]): Promise<Extra> {
  const all = await Promise.all(parts)
  return {
    legacy: Object.assign({}, ...all.map((part) => part.legacy)),
    modern: Object.assign({}, ...all.map((part) => part.modern)),
  }
}
/** Zdarzenie w obu grach naraz, np. reset. */
export const both = (legacy: string, modern: Promise<unknown>) => Promise.all([legacyRun(legacy), modern])
