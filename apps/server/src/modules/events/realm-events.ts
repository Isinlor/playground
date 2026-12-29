import type { Location, WorldEvent } from '@orodlin/shared'
import { eq, sql } from 'drizzle-orm'
import { rng } from '../../core/rng.ts'
import { worldEvents } from '../../core/schema.ts'
import { type ActiveEvent, activeEvent } from '../../core/world.ts'
import type { Tx } from '../../db/client.ts'
import { DEPOSITS } from '../gathering/service.ts'

/** Zdarzenia, które na kilka dni zmieniają zasady w całej krainie albo w jednym mieście. */

const RESETS_PER_DAY = 11
const CITIES = ['altara', 'ardulith'] as const satisfies readonly Location[]

interface RealmEvent {
  good: boolean
  /** Najwięcej dni pełnego działania i „echa”; zero oznacza, że zdarzenie nie ma tej fazy. */
  mainDays: number
  afterDays: number
  /** Dotyka tylko jednego z miast. */
  inCity?: boolean
  /** Dotyczy jednego z pięciu złóż. */
  deposit?: boolean
}
/** W tej kolejności przegląda się zdarzenia, które już trwają. */
const REALM_EVENTS: Record<WorldEvent, RealmEvent> = {
  fire_in_forest: { good: false, mainDays: 3, afterDays: 7 },
  cave_in: { good: false, mainDays: 3, afterDays: 7, deposit: true },
  antimagic_field: { good: false, mainDays: 5, afterDays: 0, inCity: true },
  high_crime: { good: false, mainDays: 5, afterDays: 0, inCity: true },
  rusty_weapons: { good: false, mainDays: 5, afterDays: 0, inCity: true },
  trees_on_ground: { good: true, mainDays: 0, afterDays: 7 },
  rich_mine: { good: true, mainDays: 0, afterDays: 7, deposit: true },
  magic_breakthrough: { good: true, mainDays: 3, afterDays: 0 },
  eclipse: { good: true, mainDays: 2, afterDays: 0 },
  blood_frenzy: { good: true, mainDays: 3, afterDays: 0 },
}

async function active(tx: Tx): Promise<(ActiveEvent & { name: WorldEvent })[]> {
  const running = []
  for (const name of Object.keys(REALM_EVENTS) as WorldEvent[]) {
    const event = await activeEvent(tx, name)
    if (event) running.push({ name, ...event })
  }
  return running
}
export const runningEvents = async (tx: Tx): Promise<WorldEvent[]> =>
  (await active(tx)).map(({ name }) => name)

export async function startRealmEvent(tx: Tx, name: WorldEvent): Promise<void> {
  const { good, inCity, deposit, ...limits } = REALM_EVENTS[name]
  const mainDays = limits.mainDays && rng.int(1, limits.mainDays)
  const afterDays = limits.afterDays && rng.int(1, limits.afterDays)
  const row = {
    good,
    mainResets: mainDays * RESETS_PER_DAY,
    afterResets: afterDays * RESETS_PER_DAY,
    location: inCity ? rng.pick(CITIES) : null,
    detail: deposit ? await freeDeposit(tx) : null,
  }
  await tx
    .insert(worldEvents)
    .values({ name, ...row })
    .onConflictDoUpdate({ target: worldEvents.name, set: row })
}

/**
 * Los omija złoże zajęte przez pierwsze z trwających zdarzeń, które jest w pełni sił albo dotyczy kopalń.
 * Jeśli pierwsze jest inne zdarzenie (na przykład pożar lasu), nic nie jest zajęte i zawał może trafić
 * w to samo złoże co bogata żyła.
 */
async function freeDeposit(tx: Tx): Promise<string> {
  const first = (await active(tx)).find(({ name, main }) => main || REALM_EVENTS[name].deposit)
  return rng.pick(DEPOSITS.filter((deposit) => deposit !== first?.detail))
}

/** Mija kolejny reset: najpierw kończy się pełne działanie zdarzenia, a potem jego „echo”. */
export async function passReset(tx: Tx): Promise<void> {
  const { mainResets, afterResets } = worldEvents
  await tx.update(worldEvents).set({
    mainResets: sql`greatest(${mainResets} - 1, 0)`,
    afterResets: sql`case when ${mainResets} > 0 then ${afterResets} else greatest(${afterResets} - 1, 0) end`,
  })
  await tx
    .update(worldEvents)
    .set({ location: null, detail: null })
    .where(eq(sql`${mainResets} + ${afterResets}`, 0))
}
