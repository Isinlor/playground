import type { Location, WorldEvent } from '@orodlin/shared'
import { eq, sql } from 'drizzle-orm'
import { rng } from '../../core/rng.ts'
import { worldEvents } from '../../core/schema.ts'
import { activeEvent } from '../../core/world.ts'
import type { Tx } from '../../db/client.ts'
import { DEPOSITS, type Deposit } from '../gathering/service.ts'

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
  /** Dotyczy jednego złoża, innego niż to, którym zajmuje się zdarzenie przeciwne. */
  opposite?: WorldEvent
}
const REALM_EVENTS: Record<WorldEvent, RealmEvent> = {
  trees_on_ground: { good: true, mainDays: 0, afterDays: 7 },
  rich_mine: { good: true, mainDays: 0, afterDays: 7, opposite: 'cave_in' },
  magic_breakthrough: { good: true, mainDays: 3, afterDays: 0 },
  eclipse: { good: true, mainDays: 2, afterDays: 0 },
  blood_frenzy: { good: true, mainDays: 3, afterDays: 0 },
  fire_in_forest: { good: false, mainDays: 3, afterDays: 7 },
  cave_in: { good: false, mainDays: 3, afterDays: 7, opposite: 'rich_mine' },
  antimagic_field: { good: false, mainDays: 5, afterDays: 0, inCity: true },
  high_crime: { good: false, mainDays: 5, afterDays: 0, inCity: true },
  rusty_weapons: { good: false, mainDays: 5, afterDays: 0, inCity: true },
}

interface StartedEvent {
  mainDays: number
  afterDays: number
  city: Location | null
  deposit: Deposit | null
}

export async function startRealmEvent(tx: Tx, name: WorldEvent): Promise<StartedEvent> {
  const { good, inCity, opposite, ...limits } = REALM_EVENTS[name]
  const mainDays = limits.mainDays && rng.int(1, limits.mainDays)
  const afterDays = limits.afterDays && rng.int(1, limits.afterDays)
  const city = inCity ? rng.pick(CITIES) : null
  const deposit = opposite ? await freeDeposit(tx, opposite) : null
  const row = {
    good,
    mainResets: mainDays * RESETS_PER_DAY,
    afterResets: afterDays * RESETS_PER_DAY,
    location: city,
    detail: deposit,
  }
  await tx
    .insert(worldEvents)
    .values({ name, ...row })
    .onConflictDoUpdate({ target: worldEvents.name, set: row })
  return { mainDays, afterDays, city, deposit }
}

async function freeDeposit(tx: Tx, opposite: WorldEvent): Promise<Deposit> {
  const taken = (await activeEvent(tx, opposite))?.detail
  return rng.pick(DEPOSITS.filter((deposit) => deposit !== taken))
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
