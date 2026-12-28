import type { WorldEvent } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import { rng } from '../../core/rng.ts'
import { logEntries, players } from '../../core/schema.ts'
import { markNew } from '../../core/visits.ts'
import type { Tx } from '../../db/client.ts'
import { recordWorldEvent } from '../chronicles/service.ts'
import { PLAYER_EVENTS, type PlayerEvent } from './player-events.ts'
import { runningEvents, startRealmEvent } from './realm-events.ts'

type EventName = WorldEvent | PlayerEvent
const RUMOUR =
  'Plotki głoszą, że w krainie wydarzyło się coś nowego. ' +
  'Zajrzyj do [url=/kroniki/zdarzenia]Kronik Orodlinu[/url].'
/** Zdarzenie przychodzi przy 3 z 51 wyników rzutu, czyli średnio co 17 dni. */
const LAST_FACE = 50
const EVENTFUL_FACES = 3

const GOOD: readonly EventName[] = [
  'harvest_day',
  'familiar_mating',
  'tax_ref',
  'rich_minerals',
  'king_grand',
  'trees_on_ground',
  'rich_mine',
  'magic_breakthrough',
  'eclipse',
  'blood_frenzy',
]
/** Klęski dotykające pojedynczych graczy są dwa razy częstsze. */
const BAD: readonly EventName[] = [
  'flood',
  'flood',
  'cave_in_player',
  'cave_in_player',
  'goblin_attack',
  'goblin_attack',
  'familiar_illness',
  'familiar_illness',
  'stole_deposit',
  'fire_in_forest',
  'cave_in',
  'antimagic_field',
  'high_crime',
  'rusty_weapons',
]

const isPlayerEvent = (name: EventName): name is PlayerEvent => name in PLAYER_EVENTS

/**
 * Raz dziennie los decyduje, czy w krainie coś się wydarzy. Trwające zdarzenia są pomijane, z wyjątkiem
 * pierwszego na liście: ono jedno może przyjść znowu i zacząć się od początku.
 */
export async function tryFate(tx: Tx): Promise<void> {
  if (rng.int(0, LAST_FACE) >= EVENTFUL_FACES) return
  const [, ...skipped] = await runningEvents(tx)
  const candidates = rng.pick([GOOD, BAD]).filter((name) => isPlayerEvent(name) || !skipped.includes(name))
  await launch(tx, rng.pick(candidates))
}

/** Rozpoczyna zdarzenie, zapisuje je w kronikach i rozpuszcza po krainie plotki. */
async function launch(tx: Tx, name: EventName): Promise<void> {
  let affected = 0
  if (isPlayerEvent(name)) affected = await PLAYER_EVENTS[name](tx)
  else await startRealmEvent(tx, name)
  await recordWorldEvent(tx, name, affected)
  await markNew(tx, 'chronicles')
  await tx.execute(
    sql`insert into ${logEntries} (player_id, body, category) select ${players.id}, ${RUMOUR}, 'event' from ${players}`,
  )
}
