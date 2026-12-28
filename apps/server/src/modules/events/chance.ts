import { LOCATION_LABELS, plural, type WorldEvent } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import tales from '../../content/world-events.json' with { type: 'json' }
import { rng } from '../../core/rng.ts'
import { logEntries, players } from '../../core/schema.ts'
import { markNew } from '../../core/visits.ts'
import { activeEvent } from '../../core/world.ts'
import type { Tx } from '../../db/client.ts'
import { recordWorldEvent } from '../chronicles/service.ts'
import { DEPOSIT_RULES } from '../gathering/service.ts'
import { publishUpdate } from '../news/service.ts'
import { PLAYER_EVENTS, type PlayerEvent } from './player-events.ts'
import { startRealmEvent } from './realm-events.ts'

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

/** Raz dziennie los decyduje, czy w krainie coś się wydarzy. */
export async function tryFate(tx: Tx): Promise<void> {
  if (rng.int(0, LAST_FACE) >= EVENTFUL_FACES) return
  const candidates: EventName[] = []
  for (const name of rng.pick([GOOD, BAD])) {
    const running = !isPlayerEvent(name) && (await activeEvent(tx, name))
    if (!running) candidates.push(name)
  }
  await launch(tx, rng.pick(candidates))
}

/** Rozpoczyna zdarzenie, zapisuje je w kronikach, a po krainie rozpuszcza wieści i plotki. */
async function launch(tx: Tx, name: EventName): Promise<void> {
  const { tale, scope, affected } = isPlayerEvent(name)
    ? await strikePlayers(tx, name)
    : await strikeRealm(tx, name)
  await publishUpdate(tx, {
    title: 'Obwieszczenie',
    body: `${tale}\n\n[i]${scope.join('\n')}[/i]`,
    authorId: null,
  })
  await recordWorldEvent(tx, name, affected)
  await markNew(tx, 'chronicles')
  await tx.execute(
    sql`insert into ${logEntries} (player_id, body, category) select ${players.id}, ${RUMOUR}, 'event' from ${players}`,
  )
}

async function strikePlayers(tx: Tx, name: PlayerEvent) {
  const affected = await PLAYER_EVENTS[name](tx)
  return { tale: tales[name], scope: [`Liczba graczy, których objęło zdarzenie: ${affected}.`], affected }
}

const days = (count: number) => `${count} ${plural(count, 'dzień', 'dni', 'dni')}`
async function strikeRealm(tx: Tx, name: WorldEvent) {
  const { mainDays, afterDays, city, deposit } = await startRealmEvent(tx, name)
  const scope: string[] = []
  if (city) scope.push(`Zdarzenie objęło miasto ${LOCATION_LABELS[city]}.`)
  if (mainDays) scope.push(`Czas trwania zdarzenia: ${days(mainDays)}.`)
  if (afterDays) scope.push(`Reperkusje zdarzenia: ${days(afterDays)}.`)
  const tale = deposit ? tales[name].replace('{surowiec}', DEPOSIT_RULES[deposit].genitive) : tales[name]
  return { tale, scope, affected: 0 }
}
