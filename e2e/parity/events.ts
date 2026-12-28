import { execFile } from 'node:child_process'
import type { Location, WorldEvent } from '@orodlin/shared'
import { LOCATION, legacyRows, legacyRun } from './legacy.ts'
import { modernDb, schema } from './modern.ts'

/** Losowe zdarzenia świata i resety w obu grach. */

const { tryFate } = await import('@orodlin/server/modules/events/chance')
const { PLAYER_EVENTS } = await import('@orodlin/server/modules/events/player-events')
const { passReset, startRealmEvent } = await import('@orodlin/server/modules/events/realm-events')
const { runReset } = await import('@orodlin/server/core/resets')

type PlayerEvent = keyof typeof PLAYER_EVENTS
/** Nazwy zdarzeń krainy w PHP, w kolejności jego tabeli, i funkcje, które je rozpoczynają. */
const REALM_EVENTS: Record<WorldEvent, [name: string, launch: string]> = {
  fire_in_forest: ['fire_in_forest', 'FireInForest'],
  cave_in: ['cave_in', 'CaveIn'],
  antimagic_field: ['antymagic_field', 'AntymagicField'],
  high_crime: ['high_crime', 'HighCrime'],
  rusty_weapons: ['rusty_weapons', 'RustyWeapons'],
  trees_on_ground: ['trees_on_ground', 'TreesOnGround'],
  rich_mine: ['rich_mine', 'RichMine'],
  magic_breakthrough: ['magic_breakthrough', 'MagicBreakthrough'],
  eclipse: ['eclipse', 'Eclipse'],
  blood_frenzy: ['blood_frenzy', 'BloodFrenzy'],
}
export const REALM_EVENT_NAMES = Object.keys(REALM_EVENTS) as WorldEvent[]
const LEGACY_PLAYER_EVENTS: Record<PlayerEvent, string> = {
  harvest_day: 'HarvestDay',
  familiar_mating: 'FamiliarMating',
  tax_ref: 'TaxRef',
  rich_minerals: 'RichMinerals',
  king_grand: 'KingGrand',
  flood: 'Flood',
  cave_in_player: 'CaveInPlayer',
  goblin_attack: 'GoblinAttack',
  familiar_illness: 'FamiliarIllness',
  stole_deposit: 'StoleDeposit',
}

export interface ActiveEvent {
  name: WorldEvent
  main: number
  after: number
  location?: Location
  detail?: string
}
const startLegacyEvents = (active: ActiveEvent[]): string =>
  [
    'UPDATE randevents_global SET time_1=0, time_2=0, location=NULL, additional_type=NULL',
    ...active.map(({ name, main, after, location, detail }) => {
      const text = (value: string | undefined) => (value ? `'${value}'` : 'NULL')
      return `UPDATE randevents_global SET time_1=${main}, time_2=${after}, additional_type=${text(detail)},
        location=${text(location && LOCATION[location])} WHERE name='${REALM_EVENTS[name][0]}'`
    }),
  ].join(';')
/** Trwają tylko podane zdarzenia. */
export async function setEvents(active: ActiveEvent[] = []): Promise<void> {
  await legacyRun(startLegacyEvents(active))
  await setModernEvents(active)
}
async function setModernEvents(active: ActiveEvent[]): Promise<void> {
  const { worldEvents } = schema
  await modernDb.update(worldEvents).set({ mainResets: 0, afterResets: 0, location: null, detail: null })
  for (const { name, main, after, location = null, detail = null } of active) {
    const set = { mainResets: main, afterResets: after, location, detail }
    await modernDb
      .insert(worldEvents)
      .values({ name, good: false, ...set })
      .onConflictDoUpdate({ target: worldEvents.name, set })
  }
}
/** Trwające zdarzenia: czas, miejsce i złoże. */
export async function events(): Promise<{ legacy: Record<string, number>; modern: Record<string, number> }> {
  const describe = (
    name: WorldEvent,
    {
      main,
      after,
      location,
      detail,
    }: { main: number; after: number; location?: string | null; detail?: string | null },
  ) => ({
    [`${name}: działanie`]: main,
    [`${name}: echo`]: after,
    ...(location && { [`${name}: ${location}`]: 1 }),
    ...(detail && { [`${name}: ${detail}`]: 1 }),
  })
  const legacy = await legacyRows<{
    name: string
    main: number
    after: number
    location: string
    detail: string
  }>(
    'SELECT name, time_1 AS main, time_2 AS after, location, additional_type AS detail FROM randevents_global',
  )
  const modern = await modernDb.select().from(schema.worldEvents)
  return {
    legacy: Object.assign(
      {},
      ...legacy.map(({ location, ...row }) =>
        describe(REALM_EVENT_NAMES.find((name) => REALM_EVENTS[name][0] === row.name)!, {
          ...row,
          location: Object.entries(LOCATION).find(([, name]) => name === location)?.[0],
        }),
      ),
    ),
    modern: Object.assign(
      {},
      ...modern.map(({ name, mainResets, afterResets, location, detail }) =>
        describe(name, { main: mainResets, after: afterResets, location, detail }),
      ),
    ),
  }
}

// --- wywoływanie zdarzeń ---------------------------------------------------------------------------
/** Kontener ze starą grą; to, czego nie da się wywołać z przeglądarki, uruchamia w niej cron. */
const CONTAINER = process.env.LEGACY_CONTAINER ?? 'orodlin-original'
const PHPAPP = '/var/lib/orodlin/phpapp'
/** Wykonuje kod PHP tak, jak cron starej gry. */
export function legacyPhp(code: string): Promise<string> {
  return new Promise((resolve, reject) => {
    const php = execFile('docker', ['exec', '-i', CONTAINER, 'php'], (error, stdout) =>
      error || /Fatal error/.test(stdout) ? reject(new Error(stdout, { cause: error })) : resolve(stdout),
    )
    php.stdin!.end(`<?php
      chdir('${PHPAPP}');
      set_include_path('${PHPAPP}:' . get_include_path());
      require_once('includes/common.php');
      installAutoloader();
      require_once('includes/config.php');
      require_once('includes/resets.php');
      $db -> SetFetchMode(ADODB_FETCH_ASSOC);
      ${code}`)
  })
}
export const legacyReset = (kind: 'small' | 'main') =>
  legacyPhp(`$db -> SetFetchMode(ADODB_FETCH_NUM); ${kind}reset();`)
export const modernReset = runReset

export const passLegacyReset = () => legacyPhp('RandEvents::reset();')
export const passModernReset = () => modernDb.transaction(passReset)

export const launchLegacy = (name: WorldEvent) =>
  legacyPhp(`RandEventsGlobal::lunch_${REALM_EVENTS[name][1]}();`)
export const launchModern = (name: WorldEvent) => modernDb.transaction((tx) => startRealmEvent(tx, name))

export const strikeLegacy = (name: PlayerEvent) =>
  legacyPhp(`RandEventsPlayers::lunch_${LEGACY_PLAYER_EVENTS[name]}();`)
export const strikeModern = (name: PlayerEvent) => modernDb.transaction((tx) => PLAYER_EVENTS[name](tx))

export async function forgetFates(): Promise<void> {
  await legacyRun('UPDATE randevents_stats SET hitTimesEver=0')
  await modernDb.delete(schema.worldEventLog)
}
/** Los `days` razy decyduje o zdarzeniu; za każdym razem trwają tylko zdarzenia `active`. */
export async function fateLegacy(days: number, active: ActiveEvent[]): Promise<void> {
  await legacyPhp(`
    for ($day = 0; $day < ${days}; $day++) {
      foreach (explode(';', ${JSON.stringify(startLegacyEvents(active))}) as $sql) $db -> Execute($sql);
      RandEvents::roll();
    }`)
}
export async function fateModern(days: number, active: ActiveEvent[]): Promise<void> {
  for (let day = 0; day < days; day++) {
    await setModernEvents(active)
    await modernDb.transaction(tryFate)
  }
}
/** Ile razy przyszło każde ze zdarzeń. */
export async function fates(): Promise<{ legacy: Record<string, number>; modern: Record<string, number> }> {
  const legacy = await legacyRows<{ name: string; times: number }>(
    'SELECT eventName AS name, hitTimesEver AS times FROM randevents_stats',
  )
  const modern: Record<string, number> = {}
  for (const { name } of await modernDb.select().from(schema.worldEventLog))
    modern[name] = (modern[name] ?? 0) + 1
  return {
    legacy: Object.fromEntries(
      legacy.map(({ name, times }) => [name === 'antymagic_field' ? 'antimagic_field' : name, times]),
    ),
    modern,
  }
}
