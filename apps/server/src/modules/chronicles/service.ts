import { desc, gt, or } from 'drizzle-orm'
import { worldEvents } from '../../core/schema.ts'
import { getSetting } from '../../core/settings.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { worldEventLog } from './schema.ts'

/** Zdarzenia losowe pod nazwami, które znają kronikarze. */
export const WORLD_EVENT_TITLES = {
  fire_in_forest: 'Pożar w lesie',
  trees_on_ground: 'Wichura',
  cave_in: 'Zawał w kopalni',
  rich_mine: 'Bogata żyła w kopalni',
  antimagic_field: 'Pole antymagiczne',
  magic_breakthrough: 'Magiczne przesilenia',
  high_crime: 'Fala kradzieży',
  eclipse: 'Zaćmienie',
  rusty_weapons: 'Wilgotne powietrze',
  blood_frenzy: 'Bojowy nastrój',
  flood: 'Powódź',
  harvest_day: 'Urodzaj plonów',
  cave_in_player: 'Tąpnięcie w szybie kopalnianym',
  rich_minerals: 'Żyła surowców',
  goblin_attack: 'Najazd goblinów',
  king_grand: 'Nadanie ziemi przez króla',
  familiar_illness: 'Zaraza chowańców',
  familiar_mating: 'Gody chowańców',
  stole_deposit: 'Kradzież depozytów w banku',
  tax_ref: 'Zwrot podatków',
} as const
export type ChronicledEvent = keyof typeof WORLD_EVENT_TITLES

/** Zapisuje w kronikach zdarzenie losowe i liczbę graczy, których objęło. */
export async function recordWorldEvent(tx: Tx, name: ChronicledEvent, affected: number): Promise<void> {
  await tx.insert(worldEventLog).values({ name, players: affected, era: await getSetting(tx, 'era') })
}

const RECENT_DAYS = 30
const DAY = 24 * 60 * 60 * 1000

/** Trwające zdarzenia, zdarzenia z ostatnich 30 dni i statystyki wszystkich. */
export async function eventChronicle(tx: Executor, now = Date.now()) {
  const era = await getSetting(tx, 'era')
  const running = await tx
    .select()
    .from(worldEvents)
    .where(or(gt(worldEvents.mainResets, 0), gt(worldEvents.afterResets, 0)))
  const log = await tx.select().from(worldEventLog).orderBy(desc(worldEventLog.id))
  const stats = Object.entries(WORLD_EVENT_TITLES).map(([name, title]) => {
    const all = log.filter((row) => row.name === name)
    const thisEra = all.filter((row) => row.era === era)
    const sum = (rows: typeof all) => rows.reduce((total, row) => total + row.players, 0)
    return {
      name,
      title,
      lastAt: all[0]?.createdAt ?? null,
      lastPlayers: all[0]?.players ?? 0,
      timesInEra: thisEra.length,
      timesEver: all.length,
      playersInEra: sum(thisEra),
      playersEver: sum(all),
    }
  })
  return {
    active: running.map((event) => ({
      ...event,
      title: WORLD_EVENT_TITLES[event.name],
      startedAt: stats.find((row) => row.name === event.name)?.lastAt ?? null,
    })),
    recent: stats.filter((row) => row.lastAt && now - row.lastAt.getTime() < RECENT_DAYS * DAY),
    stats,
  }
}
