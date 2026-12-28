import type { Stat } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { type Actor, lockPlayer, tribeOf } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { type Player, players } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { safeLevel } from '../bank/service.ts'
import { sleepingPlayers } from '../houses/service.ts'
import {
  type CrimeWeather,
  crimeRefusal,
  crimeStats,
  crimeWeather,
  firstRefusal,
  offencesAgainst,
} from './common.ts'
import type { OffenceKind } from './schema.ts'

/** Łotrzyk, upatrzona ofiara i wszystko, od czego zależą szanse przestępstwa. */
export interface Scene {
  rogue: Player
  victim: Player
  /** Cechy z premią ekwipunku i błogosławieństw. */
  rogueStats: Record<Stat, number>
  victimStats: Record<Stat, number>
  asleep: boolean
  sameTribe: boolean
  /** Poziom zabezpieczeń skrytki bankowej ofiary. */
  safeLevel: number
  weather: CrimeWeather
  /** Wcześniejsze próby u tej ofiary, liczone od ostatniego resetu. */
  thefts: number
  espionages: number
}

async function describeScene(tx: Executor, rogue: Player, victim: Player): Promise<Scene> {
  const [mine, theirs] = [await tribeOf(tx, rogue.id), await tribeOf(tx, victim.id)]
  const attempts = async (kind: OffenceKind) =>
    (await offencesAgainst(tx, rogue.id, kind, [victim.id])).get(victim.id) ?? 0
  return {
    rogue,
    victim,
    rogueStats: await crimeStats(tx, rogue),
    victimStats: await crimeStats(tx, victim),
    asleep: (await sleepingPlayers(tx, [victim.id])).has(victim.id),
    sameTribe: mine !== null && mine === theirs,
    safeLevel: await safeLevel(tx, victim.id),
    weather: await crimeWeather(tx, rogue.location),
    thefts: await attempts('player_theft'),
    espionages: await attempts('player_espionage'),
  }
}

/** Scena do pokazania na stronie, bez blokad. */
export async function observe(tx: Executor, rogue: Player, victimId: number): Promise<Scene> {
  const [victim] = await tx.select().from(players).where(eq(players.id, victimId))
  return describeScene(tx, rogue, must(victim, 'Nie ma takiego gracza.'))
}

/** Scena akcji: obaj gracze są zablokowani. `mirror` to odpowiedź dla kogoś, kto wybrał samego siebie. */
export async function approach(actor: Actor, victimId: number, mirror: string): Promise<Scene> {
  if (victimId === actor.id) fail(mirror)
  const victim = await lockPlayer(actor.tx, victimId)
  return describeScene(actor.tx, actor.row, victim.row)
}

/** Nowych mieszkańców chroni prawo: przez pierwsze dni nikt nie może ich skrzywdzić. */
export const MIN_VICTIM_AGE = 4
export type Harm = 'okradać' | 'zabijać' | 'szpiegować'

/** Przeszkody wspólne dla wszystkich przestępstw przeciw graczom. */
export const victimRefusal = (
  { rogue, victim, sameTribe }: Pick<Scene, 'rogue' | 'victim' | 'sameTribe'>,
  harm: Harm,
  energy: number,
): string | null =>
  crimeRefusal(rogue, energy) ??
  firstRefusal(
    [victim.frozenDays > 0, `Nie możesz ${harm} tego gracza, ponieważ jego konto jest zablokowane.`],
    [sameTribe, `Nie możesz ${harm} członków swojego klanu!`],
    [victim.age < MIN_VICTIM_AGE, `Nie możesz ${harm} mieszkańców młodszych niż ${MIN_VICTIM_AGE} dni.`],
  )
