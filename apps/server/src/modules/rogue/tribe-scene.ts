import type { Stat } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { type Actor, tribeOf } from '../../core/actor.ts'
import { must } from '../../core/errors.ts'
import { type Player, players, type Tribe, tribeMembers, tribes } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { tribeSafeLevel } from '../tribes/service.ts'
import {
  type CrimeStats,
  type CrimeWeather,
  crimeRefusal,
  crimeStats,
  crimeWeather,
  firstRefusal,
  offencesAgainst,
} from './common.ts'
import type { OffenceKind } from './schema.ts'

/** Tylu najlepszych klanowiczów pilnuje majątku i tajemnic klanu. */
const GUARDS = 5
/** Cechy, które liczą się u strażników: jedne przy włamaniu, inne przy wywiadzie. */
const THEFT_SENSES = ['intelligence', 'speed', 'agility'] as const satisfies readonly Stat[]
const ESPIONAGE_SENSES = ['intelligence', 'willpower'] as const satisfies readonly Stat[]

type Member = Pick<Player, 'level' | (typeof THEFT_SENSES)[number] | (typeof ESPIONAGE_SENSES)[number]>
/** Suma poziomów i cech strażników klanu. */
export type Guards<S extends Stat = Stat> = Record<'level' | S, number>

/**
 * Zlicza pięciu klanowiczów o najwyższej sumie wskazanych cech. Z kilku o dokładnie takiej samej
 * sumie na warcie staje tylko jeden: ten, który stoi najwyżej na liście.
 */
export function guardsOf<S extends (typeof THEFT_SENSES | typeof ESPIONAGE_SENSES)[number]>(
  members: readonly Member[],
  senses: readonly S[],
): Guards<S> {
  const keenness = (member: Member) =>
    Math.round(senses.reduce((sum, sense) => sum + member[sense], 0) * 1000)
  const unlike = new Map(members.toReversed().map((member) => [keenness(member), member]))
  const guards = [...unlike.values()].sort((a, b) => keenness(b) - keenness(a)).slice(0, GUARDS)
  const total = (key: 'level' | S) => guards.reduce((sum, guard) => sum + guard[key], 0)
  return Object.fromEntries((['level', ...senses] as const).map((key) => [key, total(key)])) as Guards<S>
}

/** Łotrzyk, upatrzony klan i wszystko, od czego zależą szanse przestępstwa. */
export interface TribeScene {
  rogue: Player
  rogueStats: CrimeStats
  tribe: Pick<Tribe, 'id' | 'name' | 'ownerId'>
  isOwn: boolean
  members: number
  /** Strażnicy majątku i strażnicy tajemnic to nie zawsze te same osoby. */
  watchmen: Guards<(typeof THEFT_SENSES)[number]>
  confidants: Guards<(typeof ESPIONAGE_SENSES)[number]>
  /** Poziom sejfu, który strzeże magazynów. */
  safeLevel: number
  weather: CrimeWeather
  thefts: number
  espionages: number
}

async function describeScene(tx: Executor, rogue: Player, tribe: Tribe): Promise<TribeScene> {
  const members = await tx
    .select({
      level: players.level,
      intelligence: players.intelligence,
      speed: players.speed,
      agility: players.agility,
      willpower: players.willpower,
    })
    .from(tribeMembers)
    .innerJoin(players, eq(players.id, tribeMembers.playerId))
    .where(and(eq(tribeMembers.tribeId, tribe.id), eq(tribeMembers.active, true)))
    .orderBy(asc(tribeMembers.joinedAt), asc(players.id))
  const attempts = async (kind: OffenceKind) =>
    (await offencesAgainst(tx, rogue.id, kind, [tribe.id])).get(tribe.id) ?? 0
  return {
    rogue,
    rogueStats: await crimeStats(tx, rogue),
    tribe,
    isOwn: (await tribeOf(tx, rogue.id)) === tribe.id,
    members: members.length,
    watchmen: guardsOf(members, THEFT_SENSES),
    confidants: guardsOf(members, ESPIONAGE_SENSES),
    safeLevel: await tribeSafeLevel(tx, tribe.id),
    weather: await crimeWeather(tx, rogue.location),
    thefts: await attempts('tribe_theft'),
    espionages: await attempts('tribe_espionage'),
  }
}

const NO_SUCH_TRIBE = 'Nie ma takiego klanu.'
/** Scena do pokazania na stronie, bez blokad. */
export async function observeTribe(tx: Executor, rogue: Player, tribeId: number): Promise<TribeScene> {
  const [tribe] = await tx.select().from(tribes).where(eq(tribes.id, tribeId))
  return describeScene(tx, rogue, must(tribe, NO_SUCH_TRIBE))
}
/** Scena akcji: klan jest zablokowany, więc nikt inny nie rusza teraz jego majątku. */
export async function approachTribe({ tx, row }: Actor, tribeId: number): Promise<TribeScene> {
  const [tribe] = await tx.select().from(tribes).where(eq(tribes.id, tribeId)).for('update')
  return describeScene(tx, row, must(tribe, NO_SUCH_TRIBE))
}

/** Za dwa poziomy strażników rośnie o jedną setną trud przestępstwa; połówki zaokrąglają się w górę. */
export const guardedEnergy = (base: number, { level }: Pick<Guards, 'level'>): number =>
  (base * 100 + Math.ceil(level / 2)) / 100

/** Przeszkody wspólne dla wszystkich przestępstw przeciw klanom. */
export const tribeRefusal = (
  { rogue, isOwn }: Pick<TribeScene, 'rogue' | 'isOwn'>,
  energy: number,
  ownTribe: string,
): string | null => crimeRefusal(rogue, energy) ?? firstRefusal([isOwn, ownTribe])
