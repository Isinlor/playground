import { type Location, STATS, type Stat } from '@orodlin/shared'
import { and, eq, inArray, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { effectiveStats, equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import type { Player } from '../../core/schema.ts'
import { activeEvent } from '../../core/world.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { type OffenceKind, rogueOffences } from './schema.ts'

/** To, co łączy wszystkie przestępstwa: cechy łotrzyka, opis szansy, warunki wstępne i liczenie powtórek. */

/** Opis szansy powodzenia pokazywany łotrzykowi zamiast liczby (dawne `showProbablility`). */
export function chanceLabel(chance: number): string {
  if (chance <= 5) return 'wręcz niemożliwa'
  if (chance <= 20) return 'nikła szansa'
  if (chance <= 40) return 'nie będzie łatwo'
  if (chance <= 60) return 'na dwoje babka wróżyła'
  if (chance <= 80) return 'całkiem prawdopodobna'
  if (chance < 90) return 'dość łatwa'
  return 'bułka z masłem'
}

const isStat = (value: string | null): value is Stat => STATS.some((stat) => stat === value)

/** Cechy łotrzyka z premią ekwipunku i błogosławieństwa. */
export async function crimeStats(tx: Executor, player: Player): Promise<Record<Stat, number>> {
  const stats = effectiveStats(player, await equippedItems(tx, player.id))
  if (isStat(player.blessing)) stats[player.blessing] += player.blessingValue
  return stats
}
/** Udana akcja zużywa błogosławieństwo, które ją wspomogło. */
export async function spendCrimeBlessing(actor: Actor): Promise<void> {
  if (isStat(actor.row.blessing)) await actor.update({ blessing: null, blessingValue: 0 })
}

/** Mnożnik szansy każdej akcji łotrzyka podczas zaćmienia słońca. */
export async function eclipseFactor(tx: Executor): Promise<number> {
  const eclipse = await activeEvent(tx, 'eclipse')
  return eclipse?.main ? eclipse.strength : 1
}

/** Treść pierwszej spełnionej przeszkody albo null, gdy nic nie stoi na drodze. */
export const firstRefusal = (...obstacles: readonly (readonly [boolean, string])[]): string | null =>
  obstacles.find(([stands]) => stands)?.[1] ?? null

/** Dlaczego gracz nie może teraz popełnić żadnego przestępstwa, które wymaga tyle energii. */
export const crimeRefusal = (player: Player, energy: number): string | null =>
  firstRefusal(
    [player.class !== 'rogue', 'Tylko łotrzyk potrafi takie rzeczy.'],
    [player.hp <= 0, 'Nie możesz wykonać tej czynności, jesteś martwy!'],
    [player.immune, 'Nie możesz wykonać tej czynności, posiadasz immunitet!'],
    [player.energy < energy, 'Jesteś zbyt zmęczony, odpocznij!'],
  )

/** Odmawia, gdy gracz nie jest łotrzykiem albo nie może teraz popełnić przestępstwa; pobiera energię. */
export async function beginCrime(actor: Actor, energy: number): Promise<void> {
  const refusal = crimeRefusal(actor.row, energy)
  if (refusal) fail(refusal)
  await actor.spendEnergy(energy)
}

/** Mnożniki zdarzeń świata: wzmożone patrole w danym miejscu i zaćmienie słońca. */
export interface CrimeWeather {
  patrols: number
  eclipse: number
}
export async function crimeWeather(tx: Executor, location: Location): Promise<CrimeWeather> {
  const patrols = await activeEvent(tx, 'high_crime')
  return {
    patrols: patrols?.main && patrols.location === location ? patrols.strength : 1,
    eclipse: await eclipseFactor(tx),
  }
}

// --- powtórki -----------------------------------------------------------------------
/** Ile razy od ostatniego resetu łotrzyk próbował już szczęścia u każdej z ofiar. */
export async function offencesAgainst(
  tx: Executor,
  rogueId: number,
  kind: OffenceKind,
  targetIds: readonly number[],
): Promise<Map<number, number>> {
  if (!targetIds.length) return new Map()
  const rows = await tx
    .select({ targetId: rogueOffences.targetId, times: rogueOffences.times })
    .from(rogueOffences)
    .where(
      and(
        eq(rogueOffences.rogueId, rogueId),
        eq(rogueOffences.kind, kind),
        inArray(rogueOffences.targetId, [...targetIds]),
      ),
    )
  return new Map(rows.map(({ targetId, times }) => [targetId, times]))
}
/** Zapamiętuje kolejną próbę; do resetu każda następna będzie trudniejsza. */
export async function countOffence(tx: Tx, rogueId: number, kind: OffenceKind, targetId: number) {
  await tx
    .insert(rogueOffences)
    .values({ rogueId, kind, targetId })
    .onConflictDoUpdate({
      target: [rogueOffences.rogueId, rogueOffences.kind, rogueOffences.targetId],
      set: { times: sql`${rogueOffences.times} + 1` },
    })
}
