import type { Location } from '@orodlin/shared'
import { and, asc, desc, eq, inArray, sql } from 'drizzle-orm'
import { players } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { houses } from './schema.ts'

/** Którzy z podanych graczy śpią (we własnej sypialni albo w przytułku), a więc nie można ich zaatakować. */
export async function sleepingPlayers(tx: Executor, ids: readonly number[]): Promise<Set<number>> {
  if (!ids.length) return new Set()
  const rows = await tx
    .select({ id: players.id })
    .from(players)
    .where(and(inArray(players.id, [...ids]), eq(players.asleep, true)))
  return new Set(rows.map((row) => row.id))
}

/**
 * Dodaje punkty budowlane do jednego domu gracza: tego w mieście, w którym przebywa,
 * a gdy go tam nie ma, do najstarszego. Zwraca false, gdy gracz nie ma domu.
 */
export async function addBuildPoints(
  tx: Executor,
  playerId: number,
  points: number,
  near: Location,
): Promise<boolean> {
  const [house] = await tx
    .select({ id: houses.id })
    .from(houses)
    .where(eq(houses.ownerId, playerId))
    .orderBy(desc(sql`${houses.town} = ${near}`), asc(houses.id))
    .limit(1)
    .for('update')
  if (!house) return false
  await tx
    .update(houses)
    .set({ buildPoints: sql`${houses.buildPoints} + ${points}` })
    .where(eq(houses.id, house.id))
  return true
}

/**
 * Którzy z podanych graczy śpią (w sypialni swojego domu albo w przytułku), a więc nie można ich
 * zaatakować. Sen należy do modułu domów; dopóki go nie zapisuje, nikt nie śpi.
 */
export async function sleepingPlayers(_tx: Executor, _ids: readonly number[]): Promise<Set<number>> {
  return new Set()
}
