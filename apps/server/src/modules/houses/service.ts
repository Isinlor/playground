import type { Location } from '@orodlin/shared'
import { asc, desc, eq, sql } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { houses } from './schema.ts'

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
