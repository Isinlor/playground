import type { Location } from '@orodlin/shared'
import { and, asc, desc, eq, inArray, isNotNull, isNull, sql } from 'drizzle-orm'
import { players } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { updateHouse } from './home.ts'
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
 * Dopisuje punkty budowlane do domu gracza w mieście `near`, a gdy go tam nie ma, do najstarszego.
 * Zwraca false, gdy gracz nie ma żadnego domu.
 */
export async function addBuildPoints(
  tx: Executor,
  playerId: number,
  points: number,
  near: Location,
): Promise<boolean> {
  const [house] = await tx
    .select()
    .from(houses)
    .where(and(eq(houses.ownerId, playerId), isNull(houses.salePrice)))
    .orderBy(desc(sql`${houses.town} = ${near}`), asc(houses.id))
    .limit(1)
    .for('update')
  if (!house) return false
  await updateHouse(tx, house, { buildPoints: house.buildPoints + points })
  return true
}

/**
 * Odbiera graczowi wszystkie domy (restart postaci, usunięcie konta): dom ze współlokatorem przechodzi
 * na niego, pozostałe znikają razem z ofertami sprzedaży.
 */
export async function giveUpHouses(tx: Executor, playerId: number): Promise<void> {
  await tx.update(houses).set({ lodgerId: null }).where(eq(houses.lodgerId, playerId))
  await tx
    .update(houses)
    .set({ ownerId: sql`${houses.lodgerId}`, lodgerId: null })
    .where(and(eq(houses.ownerId, playerId), isNotNull(houses.lodgerId)))
  await tx.delete(houses).where(eq(houses.ownerId, playerId))
}
