import type { Town } from '@orodlin/shared'
import { and, eq, isNull, or } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import type { Executor } from '../../db/client.ts'
import { type House, houses } from './schema.ts'

/** W Pirackiej Przystani nikt nie buduje domów. */
export const HOUSE_TOWNS = ['altara', 'ardulith'] as const satisfies readonly Town[]
export type HouseTown = (typeof HOUSE_TOWNS)[number]

/** Najlepszy rodzaj domu, na który starcza jego wartości i liczby pokoi. */
const HOUSE_TYPES = [
  { name: 'Pałac', value: 100, rooms: 21 },
  { name: 'Rezydencja', value: 51, rooms: 11 },
  { name: 'Kamienica', value: 21, rooms: 6 },
  { name: 'Wiejska chata', value: 6, rooms: 4 },
  { name: 'Rudera', value: 0, rooms: 1 },
]
export const houseType = (house: Pick<House, 'value' | 'rooms'>): string =>
  HOUSE_TYPES.find((type) => house.value >= type.value && house.rooms >= type.rooms)?.name ?? 'Pusta działka'

export const freeRooms = (house: Pick<House, 'rooms' | 'bedroom' | 'wardrobes'>): number =>
  house.rooms - house.wardrobes - (house.bedroom ? 1 : 0)

/** Dom, w którym gracz mieszka w danym mieście: własny albo cudzy, jako współlokator. */
export const livesIn = (playerId: number, town: Town) =>
  and(
    eq(houses.town, town),
    isNull(houses.salePrice),
    or(eq(houses.ownerId, playerId), eq(houses.lodgerId, playerId)),
  )

export async function homeOf(tx: Executor, playerId: number, town: Town): Promise<House | null> {
  const [house] = await tx.select().from(houses).where(livesIn(playerId, town))
  return house ?? null
}

/** Dom postaci w mieście, w którym przebywa, zablokowany na czas akcji. */
export async function actorHome(actor: Actor): Promise<House | null> {
  const [house] = await actor.tx
    .select()
    .from(houses)
    .where(livesIn(actor.id, actor.row.location as HouseTown))
    .for('update')
  return house ?? null
}

export const requireHome = async (actor: Actor, message = 'Nie masz domu!'): Promise<House> =>
  must(await actorHome(actor), message)

export async function requireOwnHome(actor: Actor): Promise<House> {
  const house = await requireHome(actor)
  if (house.ownerId !== actor.id) fail('Tylko właściciel domu może to zrobić!')
  return house
}

export async function updateHouse(
  tx: Executor,
  house: Pick<House, 'id'>,
  patch: Partial<Omit<House, 'id'>>,
): Promise<void> {
  await tx.update(houses).set(patch).where(eq(houses.id, house.id))
}
