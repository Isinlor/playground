import { escapeBBCode, type Town, WARDROBE_CAPACITY } from '@orodlin/shared'
import { and, asc, desc, eq, sum } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addItem, ownItem, removeItem } from '../../core/inventory.ts'
import { type Item, items } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { addArrows } from '../equipment/service.ts'
import { requireHome } from './home.ts'
import type { House } from './schema.ts'

/** Domownicy dzielą szafy, ale nie rzeczy: każdy widzi tylko swoje i ma na nie osobne miejsce. */
const storedBy = (playerId: number, town: Town) =>
  and(eq(items.ownerId, playerId), eq(items.place, 'house'), eq(items.town, town))

export const storedItems = (tx: Executor, playerId: number, town: Town): Promise<Item[]> =>
  tx
    .select()
    .from(items)
    .where(storedBy(playerId, town))
    .orderBy(asc(items.type), asc(items.name), desc(items.durability), asc(items.id))

export async function storedAmount(tx: Executor, playerId: number, town: Town): Promise<number> {
  const [row] = await tx
    .select({ amount: sum(items.amount).mapWith(Number) })
    .from(items)
    .where(storedBy(playerId, town))
  return row?.amount ?? 0
}

async function requireWardrobes(actor: Actor): Promise<House> {
  const house = await requireHome(actor)
  if (!house.wardrobes) fail('Nie możesz składować przedmiotów w domu, ponieważ nie masz szaf!')
  return house
}

export async function storeItem(actor: Actor, itemId: number, amount: number): Promise<string> {
  const { wardrobes, town } = await requireWardrobes(actor)
  const item = await ownItem(actor.tx, actor.id, itemId, 'backpack')
  if (item.amount < amount) fail('Nie masz tylu przedmiotów tego typu!')
  const free = wardrobes * WARDROBE_CAPACITY - (await storedAmount(actor.tx, actor.id, town))
  if (free < amount) fail('Nie masz tyle miejsca w szafach!')
  // Przedmiot wyjęty kiedyś z szafy nie jest już wzmocniony, więc huta może go wzmocnić jeszcze raz.
  const spec = { ...(await removeItem(actor.tx, item, amount)), reinforced: false }
  await addItem(actor.tx, { ownerId: actor.id }, spec, { amount, place: 'house', town })
  return `Schowałeś [b]${amount} szt. ${escapeBBCode(item.name)}[/b] w domu.`
}

export async function takeItem(actor: Actor, itemId: number, amount: number): Promise<string> {
  const { town } = await requireWardrobes(actor)
  const item = await ownItem(actor.tx, actor.id, itemId, 'house')
  if (item.town !== town) fail('Ten przedmiot leży w domu w innym mieście!')
  if (item.amount < amount) fail('Nie masz tylu przedmiotów w szafach!')
  const spec = await removeItem(actor.tx, item, amount)
  if (item.type === 'arrows') await addArrows(actor.tx, actor.id, spec, amount * item.durability)
  else await addItem(actor.tx, { ownerId: actor.id }, spec, { amount })
  return `Wziąłeś z domu [b]${amount} szt. ${escapeBBCode(item.name)}[/b].`
}
