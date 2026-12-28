import { and, asc, eq, gte, inArray, isNull, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { addItem, addPotion, type NewItem } from '../../core/inventory.ts'
import { itemCatalog, potionCatalog, potions } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { addArrows, QUIVER } from './arrows.ts'
import { ringStock } from './schema.ts'

/** Sklepy z ekwipunkiem na Pchlim Targu. */
export const ITEM_SHOPS = ['weapons', 'armor', 'bows'] as const
export type ItemShop = (typeof ITEM_SHOPS)[number]
export type CatalogItem = typeof itemCatalog.$inferSelect

/** Nowy przedmiot od razu traci ćwierć wartości. */
const RESALE = 0.75
export const RING = { price: 500, value: 50, power: 1, minLevel: 1, maxStock: 28 }
const POTION_PRICE = { mana: 3, other: 6 }

export const shopItems = (tx: Executor, shop: ItemShop): Promise<CatalogItem[]> =>
  tx.select().from(itemCatalog).where(eq(itemCatalog.shop, shop)).orderBy(asc(itemCatalog.id))

export async function shopItem(tx: Executor, id: number): Promise<CatalogItem> {
  const [item] = await tx
    .select()
    .from(itemCatalog)
    .where(and(eq(itemCatalog.id, id), inArray(itemCatalog.shop, [...ITEM_SHOPS])))
  return must(item, 'Nie ma takiego przedmiotu w sklepie.')
}

/** Kopia przedmiotu ze sklepu o podanej wartości odsprzedaży. */
export const fromCatalog = ({ id: _id, shop: _shop, ...stats }: CatalogItem, value: number): NewItem => ({
  ...stats,
  value,
  reinforced: false,
  poison: 0,
  poisonKind: null,
})
const resaleValue = (item: CatalogItem) => Math.ceil(item.value * RESALE)

const NO_MONEY = 'Nie stać Cię na to!'

export async function buyItem(actor: Actor, item: CatalogItem, amount: number): Promise<number> {
  const price = item.value * amount
  await actor.pay(price, NO_MONEY)
  await addItem(actor.tx, { ownerId: actor.id }, fromCatalog(item, resaleValue(item)), { amount })
  return price
}

export const singleArrowPrice = (item: CatalogItem): number => Math.ceil(item.value / QUIVER)

/** Strzały kupuje się na kołczany albo, drożej, na sztuki. */
export async function buyArrows(
  actor: Actor,
  item: CatalogItem,
  unit: 'quiver' | 'arrow',
  amount: number,
): Promise<{ price: number; count: number }> {
  const count = unit === 'quiver' ? amount * QUIVER : amount
  const price = amount * (unit === 'quiver' ? item.value : singleArrowPrice(item))
  await actor.pay(price, NO_MONEY)
  await addArrows(actor.tx, actor.id, fromCatalog(item, resaleValue(item)), count)
  return { price, count }
}

export const apothecaryPrice = (potion: { type: string; power: number }): number =>
  potion.power * (potion.type === 'mana' ? POTION_PRICE.mana : POTION_PRICE.other)

export async function buyPotion(actor: Actor, id: number, amount: number) {
  const { tx } = actor
  const [potion] = await tx
    .select()
    .from(potionCatalog)
    .where(and(eq(potionCatalog.id, id), potionCatalog.sold))
    .for('update')
  if (!potion) return fail('Nie ma takiej mikstury.')
  if (potion.stock < amount) fail('Nie ma tyle mikstur w sklepie!')
  const price = apothecaryPrice(potion) * amount
  await actor.pay(price, 'Nie stać Cię na tyle mikstur!')
  await tx
    .update(potionCatalog)
    .set({ stock: potion.stock - amount })
    .where(eq(potionCatalog.id, id))
  // Aptekarz dolewa do flakonu o tej samej nazwie, więc kupiona mikstura przejmuje jego moc.
  const [flask] = await tx
    .select()
    .from(potions)
    .where(and(eq(potions.ownerId, actor.id), eq(potions.name, potion.name), isNull(potions.marketPrice)))
    .orderBy(asc(potions.id))
    .limit(1)
  await addPotion(tx, { ownerId: actor.id }, flask ?? potion, amount)
  return { potion, price }
}

export async function buyRing(actor: Actor, name: string): Promise<void> {
  const { tx } = actor
  await actor.pay(RING.price, 'Nie masz tylu pieniędzy przy sobie.')
  const [ring] = await tx
    .update(ringStock)
    .set({ amount: sql`${ringStock.amount} - 1` })
    .where(and(eq(ringStock.name, name), gte(ringStock.amount, 1)))
    .returning()
  if (!ring) fail('Niestety nie ma tego pierścienia na składzie.')
  await addItem(
    tx,
    { ownerId: actor.id },
    { name, type: 'ring', power: RING.power, minLevel: RING.minLevel, value: RING.value },
  )
}
