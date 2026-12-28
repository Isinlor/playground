import type { ItemType } from '@orodlin/shared'
import { and, eq, inArray, isNull } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem, ownItem, removeItem } from '../../core/inventory.ts'
import { type Item, items, potions } from '../../core/schema.ts'
import { addArrows, countArrows, QUIVER, spareArrows } from './arrows.ts'
import { potionPrice } from './potions.ts'

/** Przedmioty sprzedawane razem jednym przyciskiem. */
export const BACKPACK_GROUPS = {
  weapons: ['weapon', 'bow'],
  arrows: ['arrows'],
  helmets: ['helmet'],
  armors: ['armor'],
  shields: ['shield'],
  legs: ['legs'],
  staffs: ['staff'],
  capes: ['cape'],
  rings: ['ring'],
} as const satisfies Record<string, readonly ItemType[]>
export type BackpackGroup = keyof typeof BACKPACK_GROUPS

const UNREPAIRABLE: readonly ItemType[] = ['arrows', 'staff', 'cape', 'ring']
export const needsRepair = (item: Item): boolean =>
  item.durability < item.maxDurability && !UNREPAIRABLE.includes(item.type)

type Priced = Pick<Item, 'type' | 'value' | 'amount' | 'durability'>
/** Cena skupu kilku stosów naraz. Strzały wycenia się na sztuki. */
const groupPrice = (stacks: readonly Priced[]): number =>
  Math.ceil(
    stacks.reduce(
      (sum, item) =>
        sum + (item.type === 'arrows' ? (item.amount * item.durability) / QUIVER : item.amount) * item.value,
      0,
    ),
  )
/** Cena skupu jednego stosu; za byle co kupiec daje jedną sztukę złota. */
export const sellPrice = (item: Priced): number => Math.max(1, groupPrice([item]))

/** Sprzedaje cały stos, a ze strzał wszystkie tego samego rodzaju. */
export async function sellItem(actor: Actor, itemId: number): Promise<{ item: Item; price: number }> {
  const { tx, id } = actor
  const item = await ownItem(tx, id, itemId)
  if (item.place !== 'backpack') fail('Sprzedawać można jedynie sprzęt z plecaka!')
  let { amount, durability } = item
  if (item.type === 'arrows') {
    amount = 1
    durability = countArrows(await spareArrows(tx, id, item))
    await addArrows(tx, id, item, -durability)
  } else await removeItem(tx, item, amount)
  const price = sellPrice({ ...item, amount, durability })
  await actor.earn(price)
  return { item, price }
}

/** Sprzedaje zapasowe przedmioty danego rodzaju; uszkodzone zostają w plecaku. */
export async function sellGroup(actor: Actor, group: BackpackGroup): Promise<number> {
  const { tx, id } = actor
  const rows = await tx
    .select()
    .from(items)
    .where(
      and(
        eq(items.ownerId, id),
        eq(items.place, 'backpack'),
        inArray(items.type, [...BACKPACK_GROUPS[group]]),
      ),
    )
    .for('update')
  const sold = rows.filter((item) => item.type === 'arrows' || item.durability === item.maxDurability)
  if (!sold.length) fail('Nie masz w plecaku nieuszkodzonych przedmiotów tego rodzaju.')
  await tx.delete(items).where(
    inArray(
      items.id,
      sold.map((item) => item.id),
    ),
  )
  const price = groupPrice(sold)
  await actor.earn(price)
  return price
}

/** Naprawia jedną sztukę: założoną na miejscu, zapasową przekłada do stosu sprawnych. */
export async function repairItem(actor: Actor, itemId: number): Promise<Item> {
  const { tx, id } = actor
  const item = await ownItem(tx, id, itemId)
  if (item.place !== 'equipped' && item.place !== 'backpack') {
    fail('Naprawiać można tylko przedmioty, które masz przy sobie.')
  }
  if (UNREPAIRABLE.includes(item.type)) fail('Strzał, różdżek, szat i pierścieni nie naprawiamy.')
  if (!needsRepair(item)) fail('Ten przedmiot nie wymaga naprawy.')
  await actor.pay(item.repairCost)
  if (item.place === 'equipped') {
    await tx.update(items).set({ durability: item.maxDurability }).where(eq(items.id, item.id))
    return item
  }
  const spec = { ...(await removeItem(tx, item)), durability: item.maxDurability, reinforced: false }
  // Naprawiona sztuka dołącza do sprawnych, a jeśli ich nie ma, przestaje być wzmocniona.
  await addItem(tx, { ownerId: id }, spec, {
    ignoring: ['reinforced'],
    fits: (stack) => stack.repairCost === item.repairCost,
  })
  return item
}

/** Naprawia po kolei wszystko, co gracz ma na sobie, dopóki starcza mu złota. */
export async function repairWorn(actor: Actor): Promise<{ cost: number; left: number }> {
  const damaged = (await equippedItems(actor.tx, actor.id)).filter(needsRepair).sort((a, b) => a.id - b.id)
  if (!damaged.length) fail('Żaden z używanych przedmiotów nie wymaga naprawy.')
  let cost = 0
  let repaired = 0
  for (const item of damaged) {
    if (item.repairCost > actor.row.gold) break
    await actor.pay(item.repairCost)
    await actor.tx.update(items).set({ durability: item.maxDurability }).where(eq(items.id, item.id))
    cost += item.repairCost
    repaired++
  }
  if (!repaired) fail('Nie masz tyle złota.')
  return { cost, left: damaged.length - repaired }
}

/** Sprzedaje wszystkie mikstury. Zwraca zapłatę. */
export async function sellAllPotions(actor: Actor): Promise<number> {
  const rows = await actor.tx
    .delete(potions)
    .where(and(eq(potions.ownerId, actor.id), isNull(potions.marketPrice)))
    .returning()
  if (!rows.length) fail('Nie masz żadnych mikstur.')
  let price = 0
  for (const potion of rows) price += (await potionPrice(potion.name)) * potion.amount
  await actor.earn(price)
  return price
}
