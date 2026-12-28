import { ITEM_TYPES, itemBonuses, rules } from '@orodlin/shared'
import { and, asc, count, desc, eq, gte, isNotNull, lte, ne, or, type SQL, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import {
  addItem,
  detached,
  itemSpec,
  type NewItem,
  ownItem,
  removeItem,
  sameItem,
} from '../../core/inventory.ts'
import { marketInput, marketPage } from '../../core/market.ts'
import { type Item, items, players } from '../../core/schema.ts'
import { page, router } from '../../core/trpc.ts'
import { addArrows, QUIVER } from '../equipment/service.ts'
import { stolenItem } from '../rogue/service.ts'
import {
  alphabetically,
  limit,
  matchesName,
  nameFilter,
  newestFirst,
  presentOffers,
  type Sellable,
  sellerFilter,
} from './listing.ts'
import { NOT_ENOUGH, type Stall, stallActions } from './stall.ts'
import { SNEAK } from './theft.ts'

const isRing = eq(items.type, 'ring')
/** Strzały sprzedaje się tylko pełnymi kołczanami, więc sztuką towaru jest wtedy cały kołczan. */
const tradeable = or(ne(items.type, 'arrows'), eq(items.durability, QUIVER))!

const describe = (spec: NewItem): string => `${spec.name} (${itemBonuses(spec as Item).join(', ')})`

/** Cechy, których handlarz nie sprawdza, gdy sprzedawca dokłada towar do wystawionej oferty. */
const UNCHECKED = ['value', 'reinforced', 'magic', 'minLevel'] as const

const itemStall = (scope?: SQL): Stall<typeof items, NewItem, number> => ({
  table: items,
  ...(scope ? { scope } : {}),
  displayed: { place: 'market' },
  spec: itemSpec,
  same: sameItem,
  detached,
  label: ({ name }) => name,
  detail: describe,
  restocked: ({ type }, amount) => (type === 'arrows' ? 1 : amount),
  async pick(tx, actor, itemId, amount) {
    const item = await ownItem(tx, actor.id, itemId)
    if (item.place !== 'backpack') fail('Sprzedawać można jedynie sprzęt z plecaka!')
    if (item.type === 'arrows' && item.durability !== QUIVER) {
      fail(`Strzały sprzedaje się tylko pełnymi kołczanami, po ${QUIVER} sztuk.`)
    }
    if (amount > item.amount) fail(NOT_ENOUGH)
    const spec = await removeItem(tx, item, amount)
    // Wystawiony przedmiot traci swoją wartość: po powrocie z targu kupiec płaci za niego grosze.
    return { ...(amount < item.amount ? detached(spec) : spec), value: 1 }
  },
  async take(tx, actor, spec, amount) {
    const inBackpack = await tx
      .select()
      .from(items)
      .where(and(eq(items.ownerId, actor.id), eq(items.place, 'backpack'), eq(items.name, spec.name)))
      .orderBy(asc(items.id))
      .for('update')
    const stack = inBackpack.find((item) => sameItem(item, spec, UNCHECKED))
    if (!stack || stack.amount < amount) fail(NOT_ENOUGH)
    await removeItem(tx, stack, amount)
  },
  async give(tx, playerId, spec, amount) {
    if (spec.type === 'arrows') await addArrows(tx, playerId, spec, amount * QUIVER)
    else await addItem(tx, { ownerId: playerId }, spec, { amount })
  },
  haul: {
    size: 'one',
    disguise: stolenItem,
    success: (loot) =>
      `${SNEAK} leżącą z brzegu rzecz. Kradniesz: ${loot}. Opuszczasz miejsce kradzieży z myślą, by jak najszybciej spieniężyć towar!`,
    notice: (loot) =>
      `Kiedy przeglądałeś swoje towary na straganie, zauważyłeś, że brakuje jednej rzeczy. Ktoś prawdopodobnie Cię okradł! Ze stoiska ukradziono: ${loot}.`,
  },
})

const SORTS = {
  newest: newestFirst(items.id),
  name: alphabetically(items.name),
  minLevel: items.minLevel,
  power: items.power,
  durability: sql`(${items.maxDurability}, ${items.durability})`,
  speedBonus: items.speedBonus,
  agility: sql`-${items.agilityPenalty}`,
  amount: items.amount,
  price: items.marketPrice,
  seller: alphabetically(players.name),
}
const listInput = marketInput(
  ['newest', 'name', 'minLevel', 'power', 'durability', 'speedBonus', 'agility', 'amount', 'price', 'seller'],
  {
    ...sellerFilter,
    type: z.enum(ITEM_TYPES).nullish(),
    name: nameFilter,
    minLevel: limit,
    maxLevel: limit,
    maxPrice: rules.amount.nullish(),
    minPower: limit,
    minSpeed: limit,
    minAgility: limit,
    minDurability: limit,
  },
)
type Filters = z.output<typeof listInput>

const matching = (input: Filters): (SQL | undefined)[] => [
  input.sellerId ? eq(items.ownerId, input.sellerId) : undefined,
  input.type ? eq(items.type, input.type) : undefined,
  matchesName(items.name, input.name),
  input.minLevel ? gte(items.minLevel, input.minLevel) : undefined,
  input.maxLevel ? lte(items.minLevel, input.maxLevel) : undefined,
  input.maxPrice ? lte(items.marketPrice, input.maxPrice) : undefined,
  input.minPower ? gte(items.power, input.minPower) : undefined,
  input.minSpeed ? gte(items.speedBonus, input.minSpeed) : undefined,
  // Ujemna kara to premia do zręczności.
  input.minAgility ? lte(items.agilityPenalty, -input.minAgility) : undefined,
  input.minDurability ? gte(items.maxDurability, input.minDurability) : undefined,
]

/** Kolumny widoczne dla kupujących; reszta (np. wartość u kupca) to sprawa właściciela. */
const visible = {
  id: items.id,
  ownerId: items.ownerId,
  name: items.name,
  type: items.type,
  minLevel: items.minLevel,
  power: items.power,
  agilityPenalty: items.agilityPenalty,
  speedBonus: items.speedBonus,
  durability: items.durability,
  maxDurability: items.maxDurability,
  twoHanded: items.twoHanded,
  magic: items.magic,
  reinforced: items.reinforced,
  poison: items.poison,
  poisonKind: items.poisonKind,
  amount: items.amount,
  marketPrice: items.marketPrice,
}

const listings = (scope?: SQL) => ({
  list: page
    .meta({ at: 'town' })
    .input(listInput)
    .query(async ({ ctx: { db, me }, input }) => {
      const query = db
        .select(visible)
        .from(items)
        .innerJoin(players, eq(players.id, items.ownerId))
        .where(and(isNotNull(items.marketPrice), scope, ...matching(input)))
        .$dynamic()
      return presentOffers(db, me, await marketPage(db, query, input, SORTS, items.id))
    }),
  sellable: page.meta({ at: 'town' }).query(async ({ ctx: { db, me } }): Promise<Sellable<number>[]> => {
    const own = await db
      .select()
      .from(items)
      .where(and(eq(items.ownerId, me.id), eq(items.place, 'backpack'), scope, tradeable))
      .orderBy(asc(alphabetically(items.name)), desc(items.power), asc(items.id))
    return own.map((item) => ({ thing: item.id, label: describe(item), amount: item.amount }))
  }),
})

export const itemsStall = itemStall()
export const itemMarket = router({ ...stallActions(itemsStall, rules.id), ...listings() })

export const ringsStall = itemStall(isRing)
export const ringMarket = router({
  ...stallActions(ringsStall, rules.id),
  ...listings(isRing),
  /** Spis wszystkich ofert pogrupowanych według nazwy. */
  summary: page.meta({ at: 'town' }).query(({ ctx: { db } }) =>
    db
      .select({ name: items.name, offers: count(), rings: sql<number>`sum(${items.amount})::float8` })
      .from(items)
      .where(and(isRing, isNotNull(items.marketPrice)))
      .groupBy(items.name)
      .orderBy(asc(alphabetically(items.name))),
  ),
})
