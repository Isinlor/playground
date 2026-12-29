import { POTION_TYPES, rules } from '@orodlin/shared'
import { and, asc, eq, getTableColumns, gte, isNotNull, isNull, lte } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { addPotion, type NewPotion, ownPotion, potionSpec, removePotion } from '../../core/inventory.ts'
import { marketInput, marketPage } from '../../core/market.ts'
import { players, potions } from '../../core/schema.ts'
import { page, router } from '../../core/trpc.ts'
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

export const potionsStall: Stall<typeof potions, NewPotion, number> = {
  table: potions,
  spec: potionSpec,
  label: ({ name, power }) => `${name} (moc: ${power})`,
  async pick(tx, actor, potionId, amount) {
    const potion = await ownPotion(tx, actor.id, potionId)
    if (amount > potion.amount) fail(NOT_ENOUGH)
    return removePotion(tx, potion, amount)
  },
  /** Do wystawionych mikstur można dolać każdą o tej samej nazwie, choćby była słabsza. */
  async take(tx, actor, { name, type, effect }, amount) {
    const [potion] = await tx
      .select()
      .from(potions)
      .where(
        and(
          eq(potions.ownerId, actor.id),
          isNull(potions.marketPrice),
          eq(potions.name, name),
          eq(potions.type, type),
          eq(potions.effect, effect),
        ),
      )
      .orderBy(asc(potions.id))
      .limit(1)
      .for('update')
    if (!potion || potion.amount < amount) fail(NOT_ENOUGH)
    await removePotion(tx, potion, amount)
  },
  async give(tx, playerId, spec, amount) {
    await addPotion(tx, { ownerId: playerId }, spec, amount)
  },
  haul: {
    size: 'spill',
    success: (loot) => `${SNEAK} leżące opodal buteleczki. To Twój szczęśliwy dzień! Kradniesz: ${loot}.`,
    notice: (loot) =>
      `Kiedy przeglądałeś swoje towary na straganie, zauważyłeś, że brakuje mikstur. Ktoś prawdopodobnie Cię okradł! Ze stoiska zniknęły mikstury: ${loot}.`,
  },
}

const SORTS = {
  newest: newestFirst(potions.id),
  name: alphabetically(potions.name),
  effect: alphabetically(potions.effect),
  power: potions.power,
  amount: potions.amount,
  price: potions.marketPrice,
  seller: alphabetically(players.name),
}
const listInput = marketInput(['newest', 'name', 'effect', 'power', 'amount', 'price', 'seller'], {
  ...sellerFilter,
  type: z.enum(POTION_TYPES).nullish(),
  name: nameFilter,
  maxPrice: rules.amount.nullish(),
  minPower: limit,
})

export const potionMarket = router({
  ...stallActions(potionsStall, rules.id),
  list: page
    .meta({ at: 'town' })
    .input(listInput)
    .query(async ({ ctx: { db, me }, input }) => {
      const query = db
        .select(getTableColumns(potions))
        .from(potions)
        .innerJoin(players, eq(players.id, potions.ownerId))
        .where(
          and(
            isNotNull(potions.marketPrice),
            input.sellerId ? eq(potions.ownerId, input.sellerId) : undefined,
            input.type ? eq(potions.type, input.type) : undefined,
            matchesName(potions.name, input.name),
            input.maxPrice ? lte(potions.marketPrice, input.maxPrice) : undefined,
            input.minPower ? gte(potions.power, input.minPower) : undefined,
          ),
        )
        .$dynamic()
      return presentOffers(db, me, await marketPage(db, query, input, SORTS, potions.id))
    }),
  sellable: page.meta({ at: 'town' }).query(async ({ ctx: { db, me } }): Promise<Sellable<number>[]> => {
    const own = await db
      .select()
      .from(potions)
      .where(and(eq(potions.ownerId, me.id), isNull(potions.marketPrice)))
      .orderBy(asc(alphabetically(potions.name)), asc(potions.power))
    return own.map((potion) => ({
      thing: potion.id,
      label: potionsStall.label(potion),
      amount: potion.amount,
    }))
  }),
})
