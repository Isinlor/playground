import { formatDecimal, formatNumber, PLACES, plural, rules } from '@orodlin/shared'
import { and, asc, desc, eq, isNull, ne } from 'drizzle-orm'
import { z } from 'zod'
import { resourcesOf } from '../../core/actor.ts'
import { equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { ownPotion, removePotion } from '../../core/inventory.ts'
import { type Item, items, players, potionCatalog, potions } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { chanceLabel, crimeWeather } from '../rogue/service.ts'
import { countArrows, sameArrows } from './arrows.ts'
import { drinkPotion, poisonItem, potionPrice } from './potions.ts'
import { REST_ENERGY, rest, restProspects } from './rest.ts'
import { ringStock } from './schema.ts'
import {
  apothecaryPrice,
  buyArrows,
  buyItem,
  buyPotion,
  buyRing,
  ITEM_SHOPS,
  RING,
  shopItem,
  shopItems,
  singleArrowPrice,
} from './shops.ts'
import { stealFromShop, theftChance, theftEnergy } from './theft.ts'
import {
  BACKPACK_GROUPS,
  type BackpackGroup,
  needsRepair,
  repairItem,
  repairWorn,
  sellAllPotions,
  sellGroup,
  sellItem,
  sellPrice,
} from './trade.ts'
import { equipItem, fillQuiver, takeOffItem } from './wear.ts'

const SHOP_TOWNS = ['altara', 'ardulith'] as const
const inShop = page.meta({ at: SHOP_TOWNS })
const buying = action.meta({ at: SHOP_TOWNS })
const jeweller = { at: 'altara' } as const

const groupKeys = Object.keys(BACKPACK_GROUPS) as [BackpackGroup, ...BackpackGroup[]]
const byId = z.object({ id: rules.id })
const gold = (amount: number) =>
  `${formatNumber(amount)} ${plural(amount, 'sztukę', 'sztuki', 'sztuk')} złota`

/** Strzały jednego rodzaju to w plecaku jedna pozycja, bez względu na liczbę kołczanów. */
function countedArrows(backpack: Item[]): Item[] {
  return backpack
    .filter(
      (item, i) => item.type !== 'arrows' || backpack.findIndex((other) => sameArrows(other, item)) === i,
    )
    .map((item) =>
      item.type === 'arrows'
        ? {
            ...item,
            amount: 1,
            durability: countArrows(backpack.filter((other) => sameArrows(other, item))),
          }
        : item,
    )
}

/** Najlepszy strzelec w królestwie, poza samym zainteresowanym. */
async function bestArcher(tx: Executor, exceptId: number): Promise<string | null> {
  const [archer] = await tx
    .select({ name: players.name })
    .from(players)
    .where(ne(players.id, exceptId))
    .orderBy(desc(players.shooting), asc(players.id))
    .limit(1)
  return archer?.name ?? null
}

export const equipmentRouter = router({
  // --- ekwipunek -----------------------------------------------------------------
  overview: page.query(async ({ ctx }) => {
    const { me, db } = ctx
    const worn = await equippedItems(db, me.id)
    const backpack = countedArrows(
      await db
        .select()
        .from(items)
        .where(and(eq(items.ownerId, me.id), eq(items.place, 'backpack')))
        .orderBy(asc(items.minLevel), asc(items.name), desc(items.durability), asc(items.id)),
    )
    const bottles = await db
      .select()
      .from(potions)
      .where(and(eq(potions.ownerId, me.id), isNull(potions.marketPrice)))
      .orderBy(asc(potions.type), asc(potions.power), asc(potions.name))
    return {
      worn: worn.sort((a, b) => a.id - b.id).map((item) => ({ ...item, damaged: needsRepair(item) })),
      repairWornCost: worn.filter(needsRepair).reduce((sum, item) => sum + item.repairCost, 0),
      backpack: groupKeys.map((group) => ({
        group,
        items: backpack
          .filter((item) => (BACKPACK_GROUPS[group] as readonly string[]).includes(item.type))
          .map((item) => ({ ...item, damaged: needsRepair(item), price: sellPrice(item) })),
      })),
      potions: await Promise.all(
        bottles.map(async (potion) => ({ ...potion, price: await potionPrice(potion.name) })),
      ),
    }
  }),

  equip: action.input(byId).mutation(async ({ ctx, input }) => done(await equipItem(ctx.actor, input.id))),
  takeOff: action.input(byId).mutation(async ({ ctx, input }) => {
    await takeOffItem(ctx.actor, input.id)
    return done('Przedmiot został zdjęty.')
  }),
  fillQuiver: action.mutation(async ({ ctx }) => {
    await fillQuiver(ctx.actor)
    return done('Uzupełniłeś kołczan.')
  }),

  sell: action.input(byId).mutation(async ({ ctx, input }) => {
    const { item, price } = await sellItem(ctx.actor, input.id)
    return done(`Sprzedałeś przedmiot [b]${item.name}[/b] za ${gold(price)}.`)
  }),
  sellGroup: action.input(z.object({ group: z.enum(groupKeys) })).mutation(async ({ ctx, input }) => {
    const price = await sellGroup(ctx.actor, input.group)
    return done(`Sprzedałeś zapasowe przedmioty za ${gold(price)}.`)
  }),
  repair: action.input(byId).mutation(async ({ ctx, input }) => {
    const item = await repairItem(ctx.actor, input.id)
    return done(`Naprawiłeś [b]${item.name}[/b] za ${gold(item.repairCost)}.`)
  }),
  repairWorn: action.mutation(async ({ ctx }) => {
    const { cost, left } = await repairWorn(ctx.actor)
    if (!left) return done(`Naprawiłeś wszystkie używane przedmioty za ${gold(cost)}.`)
    return done(`Naprawiłeś część używanych przedmiotów za ${gold(cost)}. Na resztę nie masz tyle złota.`, {
      tone: 'info',
    })
  }),

  // --- mikstury ------------------------------------------------------------------
  drink: action
    .input(z.object({ id: rules.id, amount: rules.amount.default(1) }))
    .mutation(async ({ ctx, input }) => {
      const { message, tone } = await drinkPotion(ctx.actor, input.id, input.amount)
      return done(message, { tone })
    }),
  poison: action
    .input(z.object({ potionId: z.int('Wybierz truciznę.'), itemId: z.int('Wybierz broń.') }))
    .mutation(async ({ ctx, input }) => {
      const { message, tone } = await poisonItem(ctx.actor, input.potionId, input.itemId)
      return done(message, { tone })
    }),
  sellPotion: action.input(byId).mutation(async ({ ctx, input }) => {
    const potion = await ownPotion(ctx.tx, ctx.actor.id, input.id)
    await removePotion(ctx.tx, potion)
    const price = await potionPrice(potion.name)
    await ctx.actor.earn(price)
    return done(`Sprzedałeś [b]${potion.name}[/b] za ${gold(price)}.`)
  }),
  sellAllPotions: action.mutation(async ({ ctx }) => {
    const price = await sellAllPotions(ctx.actor)
    return done(`Sprzedałeś wszystkie posiadane mikstury za ${gold(price)}.`)
  }),

  // --- bogactwa i odpoczynek --------------------------------------------------------
  riches: page.query(async ({ ctx }) => ({
    gold: ctx.me.gold,
    bank: ctx.me.bank,
    mapPieces: ctx.me.mapPieces,
    resources: await resourcesOf(ctx.db, ctx.me.id),
  })),

  restInfo: page.query(async ({ ctx }) => {
    const { missing, perRest } = restProspects(ctx.me, await equippedItems(ctx.db, ctx.me.id))
    return { missing, perRest, energyPerRest: REST_ENERGY, suggested: Math.floor(missing / perRest) }
  }),
  rest: action.input(z.object({ times: rules.amount })).mutation(async ({ ctx, input }) => {
    const { gained, energy } = await rest(ctx.actor, input.times)
    return done(
      'Postanowiłeś zregenerować magiczną energię. Po zakończonej medytacji poczułeś się trochę zmęczony. ' +
        `Odzyskałeś ${gained} ${plural(gained, 'punkt', 'punkty', 'punktów')} magii w zamian za ` +
        `${formatDecimal(energy)} energii.`,
    )
  }),

  // --- sklepy ----------------------------------------------------------------------
  shop: inShop.input(z.object({ shop: z.enum(ITEM_SHOPS) })).query(async ({ ctx, input }) => {
    const { me, db } = ctx
    const town = me.location as (typeof SHOP_TOWNS)[number]
    const thief = me.class === 'rogue'
    const equipped = thief ? await equippedItems(db, me.id) : []
    const weather = thief ? await crimeWeather(db, town) : null
    return {
      town,
      archer: input.shop === 'bows' && town === 'altara' ? await bestArcher(db, me.id) : null,
      items: (await shopItems(db, input.shop)).map((item) => ({
        ...item,
        arrowPrice: item.type === 'arrows' ? singleArrowPrice(item) : null,
        theft: weather
          ? {
              chance: chanceLabel(theftChance(me, equipped, item.minLevel, weather)),
              energy: theftEnergy(item.minLevel),
            }
          : null,
      })),
    }
  }),
  buy: buying.input(z.object({ id: rules.id, amount: rules.amount })).mutation(async ({ ctx, input }) => {
    const item = await shopItem(ctx.tx, input.id)
    if (item.type === 'arrows') fail('Strzały kupuje się na kołczany albo na sztuki.')
    const price = await buyItem(ctx.actor, item, input.amount)
    return done(`Zapłaciłeś ${gold(price)} i kupiłeś za to ${input.amount} szt. [b]${item.name}[/b].`)
  }),
  buyArrows: buying
    .input(z.object({ id: rules.id, unit: z.enum(['quiver', 'arrow']), amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const item = await shopItem(ctx.tx, input.id)
      if (item.type !== 'arrows') fail('To nie są strzały!')
      const { price, count } = await buyArrows(ctx.actor, item, input.unit, input.amount)
      return done(`Zapłaciłeś ${gold(price)} i kupiłeś za to ${count} szt. [b]${item.name}[/b].`)
    }),
  steal: buying.input(byId).mutation(async ({ ctx, input }) => {
    if (ctx.actor.row.class !== 'rogue') fail('Tylko łotrzyk potrafi okradać sklepy.')
    const { message, tone, caught } = await stealFromShop(ctx.actor, await shopItem(ctx.tx, input.id))
    return done(message, { tone, ...(caught ? { goto: PLACES.jail.path } : {}) })
  }),

  apothecary: inShop.query(async ({ ctx }) => {
    const rows = await ctx.db
      .select()
      .from(potionCatalog)
      .where(eq(potionCatalog.sold, true))
      .orderBy(asc(potionCatalog.type), asc(potionCatalog.power))
    return {
      town: ctx.me.location as (typeof SHOP_TOWNS)[number],
      potions: rows.map((potion) => ({ ...potion, price: apothecaryPrice(potion) })),
    }
  }),
  buyPotion: buying
    .input(z.object({ id: rules.id, amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { potion, price } = await buyPotion(ctx.actor, input.id, input.amount)
      return done(`Zapłaciłeś ${gold(price)} i kupiłeś za to ${input.amount} szt. [b]${potion.name}[/b].`)
    }),

  rings: page.meta(jeweller).query(async ({ ctx }) => ({
    price: RING.price,
    power: RING.power,
    rings: await ctx.db.select().from(ringStock).orderBy(asc(ringStock.name)),
  })),
  buyRing: action
    .meta(jeweller)
    .input(z.object({ name: z.string().max(60) }))
    .mutation(async ({ ctx, input }) => {
      await buyRing(ctx.actor, input.name)
      return done(`Kupiłeś [b]${input.name}[/b] za ${gold(RING.price)}.`)
    }),
})
