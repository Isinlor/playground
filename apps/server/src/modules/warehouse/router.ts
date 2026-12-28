import { RESOURCES, rules, type Town } from '@orodlin/shared'
import { z } from 'zod'
import { resourcesOf } from '../../core/actor.ts'
import { getSetting } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { GOODS, goldPrices } from './prices.ts'
import { buyFromWarehouse, historyOf, sellToWarehouse, today } from './trade.ts'

const WAREHOUSE_TOWNS = ['altara', 'ardulith'] as const satisfies readonly Town[]
const warehousePage = page.meta({ at: WAREHOUSE_TOWNS })
const warehouseAction = action.meta({ at: WAREHOUSE_TOWNS })

const resource = z.enum(RESOURCES, 'Magazyn nie handluje tym towarem.')
const trade = z.object({ resource, amount: rules.amount })

export const warehouseRouter = router({
  overview: warehousePage.query(async ({ ctx: { db, me } }) => {
    const goods = new Map((await today(db)).map((good) => [good.resource, good]))
    const owned = await resourcesOf(db, me.id)
    return {
      town: me.location as (typeof WAREHOUSE_TOWNS)[number],
      caravan: await getSetting(db, 'caravan'),
      goods: GOODS.map((entry) => {
        const { price, stock } = goods.get(entry.resource)!
        return { resource: entry.resource, ...goldPrices(price), stock, owned: owned[entry.resource] }
      }),
    }
  }),
  good: warehousePage.input(z.object({ resource })).query(async ({ ctx: { db, me }, input }) => {
    const history = await historyOf(db, input.resource)
    const latest = history[0]!
    const price = goldPrices(latest.price)
    const owned = (await resourcesOf(db, me.id))[input.resource]
    return {
      ...price,
      stock: latest.stock,
      owned,
      affordable: Math.min(latest.stock, Math.floor(me.gold / price.buy)),
      /** Od najdawniejszego dnia do dzisiaj. */
      history: history
        .map(({ day, sold, bought, stock, price }) => ({
          daysAgo: latest.day - day,
          sold,
          bought,
          stock,
          price,
        }))
        .reverse(),
    }
  }),
  sell: warehouseAction
    .input(trade)
    .mutation(async ({ ctx, input }) => done(await sellToWarehouse(ctx.actor, input.resource, input.amount))),
  buy: warehouseAction
    .input(trade)
    .mutation(async ({ ctx, input }) =>
      done(await buyFromWarehouse(ctx.actor, input.resource, input.amount)),
    ),
})
