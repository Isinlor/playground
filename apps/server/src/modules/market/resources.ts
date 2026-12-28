import { HERBS_AND_SEEDS, MINERALS, RESOURCE_LABELS, type Resource } from '@orodlin/shared'
import { and, eq, getTableColumns, inArray } from 'drizzle-orm'
import { z } from 'zod'
import { giveResource, resourcesOf } from '../../core/actor.ts'
import { marketInput, marketPage } from '../../core/market.ts'
import { players } from '../../core/schema.ts'
import { page, router } from '../../core/trpc.ts'
import type { OffenceKind } from '../rogue/service.ts'
import {
  alphabetically,
  byLabel,
  newestFirst,
  presentOffers,
  type Sellable,
  sellerFilter,
} from './listing.ts'
import { resourceOffers } from './schema.ts'
import { NOT_ENOUGH, type Stall, stallActions } from './stall.ts'
import { SNEAK } from './theft.ts'

type Goods = { resource: Resource }

/** Kram z workami: minerały albo zioła i nasiona. */
const resourceStall = <R extends Resource>(
  resources: readonly R[],
  offence?: OffenceKind,
): Stall<typeof resourceOffers, Goods, R> => ({
  table: resourceOffers,
  scope: inArray(resourceOffers.resource, resources),
  spec: ({ resource }) => ({ resource }),
  label: ({ resource }) => RESOURCE_LABELS[resource],
  async pick(_tx, actor, resource, amount) {
    await actor.take(resource, amount, NOT_ENOUGH)
    return { resource }
  },
  take: (_tx, actor, { resource }, amount) => actor.take(resource, amount, NOT_ENOUGH),
  give: (tx, playerId, { resource }, amount) => giveResource(tx, playerId, resource, amount),
  haul: {
    size: 'share',
    offence,
    success: (loot) => `${SNEAK} leżący opodal worek. To Twój szczęśliwy dzień! Kradniesz: ${loot}.`,
    notice: (loot) =>
      `Kiedy przeglądałeś swoje towary na straganie, zauważyłeś, że brakuje jednego worka. Ktoś prawdopodobnie Cię okradł! Ze stoiska zniknął worek: ${loot}.`,
  },
})

const SORTS = {
  newest: newestFirst(resourceOffers.id),
  name: byLabel(resourceOffers.resource, RESOURCE_LABELS),
  amount: resourceOffers.amount,
  price: resourceOffers.marketPrice,
  seller: alphabetically(players.name),
}

function resourceMarket<const R extends Resource>(resources: readonly [R, ...R[]], offence?: OffenceKind) {
  const stall = resourceStall(resources, offence)
  const listInput = marketInput(['newest', 'name', 'amount', 'price', 'seller'], {
    ...sellerFilter,
    resource: z.enum(resources).nullish(),
  })
  const market = router({
    ...stallActions(stall, z.enum(resources)),
    list: page
      .meta({ at: 'town' })
      .input(listInput)
      .query(async ({ ctx: { db, me }, input }) => {
        const query = db
          .select(getTableColumns(resourceOffers))
          .from(resourceOffers)
          .innerJoin(players, eq(players.id, resourceOffers.ownerId))
          .where(
            and(
              stall.scope,
              input.sellerId ? eq(resourceOffers.ownerId, input.sellerId) : undefined,
              input.resource ? eq(resourceOffers.resource, input.resource as Resource) : undefined,
            ),
          )
          .$dynamic()
        return presentOffers(db, me, await marketPage(db, query, input, SORTS, resourceOffers.id))
      }),
    sellable: page.meta({ at: 'town' }).query(async ({ ctx: { db, me } }): Promise<Sellable<R>[]> => {
      const owned = await resourcesOf(db, me.id)
      return resources
        .filter((resource) => owned[resource] > 0)
        .map((resource) => ({ thing: resource, label: RESOURCE_LABELS[resource], amount: owned[resource] }))
    }),
  })
  return { stall, market }
}

export const { stall: mineralsStall, market: mineralMarket } = resourceMarket(MINERALS)
/** Okradziony zielarz ma się potem na baczności przed kieszonkowcami i włamywaczami, a nie przy swoim kramie. */
export const { stall: herbsStall, market: herbMarket } = resourceMarket(HERBS_AND_SEEDS, 'player_theft')
