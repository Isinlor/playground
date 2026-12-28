import {
  formatNumber,
  HERBS_AND_SEEDS,
  MINERALS,
  playerTag,
  RESOURCE_LABELS,
  rules,
  type TribePermission,
} from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { z } from 'zod'
import { giveGold, giveResource, resourcesOf } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { players } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { buildingAction, buildingPage } from './access.ts'
import { notifyTribe } from './service.ts'
import { giveToTribe, type TribeGoods, takeFromTribe, tribeStock } from './stock.ts'

/** Odbiorcą klanowych dóbr może być każdy gracz, także spoza klanu. */
export async function anyPlayer(tx: Executor, playerId: number): Promise<{ id: number; name: string }> {
  const [player] = await tx
    .select({ id: players.id, name: players.name })
    .from(players)
    .where(eq(players.id, playerId))
  return must(player, 'Nie ma takiego gracza!')
}

const inWords = (goods: TribeGoods, amount: number): string =>
  goods === 'gold'
    ? `${formatNumber(amount)} sztuk złota`
    : `${RESOURCE_LABELS[goods]}, ${formatNumber(amount)} szt.`

const givePlayer = (tx: Tx, playerId: number, goods: TribeGoods, amount: number) =>
  goods === 'gold' ? giveGold(tx, playerId, amount, 'gold') : giveResource(tx, playerId, goods, amount)

interface StoreOptions<G extends TribeGoods> {
  building: 'treasury' | 'warehouse' | 'herbarium'
  /** Uprawnienie do wypłat; jego posiadacze dostają też powiadomienia o wpłatach. */
  permission: TribePermission
  goods: readonly [G, ...G[]]
  into: string
  from: string
}

/** Skarbiec, magazyn i zielnik różnią się tylko tym, co przechowują i kto może wypłacać. */
function storeRouter<G extends TribeGoods>({ building, permission, goods, into, from }: StoreOptions<G>) {
  const transfer = { goods: z.enum(goods), amount: rules.amount }
  const pick = (all: Record<TribeGoods, number>) => goods.map((key) => ({ goods: key, amount: all[key] }))

  return router({
    overview: buildingPage(building).query(async ({ ctx }) => ({
      canWithdraw: ctx.membership.can(permission),
      stock: pick(await tribeStock(ctx.db, ctx.membership.tribeId)),
      mine: pick({ gold: ctx.me.gold, ...(await resourcesOf(ctx.db, ctx.me.id)) }),
    })),

    /** Wpłacać może każdy klanowicz. */
    donate: buildingAction(building)
      .input(z.object(transfer))
      .mutation(async ({ ctx, input }) => {
        const { actor, tx, membership } = ctx
        const kind = input.goods as TribeGoods
        if (kind === 'gold') await actor.pay(input.amount)
        else await actor.take(kind, input.amount)
        await giveToTribe(tx, membership.tribeId, kind, input.amount)
        const what = inWords(kind, input.amount)
        await notifyTribe(
          tx,
          membership.tribeId,
          permission,
          `Gracz ${playerTag(actor)} dodał do ${into}: ${what}.`,
        )
        return done(`Dodałeś do ${into}: ${what}.`)
      }),

    withdraw: buildingAction(building)
      .input(z.object({ ...transfer, playerId: rules.id }))
      .mutation(async ({ ctx, input }) => {
        const { actor, tx, membership } = ctx
        membership.require(permission)
        const kind = input.goods as TribeGoods
        const to = await anyPlayer(tx, input.playerId)
        if (!(await takeFromTribe(tx, membership.tribeId, kind, input.amount))) {
          fail(kind === 'gold' ? 'Klan nie ma tyle złota.' : 'Klan nie ma tyle tego surowca.')
        }
        await givePlayer(tx, to.id, kind, input.amount)
        const what = inWords(kind, input.amount)
        await notifyTribe(
          tx,
          membership.tribeId,
          permission,
          `Gracz ${playerTag(actor)} przekazał ${from} graczowi ${playerTag(to)}: ${what}.`,
        )
        await addLog(
          tx,
          to.id,
          `Gracz ${playerTag(actor)} przekazał ci z klanowych zasobów: ${what}.`,
          'tribe',
        )
        return done(`Przekazałeś graczowi ${playerTag(to)}: ${what}.`)
      }),
  })
}

export const treasuryRouter = storeRouter({
  building: 'treasury',
  permission: 'goldWithdraw',
  goods: ['gold'],
  into: 'skarbca klanowego',
  from: 'ze skarbca',
})
export const warehouseRouter = storeRouter({
  building: 'warehouse',
  permission: 'resourceWithdraw',
  goods: MINERALS as unknown as [TribeGoods, ...TribeGoods[]],
  into: 'magazynu klanowego',
  from: 'z magazynu',
})
export const herbariumRouter = storeRouter({
  building: 'herbarium',
  permission: 'herbsWithdraw',
  goods: HERBS_AND_SEEDS as unknown as [TribeGoods, ...TribeGoods[]],
  into: 'zielnika klanowego',
  from: 'z zielnika',
})
