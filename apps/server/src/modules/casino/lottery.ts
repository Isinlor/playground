import { plural, rules } from '@orodlin/shared'
import { and, asc, desc, eq, isNotNull, max } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { DEAD_SOUL, playerRefs } from '../../core/player-ref.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { markVisited } from '../../core/visits.ts'
import { lotteries, lotteryCoupons, lotteryPrizes } from './schema.ts'
import { couponStats, openLottery } from './service.ts'

const MAX_COUPONS = 5
const GAME_HOUSES = ['altara', 'ardulith'] as const

export const lotteryRouter = router({
  overview: page.meta({ at: GAME_HOUSES, alive: true }).query(async ({ ctx }) => {
    const { db, me } = ctx
    const [open] = await openLottery(db)
    const lottery = open!
    const { sold } = await couponStats(db, lottery.id)
    const mine = await db
      .select({ number: lotteryCoupons.number })
      .from(lotteryCoupons)
      .where(and(eq(lotteryCoupons.lotteryId, lottery.id), eq(lotteryCoupons.playerId, me.id)))
      .orderBy(asc(lotteryCoupons.number))
    const [previous] = await db
      .select()
      .from(lotteries)
      .where(isNotNull(lotteries.drawnAt))
      .orderBy(desc(lotteries.id))
      .limit(1)
    const prizes = previous
      ? await db
          .select()
          .from(lotteryPrizes)
          .where(eq(lotteryPrizes.lotteryId, previous.id))
          .orderBy(asc(lotteryPrizes.draw))
      : []
    const winners = await playerRefs(
      db,
      prizes.map((prize) => prize.winnerId),
    )
    const [highest] = await db
      .select({ gold: max(lotteryPrizes.gold) })
      .from(lotteryPrizes)
      .where(eq(lotteryPrizes.claimed, true))
    return {
      ticketPrice: lottery.ticketPrice,
      carriedOver: lottery.carriedOver,
      pool: lottery.carriedOver + sold * lottery.ticketPrice,
      resetsLeft: lottery.resetsLeft,
      sold,
      mine: mine.map((coupon) => coupon.number),
      canBuy: MAX_COUPONS - mine.length,
      maxCoupons: MAX_COUPONS,
      highestWin: highest?.gold ?? 0,
      previous: previous
        ? {
            pool: previous.pool!,
            prizes: prizes.map(({ draw, number, gold, claimed, winnerId }) => ({
              draw,
              number,
              gold,
              winner: claimed ? (winnerId && winners.get(winnerId)) || DEAD_SOUL : null,
            })),
          }
        : null,
    }
  }),

  /** Gracz obejrzał tablicę loterii: znika znacznik „nowe” przy Szulerni. */
  visit: action.meta({ at: GAME_HOUSES, alive: true }).mutation(async ({ ctx }) => {
    await markVisited(ctx.tx, ctx.actor.id, 'lottery')
    return done('Obejrzałeś tablicę Wielkiej Loterii.', { tone: 'info' })
  }),

  buy: action
    .meta({ at: GAME_HOUSES, alive: true })
    .input(z.object({ amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      // Blokada losowania: numery losów są kolejne i niepowtarzalne.
      const [lottery] = await openLottery(tx).for('update')
      const { highest } = await couponStats(tx, lottery!.id)
      const mine = await tx
        .select({ number: lotteryCoupons.number })
        .from(lotteryCoupons)
        .where(and(eq(lotteryCoupons.lotteryId, lottery!.id), eq(lotteryCoupons.playerId, actor.id)))
      if (mine.length + input.amount > MAX_COUPONS) {
        fail(`Nie możesz wykupić tylu losów. W sumie możesz mieć ich najwyżej ${MAX_COUPONS}.`)
      }
      await actor.pay(
        input.amount * lottery!.ticketPrice,
        'Nie masz przy sobie wystarczającej ilości pieniędzy.',
      )
      const numbers = Array.from({ length: input.amount }, (_, index) => highest + index + 1)
      await tx
        .insert(lotteryCoupons)
        .values(numbers.map((number) => ({ lotteryId: lottery!.id, number, playerId: actor.id })))
      return done(
        `${plural(input.amount, 'Kupiłeś los o numerze', 'Kupiłeś losy o numerach', 'Kupiłeś losy o numerach')}: ${numbers.join(', ')}.`,
      )
    }),
})
