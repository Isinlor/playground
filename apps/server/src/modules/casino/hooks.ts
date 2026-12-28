import { formatNumber } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { giveGold } from '../../core/actor.ts'
import type { ModuleHooks } from '../../core/hooks.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { bumpSetting, getSetting, setSetting } from '../../core/settings.ts'
import { markNew } from '../../core/visits.ts'
import type { Tx } from '../../db/client.ts'
import {
  blackjackGames,
  blackjackStats,
  casinoRecords,
  lotteries,
  lotteryCoupons,
  lotteryPrizes,
} from './schema.ts'
import { couponStats, openLottery } from './service.ts'

const BLACKJACK_BANK = 10_000
/** Dochód krupiera przy każdym resecie, mnożony przez numer dnia ery. */
const BANK_INCOME_PER_DAY = 1000

const RESETS_BETWEEN_DRAWS = 77
const FIRST_LOTTERY = { ticketPrice: 500, resetsLeft: RESETS_BETWEEN_DRAWS }
/** O tyle resetów odsuwa się losowanie, gdy sprzedano za mało losów. */
const POSTPONEMENT = 10
const REMINDER_AT = 10
/** Części puli, w procentach: pierwsze miejsce, drugie i dwa trzecie. */
const PRIZE_PERCENTS = [50, 30, 10, 10]
/** Losuje się spośród numerów o jedną dziesiątą szerszych niż sprzedane, więc część wygranych przepada. */
const NUMBER_POOL_PERCENT = 110

const percentOf = (value: number, percent: number) => Math.ceil((value * percent) / 100)
const nextTicketPrice = (price: number) => Math.round((price * 6) / 5 / 100) * 100

function drawNumbers(highest: number): number[] {
  const drawn = new Set<number>()
  while (drawn.size < PRIZE_PERCENTS.length) drawn.add(rng.int(1, percentOf(highest, NUMBER_POOL_PERCENT)))
  return [...drawn]
}

type Lottery = typeof lotteries.$inferSelect
async function drawLottery(tx: Tx, lottery: Lottery, sold: number, highest: number): Promise<void> {
  const pool = lottery.carriedOver + sold * lottery.ticketPrice
  let carriedOver = 0
  for (const [index, number] of drawNumbers(highest).entries()) {
    const gold = percentOf(pool, PRIZE_PERCENTS[index]!)
    const [coupon] = await tx
      .select({ playerId: lotteryCoupons.playerId })
      .from(lotteryCoupons)
      .where(and(eq(lotteryCoupons.lotteryId, lottery.id), eq(lotteryCoupons.number, number)))
    await tx.insert(lotteryPrizes).values({
      lotteryId: lottery.id,
      draw: index + 1,
      number,
      gold,
      claimed: coupon !== undefined,
      winnerId: coupon?.playerId ?? null,
    })
    if (!coupon) {
      carriedOver += gold
      continue
    }
    await giveGold(tx, coupon.playerId, gold)
    await addLog(
      tx,
      coupon.playerId,
      `Właśnie miało miejsce losowanie Wielkiej Loterii. Traf chciał, że jesteś posiadaczem jednego ze zwycięskich kuponów (numer kuponu: ${number}). Do Twojego banku dostarczona została kwota [b]${formatNumber(gold)}[/b] sztuk złota.`,
      'bank',
    )
  }
  await tx.delete(lotteryCoupons).where(eq(lotteryCoupons.lotteryId, lottery.id))
  await tx
    .update(lotteries)
    .set({ pool, drawnAt: new Date(), resetsLeft: 0 })
    .where(eq(lotteries.id, lottery.id))
  await tx.insert(lotteries).values({
    ticketPrice: nextTicketPrice(lottery.ticketPrice),
    carriedOver,
    resetsLeft: RESETS_BETWEEN_DRAWS,
  })
}

async function advanceLottery(tx: Tx): Promise<void> {
  const [open] = await openLottery(tx).for('update')
  const lottery = open!
  let resetsLeft = lottery.resetsLeft - 1
  if (resetsLeft <= 0) {
    const { sold, highest } = await couponStats(tx, lottery.id)
    if (sold >= PRIZE_PERCENTS.length) return drawLottery(tx, lottery, sold, highest)
    resetsLeft = POSTPONEMENT
  }
  await tx.update(lotteries).set({ resetsLeft }).where(eq(lotteries.id, lottery.id))
  if (resetsLeft === REMINDER_AT) await markNew(tx, 'lottery')
}

async function openCasino(tx: Tx): Promise<void> {
  await tx.insert(lotteries).values(FIRST_LOTTERY)
  await setSetting(tx, 'blackjackBank', BLACKJACK_BANK)
}

export const hooks: ModuleHooks = {
  seed: openCasino,
  async every(tx) {
    await advanceLottery(tx)
    await bumpSetting(tx, 'blackjackBank', (await getSetting(tx, 'day')) * BANK_INCOME_PER_DAY)
  },
  async resetPlayer(tx, playerId, hard) {
    // Przerwane rozdanie przepada na rzecz krupiera.
    const [game] = await tx.delete(blackjackGames).where(eq(blackjackGames.playerId, playerId)).returning()
    if (game?.outcome === 'playing') await bumpSetting(tx, 'blackjackBank', game.stake * 2)
    if (hard) await tx.delete(lotteryCoupons).where(eq(lotteryCoupons.playerId, playerId))
  },
  async newEra(tx) {
    for (const table of [blackjackGames, blackjackStats, casinoRecords, lotteries]) await tx.delete(table)
    await openCasino(tx)
  },
}
