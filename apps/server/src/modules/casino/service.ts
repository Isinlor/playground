import { and, count, desc, eq, max, notInArray, sql } from 'drizzle-orm'
import { playerRefs } from '../../core/player-ref.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { casinoRecords, lotteries, lotteryCoupons, type RecordGame } from './schema.ts'

/** Ile najwyższych wygranych pamięta każda gra. */
const RECORDS_KEPT: Record<RecordGame, number> = { blackjack: 10, slots: 15 }

/** Dopisuje wygraną do listy najwyższych. Zwraca prawdę, gdy się na niej utrzymała. */
export async function recordWin(tx: Tx, game: RecordGame, playerId: number, gold: number): Promise<boolean> {
  const [added] = await tx.insert(casinoRecords).values({ game, playerId, gold }).returning()
  const best = await tx
    .select({ id: casinoRecords.id })
    .from(casinoRecords)
    .where(eq(casinoRecords.game, game))
    .orderBy(desc(casinoRecords.gold), casinoRecords.id)
    .limit(RECORDS_KEPT[game])
  const kept = best.map((record) => record.id)
  await tx.delete(casinoRecords).where(and(eq(casinoRecords.game, game), notInArray(casinoRecords.id, kept)))
  return kept.includes(added!.id)
}

export async function bestWins(tx: Executor, game: RecordGame) {
  const rows = await tx
    .select({ id: casinoRecords.id, playerId: casinoRecords.playerId, gold: casinoRecords.gold })
    .from(casinoRecords)
    .where(eq(casinoRecords.game, game))
    .orderBy(desc(casinoRecords.gold), casinoRecords.id)
    .limit(RECORDS_KEPT[game])
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.playerId),
  )
  return rows.map(({ id, playerId, gold }) => ({ id, gold, player: refs.get(playerId)! }))
}

/** Pula automatów i kasa krupiera są wspólne: gracze rozliczają się z nimi po kolei. */
export async function lockBank(tx: Tx, bank: 'slotJackpot' | 'blackjackBank'): Promise<void> {
  await tx.execute(sql`select pg_advisory_xact_lock(hashtext(${`casino:${bank}`}))`)
}

// --- loteria ---------------------------------------------------------------------------
export const openLottery = (tx: Executor) =>
  tx.select().from(lotteries).where(sql`${lotteries.drawnAt} is null`).$dynamic()

export async function couponStats(tx: Executor, lotteryId: number) {
  const [row] = await tx
    .select({ sold: count(), highest: max(lotteryCoupons.number) })
    .from(lotteryCoupons)
    .where(eq(lotteryCoupons.lotteryId, lotteryId))
  return { sold: row!.sold, highest: row!.highest ?? 0 }
}
