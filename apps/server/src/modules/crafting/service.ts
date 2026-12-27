import { eq, sql } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { lumberLicences, premiumPoints } from './schema.ts'

/**
 * Najwyższa licencja drwalska gracza: 0 = brak, 1 = wyrąb sosen, 2 = także leszczyny,
 * 3 = także cisów, 4 = także wiązów.
 */
export async function lumberLicence(db: Executor, playerId: number): Promise<number> {
  const [row] = await db.select().from(lumberLicences).where(eq(lumberLicences.playerId, playerId))
  return row?.level ?? 0
}

export interface PremiumPoints {
  /** Valary do wymiany. */
  balance: number
  /** Zebrane w tej erze i we wszystkich erach. */
  era: number
  total: number
}

export async function premiumPointsOf(db: Executor, playerId: number): Promise<PremiumPoints> {
  const [row] = await db.select().from(premiumPoints).where(eq(premiumPoints.playerId, playerId))
  return row ? { balance: row.balance, era: row.era, total: row.total } : { balance: 0, era: 0, total: 0 }
}

/** Nagroda za promowanie gry (np. głos na liście rankingowej). */
export async function awardPremiumPoints(tx: Executor, playerId: number, amount = 1): Promise<void> {
  await tx
    .insert(premiumPoints)
    .values({ playerId, balance: amount, era: amount, total: amount })
    .onConflictDoUpdate({
      target: premiumPoints.playerId,
      set: {
        balance: sql`${premiumPoints.balance} + excluded.balance`,
        era: sql`${premiumPoints.era} + excluded.era`,
        total: sql`${premiumPoints.total} + excluded.total`,
      },
    })
}
