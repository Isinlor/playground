import { and, eq, isNotNull, or } from 'drizzle-orm'
import { type PlayerRef, playerRef } from '../../core/player-ref.ts'
import type { Executor } from '../../db/client.ts'
import { brokenEngagements, marriages } from './schema.ts'

/** Związek gracza: własne oświadczyny albo potwierdzone narzeczeństwo czy małżeństwo. */
export async function relationshipOf(tx: Executor, playerId: number) {
  const [row] = await tx
    .select()
    .from(marriages)
    .where(
      or(
        eq(marriages.proposerId, playerId),
        and(eq(marriages.partnerId, playerId), isNotNull(marriages.confirmedAt)),
      ),
    )
    .limit(1)
  return row ?? null
}

/** Mąż albo żona gracza, np. do profilu. */
export async function spouseOf(tx: Executor, playerId: number): Promise<PlayerRef | null> {
  const relationship = await relationshipOf(tx, playerId)
  if (!relationship?.marriedAt) return null
  const { proposerId, partnerId } = relationship
  return playerRef(tx, proposerId === playerId ? partnerId : proposerId)
}

/** Liczba zerwanych zaręczyn, potrzebna do osiągnięcia „Prima aprilis”. */
export async function brokenEngagementCount(tx: Executor, playerId: number): Promise<number> {
  const [row] = await tx.select().from(brokenEngagements).where(eq(brokenEngagements.playerId, playerId))
  return row?.count ?? 0
}
