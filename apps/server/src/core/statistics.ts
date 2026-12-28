import { and, eq, sql } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import { playerStatistics } from './schema.ts'

/** Zmienia licznik gracza. Klucze to dawne nazwy kolumn w camelCase, np. `astralMonstersKilled`. */
export async function bumpStatistic(tx: Executor, playerId: number, key: string, by = 1): Promise<void> {
  await tx
    .insert(playerStatistics)
    .values({ playerId, key, value: by })
    .onConflictDoUpdate({
      target: [playerStatistics.playerId, playerStatistics.key],
      set: { value: sql`${playerStatistics.value} + excluded.value` },
    })
}

export async function statisticOf(tx: Executor, playerId: number, key: string): Promise<number> {
  const [row] = await tx
    .select({ value: playerStatistics.value })
    .from(playerStatistics)
    .where(and(eq(playerStatistics.playerId, playerId), eq(playerStatistics.key, key)))
  return row?.value ?? 0
}
