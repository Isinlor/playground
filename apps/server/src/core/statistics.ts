import { sql } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import { playerStatistics } from './schema.ts'

/** Zwiększa licznik dokonań gracza, np. `bumpStatistic(tx, id, 'astralComponentsCreated')`. */
export async function bumpStatistic(tx: Executor, playerId: number, key: string, by = 1): Promise<void> {
  await tx
    .insert(playerStatistics)
    .values({ playerId, key, value: by })
    .onConflictDoUpdate({
      target: [playerStatistics.playerId, playerStatistics.key],
      set: { value: sql`${playerStatistics.value} + excluded.value` },
    })
}
