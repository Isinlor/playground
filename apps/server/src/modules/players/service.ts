import type { Executor } from '../../db/client.ts'
import { reputationEntries } from './schema.ts'

/** Zdobyte i wszystkie osiągnięcia gracza, pokazywane w menu. */
export async function achievementCount(
  _tx: Executor,
  _playerId: number,
): Promise<{ done: number; all: number }> {
  return { done: 0, all: 0 }
}

/** Dopisuje graczowi punkty reputacji (ujemne = kara) wraz z powodem. */
export async function addReputation(
  tx: Executor,
  playerId: number,
  points: number,
  description: string,
): Promise<void> {
  await tx.insert(reputationEntries).values({ playerId, points, description })
}
