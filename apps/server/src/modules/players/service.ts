import type { Executor } from '../../db/client.ts'

/** Zdobyte i wszystkie osiągnięcia gracza, pokazywane w menu. */
export async function achievementCount(
  _tx: Executor,
  _playerId: number,
): Promise<{ done: number; all: number }> {
  return { done: 0, all: 0 }
}
