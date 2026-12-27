import type { Executor } from '../../db/client.ts'

/**
 * Którzy z podanych graczy śpią (w sypialni swojego domu albo w przytułku), a więc nie można ich
 * zaatakować. Sen należy do modułu domów; dopóki go nie zapisuje, nikt nie śpi.
 */
export async function sleepingPlayers(_tx: Executor, _ids: readonly number[]): Promise<Set<number>> {
  return new Set()
}
