import type { Executor } from '../../db/client.ts'

/**
 * Czy na graczu dokonano udanego zamachu: do najbliższego resetu nikt nie zdoła go wskrzesić.
 * Zamachy należą do cechu złodziei; dopóki nie zapisuje on ich nigdzie, nikt nie jest ofiarą.
 */
export async function isAssassinated(_tx: Executor, _playerId: number): Promise<boolean> {
  return false
}
