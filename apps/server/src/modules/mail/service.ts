import type { Executor } from '../../db/client.ts'

/** Liczba nieprzeczytanych wiadomości pokazywana w menu. */
export async function unreadMailCount(_tx: Executor, _playerId: number): Promise<number> {
  return 0
}
