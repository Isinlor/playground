import type { Player } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'

/** Zadania, które gracz może podjąć na stronie `path` (dawny QuestDispatcher). */
export async function questTeasers(
  _tx: Executor,
  _player: Player,
  _path: string,
): Promise<{ id: string; teaser: string }[]> {
  return []
}
