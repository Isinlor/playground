import type { Actor } from '../../core/actor.ts'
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

/**
 * Szansa na przygodę, która sama spotyka gracza w danym miejscu (`'sewers'`, `'mountains'`,
 * `'forest'`, `'city'`…). Zwraca stronę zadania dla `goto` albo null, gdy nic się nie dzieje.
 */
export async function startRandomQuest(_actor: Actor, _place: string): Promise<string | null> {
  return null
}
