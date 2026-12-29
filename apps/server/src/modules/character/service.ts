import type { CharacterClass } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { rogueDisguises } from './schema.ts'

/** Klasa, którą widzą inni gracze. Łotrzyk, który nie wybrał przebrania, uchodzi za wojownika. */
export async function publicClass(
  tx: Executor,
  player: { id: number; class: CharacterClass | null },
): Promise<CharacterClass | null> {
  if (player.class !== 'rogue') return player.class
  const [disguise] = await tx.select().from(rogueDisguises).where(eq(rogueDisguises.playerId, player.id))
  return disguise?.class ?? 'warrior'
}
