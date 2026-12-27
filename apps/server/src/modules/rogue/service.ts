import { eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { imprison } from '../../core/world.ts'
import type { Tx } from '../../db/client.ts'
import { rogueEscapes } from './schema.ts'

/**
 * Osadza przyłapanego łotrzyka w lochach i zwraca długość wyroku w resetach.
 * Niedawnemu uciekinierowi dolicza resety, których wtedy nie odsiedział.
 */
export async function jailRogue(
  tx: Tx,
  actor: Actor,
  sentence: { verdict: string; duration: number; bail: number },
): Promise<number> {
  const [record] = await tx.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, actor.id))
  const penalty = record && record.rememberedResets > 0 ? record.unservedResets + 1 : 0
  const duration = sentence.duration + penalty
  await imprison(tx, actor, { ...sentence, duration, canEscape: true })
  return duration
}
