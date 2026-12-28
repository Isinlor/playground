import { astralLabel, isAstralPlanKind } from '@orodlin/shared'
import { asc, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { addAstral, takeAstral } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { astralPieces } from '../../core/schema.ts'

/** Kradzież elementów astralnych: taka sama w skrytce gracza i w skarbcu klanu. */

/** Nauka z kradzieży jednej sztuki. */
export const pieceLesson = (level: number): number => (2 * level) / 25

/** Przenosi do łotrzyka losowy element astralny i zwraca jego opis; null, gdy skarbiec jest pusty. */
export async function grabAstral(
  { tx, id }: Actor,
  from: { ownerId: number } | { tribeId: number },
): Promise<string | null> {
  const pieces = await tx
    .select()
    .from(astralPieces)
    .where(
      'tribeId' in from ? eq(astralPieces.tribeId, from.tribeId) : eq(astralPieces.ownerId, from.ownerId),
    )
    .orderBy(asc(astralPieces.id))
    .for('update')
  if (!pieces.length) return null
  const { kind, tier, piece } = rng.pick(pieces)
  await takeAstral(tx, from, { kind, tier, piece })
  await addAstral(tx, { ownerId: id }, { kind, tier, piece })
  return `${isAstralPlanKind(kind) ? 'kawałek mapy lub planu' : 'kompletny komponent'}: [b]${astralLabel(kind, tier, piece)}[/b]`
}
