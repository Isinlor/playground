import { astralLabel, isAstralPlanKind } from '@orodlin/shared'
import { asc, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { addAstral, takeAstral } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { astralPieces } from '../../core/schema.ts'

/** To, co włamywacz robi tak samo w skrytce gracza i w magazynach klanu. */

/** Szansa (w procentach), że złodziej trafi na gotowy komponent, a nie na kawałek planu. */
const WHOLE_COMPONENT_CHANCE = 11

/** Nauka z kradzieży jednej sztuki. */
export const pieceLesson = (level: number): number => (2 * level) / 25

/** Włamywacz otwiera po omacku najwyżej `tries` skrzyń i poprzestaje na pierwszej niepustej. */
export function openBoxes<T extends string>(
  candidates: readonly T[],
  stock: Partial<Record<T, number>>,
  tries: number,
): T {
  let found = rng.pick(candidates)
  for (let box = 1; box < tries && !stock[found]; box++) found = rng.pick(candidates)
  return found
}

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
  const whole = pieces.filter(({ kind }) => !isAstralPlanKind(kind))
  const lucky = rng.int(1, 100) <= WHOLE_COMPONENT_CHANCE && whole.length > 0
  const { kind, tier, piece } = rng.pick(lucky ? whole : pieces)
  await takeAstral(tx, from, { kind, tier, piece })
  await addAstral(tx, { ownerId: id }, { kind, tier, piece })
  return `${isAstralPlanKind(kind) ? 'kawałek mapy lub planu' : 'kompletny komponent'}: [b]${astralLabel(kind, tier, piece)}[/b]`
}
