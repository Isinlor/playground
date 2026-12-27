import { eq } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { lumberLicences } from './schema.ts'

/**
 * Najwyższa licencja drwalska gracza: 0 = brak, 1 = wyrąb sosen, 2 = także leszczyny,
 * 3 = także cisów, 4 = także wiązów.
 */
export async function lumberLicence(db: Executor, playerId: number): Promise<number> {
  const [row] = await db.select().from(lumberLicences).where(eq(lumberLicences.playerId, playerId))
  return row?.level ?? 0
}
