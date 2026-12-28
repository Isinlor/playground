import { eq } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { type CraftPlan, craftPlans, lumberLicences } from './schema.ts'

/**
 * Najwyższa licencja drwalska gracza: 0 = brak, 1 = wyrąb sosen, 2 = także leszczyny,
 * 3 = także cisów, 4 = także wiązów.
 */
export async function lumberLicence(db: Executor, playerId: number): Promise<number> {
  const [row] = await db.select().from(lumberLicences).where(eq(lumberLicences.playerId, playerId))
  return row?.level ?? 0
}

/** Wystawia nowy plan na sprzedaż w warsztacie. Zwraca false, gdy warsztat ma już plan o tej nazwie. */
export async function addCraftPlan(
  tx: Executor,
  plan: Pick<CraftPlan, 'craft' | 'name' | 'price' | 'level' | 'type' | 'twoHanded' | 'materials'>,
): Promise<boolean> {
  return (await tx.insert(craftPlans).values(plan).onConflictDoNothing().returning()).length > 0
}
