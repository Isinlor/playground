import type { Executor } from '../../db/client.ts'
import { hallOfFame } from './schema.ts'

/** Dopisuje bohatera lub klan do hali chwały. */
export async function addToHallOfFame(
  tx: Executor,
  entry: Omit<typeof hallOfFame.$inferInsert, 'id'>,
): Promise<void> {
  await tx.insert(hallOfFame).values(entry)
}
