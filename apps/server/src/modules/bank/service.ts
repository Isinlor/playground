import { eq } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { bankSafes } from './schema.ts'

/** Poziom zabezpieczeń skrytki z elementami astralnymi (0–6). */
export async function safeLevel(tx: Executor, playerId: number): Promise<number> {
  const [safe] = await tx.select().from(bankSafes).where(eq(bankSafes.playerId, playerId))
  return safe?.level ?? 0
}
