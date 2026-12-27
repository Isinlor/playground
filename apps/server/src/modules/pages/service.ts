import { and, eq, gte, sql } from 'drizzle-orm'
import { fail } from '../../core/errors.ts'
import { getSetting } from '../../core/settings.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { donators, famousHeroes, famousTribes, valars } from './schema.ts'

/** Uwiecznia bohatera bieżącej ery w Hali Chwały. `fame` to np. „Krasnolud Wojownik”. */
export async function addHero(tx: Tx, hero: { playerId: number; name: string; fame: string }): Promise<void> {
  const era = await getSetting(tx, 'era')
  await tx.insert(famousHeroes).values({ ...hero, formerId: hero.playerId, era })
}
/** Uwiecznia klan, który wybudował Astralną Machinę. */
export async function addTribeOfFame(tx: Tx, tribe: { name: string; members: number }): Promise<void> {
  await tx.insert(famousTribes).values({ ...tribe, era: await getSetting(tx, 'era') })
}
export async function addDonator(tx: Tx, donator: { name: string; playerId: number | null }): Promise<void> {
  await tx.insert(donators).values(donator)
}

// --- valary ------------------------------------------------------------------------
export async function valarsOf(tx: Executor, playerId: number) {
  const [row] = await tx.select().from(valars).where(eq(valars.playerId, playerId))
  return { balance: row?.balance ?? 0, era: row?.era ?? 0, ever: row?.ever ?? 0 }
}
export async function addValars(tx: Executor, playerId: number, amount: number): Promise<void> {
  await tx
    .insert(valars)
    .values({ playerId, balance: amount, era: amount, ever: amount })
    .onConflictDoUpdate({
      target: valars.playerId,
      set: {
        balance: sql`${valars.balance} + ${amount}`,
        era: sql`${valars.era} + ${amount}`,
        ever: sql`${valars.ever} + ${amount}`,
      },
    })
}
/** Pobiera valary z konta gracza albo przerywa akcję. */
export async function spendValars(tx: Tx, playerId: number, amount: number): Promise<void> {
  const paid = await tx
    .update(valars)
    .set({ balance: sql`${valars.balance} - ${amount}` })
    .where(and(eq(valars.playerId, playerId), gte(valars.balance, amount)))
    .returning()
  if (!paid.length) fail('Nie masz wystarczająco dużo Valarów, aby to zrobić!')
}
