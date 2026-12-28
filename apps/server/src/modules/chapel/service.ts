import { and, eq, isNotNull, or } from 'drizzle-orm'
import { type PlayerRef, playerRef } from '../../core/player-ref.ts'
import type { Executor } from '../../db/client.ts'
import { marriages, widowhoods } from './schema.ts'

/** Związek gracza: własne oświadczyny albo potwierdzone narzeczeństwo czy małżeństwo. */
export async function relationshipOf(tx: Executor, playerId: number) {
  const [row] = await tx
    .select()
    .from(marriages)
    .where(
      or(
        eq(marriages.proposerId, playerId),
        and(eq(marriages.partnerId, playerId), isNotNull(marriages.confirmedAt)),
      ),
    )
    .limit(1)
  return row ?? null
}

/** Mąż albo żona gracza, np. do profilu. */
export async function spouseOf(tx: Executor, playerId: number): Promise<PlayerRef | null> {
  const relationship = await relationshipOf(tx, playerId)
  if (!relationship?.marriedAt) return null
  const { proposerId, partnerId } = relationship
  return playerRef(tx, proposerId === playerId ? partnerId : proposerId)
}

async function widowhoodOf(tx: Executor, playerId: number) {
  const [row] = await tx.select().from(widowhoods).where(eq(widowhoods.playerId, playerId))
  return row ?? null
}
/** Małżeństwo zawiera się raz na całe życie: śmierć współmałżonka nie pozwala na następne. */
export const isWidowed = async (tx: Executor, playerId: number): Promise<boolean> =>
  (await widowhoodOf(tx, playerId)) !== null

export interface MaritalStatus {
  status: 'single' | 'engaged' | 'married' | 'widowed'
  /** Narzeczony lub małżonek; `null` tylko dla stanu wolnego, a `id: 0`, gdy jego konta już nie ma. */
  partner: PlayerRef | null
}

/** Stan cywilny gracza, pokazywany na profilu. Samotne oświadczyny jeszcze go nie zmieniają. */
export async function maritalStatus(tx: Executor, playerId: number): Promise<MaritalStatus> {
  const relationship = await relationshipOf(tx, playerId)
  if (relationship?.confirmedAt) {
    const { proposerId, partnerId, marriedAt } = relationship
    return {
      status: marriedAt ? 'married' : 'engaged',
      partner: await playerRef(tx, proposerId === playerId ? partnerId : proposerId),
    }
  }
  const widowhood = await widowhoodOf(tx, playerId)
  return widowhood
    ? { status: 'widowed', partner: { id: 0, name: widowhood.spouseName, tag: '', tagSuffix: '' } }
    : { status: 'single', partner: null }
}

/** Żona albo mąż gracza, którego konto właśnie znika, zostaje wdową lub wdowcem. */
export async function widowSpouse(tx: Executor, dying: { id: number; name: string }): Promise<void> {
  const spouse = await spouseOf(tx, dying.id)
  if (!spouse) return
  const values = { playerId: spouse.id, spouseName: dying.name }
  await tx.insert(widowhoods).values(values).onConflictDoUpdate({ target: widowhoods.playerId, set: values })
}
