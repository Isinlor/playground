import { type VeteranSlot, veteranPower } from '@orodlin/shared'
import { asc, eq, inArray } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { must } from '../../core/errors.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { recallCore, removeCores } from '../cores/service.ts'
import type { Force } from './battle.ts'
import { type Outpost, outpostBeasts, outposts, outpostVeteranGear, outpostVeterans } from './schema.ts'

export { goblinRaid, playersWithOutposts, royalGrant } from './events.ts'

export const NO_OUTPOST = 'Nie masz dostępu do strażnicy!'

export async function findOutpost(tx: Executor, playerId: number): Promise<Outpost | null> {
  const [row] = await tx.select().from(outposts).where(eq(outposts.playerId, playerId))
  return row ?? null
}
export async function requireOutpost(tx: Executor, playerId: number): Promise<Outpost> {
  return must(await findOutpost(tx, playerId), NO_OUTPOST)
}
export async function lockOutpost(tx: Tx, playerId: number, message = NO_OUTPOST): Promise<Outpost> {
  const [row] = await tx.select().from(outposts).where(eq(outposts.playerId, playerId)).for('update')
  return must(row, message)
}
export async function updateOutpost(
  tx: Tx,
  playerId: number,
  patch: Partial<Omit<Outpost, 'playerId'>>,
): Promise<void> {
  const { turns } = patch
  await tx
    .update(outposts)
    // Setne części Punktów Akcji muszą się dodawać dokładnie, bo o wyprawie decyduje próg pełnego punktu.
    .set(turns === undefined ? patch : { ...patch, turns: Math.round(turns * 100) / 100 })
    .where(eq(outposts.playerId, playerId))
}

/** Dowodzenie ma dwa miejsca po przecinku, a nauka z jednego dnia liczy się z dokładnością do trzech. */
export async function learnLeadership(actor: Actor, gain: number): Promise<void> {
  const learned = Math.round(gain * 1000) / 1000
  await actor.update({ leadership: Math.round((actor.row.leadership + learned) * 100) / 100 })
}

export const beastsOf = (tx: Executor, playerId: number) =>
  tx.select().from(outpostBeasts).where(eq(outpostBeasts.playerId, playerId)).orderBy(asc(outpostBeasts.id))

/** Bestia ginie bezpowrotnie razem z chowańcem, którym była. */
export async function loseBeast(tx: Tx, { id, coreId }: { id: number; coreId: number }): Promise<void> {
  await tx.delete(outpostBeasts).where(eq(outpostBeasts.id, id))
  await removeCores(tx, [coreId])
}

export async function veteransOf(tx: Executor, playerId: number) {
  const veterans = await tx
    .select({ id: outpostVeterans.id, name: outpostVeterans.name })
    .from(outpostVeterans)
    .where(eq(outpostVeterans.playerId, playerId))
    .orderBy(asc(outpostVeterans.id))
  if (!veterans.length) return []
  const gear = await tx
    .select()
    .from(outpostVeteranGear)
    .where(
      inArray(
        outpostVeteranGear.veteranId,
        veterans.map((veteran) => veteran.id),
      ),
    )
  return veterans.map((veteran) => {
    const worn: Partial<Record<VeteranSlot, { name: string; power: number }>> = {}
    const powers: Partial<Record<VeteranSlot, number>> = {}
    for (const piece of gear) {
      if (piece.veteranId !== veteran.id) continue
      worn[piece.slot] = { name: piece.itemName, power: piece.power }
      powers[piece.slot] = piece.power
    }
    return { ...veteran, gear: worn, ...veteranPower(powers) }
  })
}

/** Wszystko, co staje do walki o strażnicę. */
export async function forceOf(tx: Executor, outpost: Outpost): Promise<Force> {
  return {
    ...outpost,
    beasts: await beastsOf(tx, outpost.playerId),
    veterans: await veteransOf(tx, outpost.playerId),
  }
}

/** Chowańce, które siedziały w strażnicy, przepadają razem z nią. */
export async function razeOutpost(tx: Tx, playerId: number): Promise<void> {
  await removeCores(
    tx,
    (await beastsOf(tx, playerId)).map(({ coreId }) => coreId),
  )
  await tx.delete(outposts).where(eq(outposts.playerId, playerId))
}
/** Właściciel zaczyna od nowa: strażnica znika, a chowańce wracają na polanę. */
export async function removeOutpost(tx: Tx, playerId: number): Promise<void> {
  for (const beast of await beastsOf(tx, playerId)) await recallCore(tx, beast.coreId)
  await tx.delete(outposts).where(eq(outposts.playerId, playerId))
}
