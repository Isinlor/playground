import type { LogCategory, TribePermission } from '@orodlin/shared'
import { and, asc, eq, ne, or, sql } from 'drizzle-orm'
import { tribeOf } from '../../core/actor.ts'
import { playerTopic, publish } from '../../core/bus.ts'
import { addLog } from '../../core/log.ts'
import { tribeMembers, tribeRanks, tribes } from '../../core/schema.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { tribeAstral, tribeChatPresence } from './schema.ts'

export { giveToTribe, takeFromTribe, tribeStock } from './stock.ts'

/** Czy obaj gracze należą do tego samego klanu (podania się nie liczą). */
export async function isSameTribe(tx: Executor, playerId: number, otherId: number): Promise<boolean> {
  const tribeId = await tribeOf(tx, playerId)
  return tribeId !== null && tribeId === (await tribeOf(tx, otherId))
}

/** Czy ranga gracza daje mu to uprawnienie; przywódca może wszystko. */
export async function tribeHasPermission(
  tx: Executor,
  playerId: number,
  permission: TribePermission,
): Promise<boolean> {
  const [row] = await tx
    .select({ ownerId: tribes.ownerId, permissions: tribeRanks.permissions })
    .from(tribeMembers)
    .innerJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
    .leftJoin(tribeRanks, eq(tribeRanks.id, tribeMembers.rankId))
    .where(and(eq(tribeMembers.playerId, playerId), eq(tribeMembers.active, true)))
  return row !== undefined && (row.ownerId === playerId || row.permissions?.[permission] !== undefined)
}

/**
 * Wpis w dziennikach klanowiczów, których ranga ma powiadomienia przy którymś z uprawnień.
 * `alsoTo` wskazuje gracza, który dowie się w każdym wypadku (najwyżej raz).
 */
export async function notifyTribe(
  tx: Executor,
  tribeId: number,
  permissions: TribePermission | readonly TribePermission[],
  body: string,
  { category = 'tribe', alsoTo }: { category?: LogCategory; alsoTo?: number } = {},
): Promise<void> {
  const keys = [permissions].flat() as TribePermission[]
  const rows = await tx
    .select({ playerId: tribeMembers.playerId })
    .from(tribeMembers)
    .innerJoin(tribeRanks, eq(tribeRanks.id, tribeMembers.rankId))
    .where(
      and(
        eq(tribeMembers.tribeId, tribeId),
        eq(tribeMembers.active, true),
        or(...keys.map((key) => sql`${tribeRanks.permissions} ->> ${key} = 'notify'`)),
      ),
    )
    .orderBy(asc(tribeMembers.playerId))
  const recipients = new Set(rows.map(({ playerId }) => playerId))
  if (alsoTo !== undefined) recipients.add(alsoTo)
  for (const playerId of recipients) await addLog(tx, playerId, body, category)
}

export async function activeMemberIds(tx: Executor, tribeId: number): Promise<number[]> {
  const rows = await tx
    .select({ playerId: tribeMembers.playerId })
    .from(tribeMembers)
    .where(and(eq(tribeMembers.tribeId, tribeId), eq(tribeMembers.active, true)))
    .orderBy(asc(tribeMembers.joinedAt), asc(tribeMembers.playerId))
  return rows.map((row) => row.playerId)
}

/** Poziom sejfu na elementy astralne klanu; im wyższy, tym trudniej go okraść. */
export async function tribeSafeLevel(tx: Executor, tribeId: number): Promise<number> {
  const [row] = await tx
    .select({ level: tribeAstral.safeLevel })
    .from(tribeAstral)
    .where(eq(tribeAstral.tribeId, tribeId))
  return row?.level ?? 0
}

/** Wykreśla gracza z klanu razem ze śladami po nim w karczmie. */
export async function removeMember(tx: Tx, playerId: number): Promise<void> {
  await tx.delete(tribeMembers).where(eq(tribeMembers.playerId, playerId))
  await tx.delete(tribeChatPresence).where(eq(tribeChatPresence.playerId, playerId))
  await publish(tx, playerTopic(playerId), 'tribes')
}

/**
 * Usuwa gracza z klanu albo wycofuje jego podanie (przy usuwaniu i zerowaniu konta).
 * Klan bez przywódcy przejmuje klanowicz o najdłuższym stażu, a pusty klan znika.
 */
export async function leaveTribe(tx: Tx, playerId: number): Promise<void> {
  const [owned] = await tx.select().from(tribes).where(eq(tribes.ownerId, playerId)).for('update')
  if (owned) {
    const [heir] = await tx
      .select({ playerId: tribeMembers.playerId })
      .from(tribeMembers)
      .where(
        and(
          eq(tribeMembers.tribeId, owned.id),
          eq(tribeMembers.active, true),
          ne(tribeMembers.playerId, playerId),
        ),
      )
      .orderBy(asc(tribeMembers.joinedAt), asc(tribeMembers.playerId))
      .limit(1)
    if (!heir) {
      await tx.delete(tribes).where(eq(tribes.id, owned.id))
      await publish(tx, playerTopic(playerId), 'me')
      return
    }
    await tx.update(tribes).set({ ownerId: heir.playerId }).where(eq(tribes.id, owned.id))
    await addLog(
      tx,
      heir.playerId,
      'Dotychczasowy przywódca klanu odszedł. Od teraz Ty przewodzisz klanowi.',
      'tribe',
    )
  }
  await removeMember(tx, playerId)
}
