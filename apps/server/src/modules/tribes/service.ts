import { escapeBBCode } from '@orodlin/shared'
import { and, asc, eq, ne } from 'drizzle-orm'
import { addLog } from '../../core/log.ts'
import { tribeMembers, tribeRanks, tribes } from '../../core/schema.ts'
import type { Executor, Tx } from '../../db/client.ts'

/** Czy gracz ma w swoim klanie dane uprawnienie. Założyciel może wszystko. */
export async function hasTribePermission(
  tx: Executor,
  playerId: number,
  tribeId: number,
  permission: string,
): Promise<boolean> {
  const [member] = await tx
    .select({ ownerId: tribes.ownerId, permissions: tribeRanks.permissions })
    .from(tribeMembers)
    .innerJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
    .leftJoin(tribeRanks, eq(tribeRanks.id, tribeMembers.rankId))
    .where(
      and(
        eq(tribeMembers.playerId, playerId),
        eq(tribeMembers.tribeId, tribeId),
        eq(tribeMembers.active, true),
      ),
    )
  if (!member) return false
  return member.ownerId === playerId || (member.permissions?.includes(permission) ?? false)
}

/**
 * Klan gracza, którego konto znika z gry, przechodzi na członka z najdłuższym
 * stażem. Klan bez innych członków przestaje istnieć.
 */
export async function releaseTribe(tx: Tx, ownerId: number): Promise<void> {
  const [tribe] = await tx.select().from(tribes).where(eq(tribes.ownerId, ownerId)).for('update')
  if (!tribe) return
  const [heir] = await tx
    .select({ id: tribeMembers.playerId })
    .from(tribeMembers)
    .where(
      and(
        eq(tribeMembers.tribeId, tribe.id),
        eq(tribeMembers.active, true),
        ne(tribeMembers.playerId, ownerId),
      ),
    )
    .orderBy(asc(tribeMembers.joinedAt), asc(tribeMembers.playerId))
    .limit(1)
  if (!heir) {
    await tx.delete(tribes).where(eq(tribes.id, tribe.id))
    return
  }
  await tx.update(tribes).set({ ownerId: heir.id }).where(eq(tribes.id, tribe.id))
  await addLog(
    tx,
    heir.id,
    `Dotychczasowy przywódca klanu ${escapeBBCode(tribe.name)} opuścił krainę. Od tej chwili Ty dowodzisz klanem.`,
    'tribe',
  )
}
