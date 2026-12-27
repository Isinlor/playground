import { and, eq } from 'drizzle-orm'
import { tribeMembers, tribeRanks, tribes } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'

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
