import { PERMISSIONS, type Permission } from '@orodlin/shared'
import { and, eq, inArray } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import { playerRoles, rolePermissions, roles } from './schema.ts'

export async function permissionsOf(tx: Executor, playerId: number): Promise<Set<Permission>> {
  const rows = await tx
    .select({ permission: rolePermissions.permission, allowed: rolePermissions.allowed })
    .from(playerRoles)
    .innerJoin(rolePermissions, eq(rolePermissions.roleId, playerRoles.roleId))
    .where(eq(playerRoles.playerId, playerId))
  const denied = new Set(rows.filter((r) => !r.allowed).map((r) => r.permission))
  return new Set(rows.filter((r) => r.allowed && !denied.has(r.permission)).map((r) => r.permission))
}

/** Identyfikatory graczy, którzy mają dane uprawnienie. */
export async function playersWith(tx: Executor, permission: Permission): Promise<number[]> {
  const candidates = await tx
    .selectDistinct({ id: playerRoles.playerId })
    .from(playerRoles)
    .innerJoin(rolePermissions, eq(rolePermissions.roleId, playerRoles.roleId))
    .where(and(eq(rolePermissions.permission, permission), eq(rolePermissions.allowed, true)))
  if (!candidates.length) return []
  const denied = await tx
    .selectDistinct({ id: playerRoles.playerId })
    .from(playerRoles)
    .innerJoin(rolePermissions, eq(rolePermissions.roleId, playerRoles.roleId))
    .where(
      and(
        eq(rolePermissions.permission, permission),
        eq(rolePermissions.allowed, false),
        inArray(
          playerRoles.playerId,
          candidates.map((c) => c.id),
        ),
      ),
    )
  const blocked = new Set(denied.map((d) => d.id))
  return candidates.map((c) => c.id).filter((id) => !blocked.has(id))
}

export const isPermission = (value: string): value is Permission =>
  (PERMISSIONS as readonly string[]).includes(value)

/** Nadaje rolę; gdy `main`, staje się ona rangą wyświetlaną przy imieniu. */
export async function grantRole(tx: Executor, playerId: number, roleId: number, main = false): Promise<void> {
  if (main) await tx.update(playerRoles).set({ isMain: false }).where(eq(playerRoles.playerId, playerId))
  await tx
    .insert(playerRoles)
    .values({ playerId, roleId, isMain: main })
    .onConflictDoUpdate({
      target: [playerRoles.playerId, playerRoles.roleId],
      set: main ? { isMain: true } : { roleId },
    })
}

/** Nazwa i ikona głównej rangi gracza, w formie zgodnej z płcią. */
export async function mainRole(tx: Executor, playerId: number, gender: 'male' | 'female' | null) {
  const [row] = await tx
    .select({ role: roles })
    .from(playerRoles)
    .innerJoin(roles, eq(roles.id, playerRoles.roleId))
    .where(and(eq(playerRoles.playerId, playerId), eq(playerRoles.isMain, true)))
  if (!row) return null
  const female = gender === 'female'
  return {
    id: row.role.id,
    name: female ? row.role.femaleName : row.role.maleName,
    icon: female ? row.role.femaleIcon : row.role.maleIcon,
  }
}
