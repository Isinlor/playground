import type { Permission } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { fail, forbid, must } from '../../core/errors.ts'
import { grantRole } from '../../core/permissions.ts'
import { playerRoles, rolePermissions, roles } from '../../core/schema.ts'
import type { Tx } from '../../db/client.ts'

/** Obrazek rangi, dopóki władze nie wgrają własnego. */
export const DEFAULT_ICONS = {
  femaleIcon: '/images/icons/ranks/small/female.png',
  maleIcon: '/images/icons/ranks/small/male.png',
} as const

export async function findRole(tx: Tx, roleId: number) {
  const [role] = await tx.select().from(roles).where(eq(roles.id, roleId)).for('update')
  return must(role, 'Nie ma takiej rangi.')
}

/**
 * Rangą rozporządza tylko ten, kto sam ma wszystkie uprawnienia, o których ona mówi (także odmowy).
 * Inaczej zarządca rang mógłby nadać sobie albo wspólnikowi władzę, której nie dostał.
 */
export async function assertMasters(
  tx: Tx,
  permissions: ReadonlySet<Permission>,
  roleId: number,
): Promise<void> {
  const mentioned = await tx
    .select({ permission: rolePermissions.permission })
    .from(rolePermissions)
    .where(eq(rolePermissions.roleId, roleId))
  if (mentioned.some(({ permission }) => !permissions.has(permission))) {
    forbid('Ta ranga daje więcej uprawnień, niż sam posiadasz.')
  }
}

async function defaultRole(tx: Tx): Promise<number> {
  const [role] = await tx.select({ id: roles.id }).from(roles).where(eq(roles.isDefault, true)).limit(1)
  return must(role, 'W grze nie ma rangi domyślnej.').id
}

/** Odbiera rangę. Gdy była główną, jej miejsce zajmuje najwyższa z pozostałych, a w ostateczności domyślna. */
export async function revokeRole(tx: Tx, playerId: number, roleId: number): Promise<boolean> {
  const [revoked] = await tx
    .delete(playerRoles)
    .where(and(eq(playerRoles.playerId, playerId), eq(playerRoles.roleId, roleId)))
    .returning()
  if (!revoked) return false
  if (!revoked.isMain) return true
  const [next] = await tx
    .select({ id: roles.id })
    .from(playerRoles)
    .innerJoin(roles, eq(roles.id, playerRoles.roleId))
    .where(eq(playerRoles.playerId, playerId))
    .orderBy(asc(roles.sort), asc(roles.id))
    .limit(1)
  await grantRole(tx, playerId, next?.id ?? (await defaultRole(tx)), true)
  return true
}

/** Nadaje rangę; pierwsza ranga gracza staje się jego główną. */
export async function addRole(tx: Tx, playerId: number, roleId: number): Promise<void> {
  const held = await tx.select().from(playerRoles).where(eq(playerRoles.playerId, playerId))
  if (held.some((role) => role.roleId === roleId)) fail('Ten gracz ma już taką rangę.')
  await grantRole(tx, playerId, roleId, held.length === 0)
}
