import { PERMISSIONS, type Permission, plural, rules } from '@orodlin/shared'
import { and, asc, count, eq, inArray, notExists, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, forbid, must } from '../../core/errors.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { playerRoles, players, rolePermissions, roles } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import { removeImage } from '../../core/uploads.ts'
import type { Tx } from '../../db/client.ts'
import { assertAdministratorRemains, record, staffAction, staffPage, subordinate } from './access.ts'
import { addRole, assertMasters, DEFAULT_ICONS, findRole, revokeRole } from './ranks.ts'

const VIEWERS = ['viewGroups', 'editGroups'] as const
const MAX_MEMBERS_SHOWN = 200

const CHANGED = 'Pomyślnie zastosowano zmiany.'
const editor = staffAction('editGroups')
const byRole = z.object({ roleId: rules.id })
const roleFields = z.object({
  maleName: rules.text(50, 'Nazwa męska'),
  femaleName: rules.text(50, 'Nazwa żeńska'),
  pluralName: rules.text(50, 'Nazwa w liczbie mnogiej'),
  description: z.string().trim().max(5000, 'Opis: najwyżej 5000 znaków'),
  isDefault: z.boolean(),
  showInStaffList: z.boolean(),
  isFunctional: z.boolean(),
  sort: z.number({ error: 'Podaj liczbę' }).int('Podaj liczbę całkowitą').min(1, 'Najmniej 1').max(9999),
})

const hasPermissions = async (tx: Tx, roleId: number) =>
  (await tx.$count(rolePermissions, eq(rolePermissions.roleId, roleId))) > 0

/** Ranga domyślna jest dokładnie jedna i nie daje uprawnień, bo dostaje ją każdy nowy gracz. */
async function moveDefault(tx: Tx, roleId: number, wanted: boolean, current: boolean): Promise<void> {
  if (wanted === current) return
  if (!wanted) fail('Zawsze jedna ranga musi być domyślna. Wskaż inną, a ta przestanie nią być.')
  if (await hasPermissions(tx, roleId)) fail('Ranga domyślna nie może dawać uprawnień.')
  await tx.update(roles).set({ isDefault: false }).where(eq(roles.isDefault, true))
}

export const rolesRouter = router({
  list: staffPage(VIEWERS).query(({ ctx }) =>
    ctx.db
      .select({
        id: roles.id,
        name: roles.maleName,
        pluralName: roles.pluralName,
        icon: roles.maleIcon,
        isDefault: roles.isDefault,
        sort: roles.sort,
        members: count(playerRoles.playerId),
      })
      .from(roles)
      .leftJoin(playerRoles, eq(playerRoles.roleId, roles.id))
      .groupBy(roles.id)
      .orderBy(asc(roles.sort), asc(roles.id)),
  ),

  show: staffPage(VIEWERS)
    .input(byRole)
    .query(async ({ ctx, input }) => {
      const { db } = ctx
      const [found] = await db.select().from(roles).where(eq(roles.id, input.roleId))
      const { showPanel, ...role } = must(found, 'Nie ma takiej rangi.')
      const entries = await db.select().from(rolePermissions).where(eq(rolePermissions.roleId, role.id))
      const members = await db
        .select({ id: playerRoles.playerId })
        .from(playerRoles)
        .where(eq(playerRoles.roleId, role.id))
        .orderBy(asc(playerRoles.playerId))
        .limit(MAX_MEMBERS_SHOWN)
      const refs = await playerRefs(
        db,
        members.map(({ id }) => id),
      )
      return {
        ...role,
        permissions: ctx.permissions.has('viewPerms')
          ? entries.map(({ permission, allowed }) => ({ permission, allowed }))
          : null,
        memberCount: await db.$count(playerRoles, eq(playerRoles.roleId, role.id)),
        members: members.map(({ id }) => refs.get(id)!),
        /** Czy wolno mu tę rangę zmieniać, nadawać i odbierać. */
        mastered:
          ctx.permissions.has('editGroups') &&
          entries.every(({ permission }) => ctx.permissions.has(permission)),
      }
    }),

  /** Nowa ranga zaczyna bez uprawnień i bez członków. */
  create: editor
    .input(roleFields.pick({ maleName: true, femaleName: true, pluralName: true, description: true }))
    .mutation(async ({ ctx, input }) => {
      const [role] = await ctx.tx
        .insert(roles)
        .values({ ...input, ...DEFAULT_ICONS })
        .returning({ id: roles.id })
      await record(ctx, `Nowa ranga: ${input.maleName}.`)
      return done(`Utworzono rangę: ${input.maleName}.`, { goto: `/panel/role/${role!.id}` })
    }),

  edit: editor.input(byRole.extend(roleFields.shape)).mutation(async ({ ctx, input }) => {
    const { tx } = ctx
    const { roleId, ...fields } = input
    const role = await findRole(tx, roleId)
    await assertMasters(tx, ctx.permissions, role.id)
    await moveDefault(tx, role.id, fields.isDefault, role.isDefault)
    await tx.update(roles).set(fields).where(eq(roles.id, role.id))
    await record(ctx, `Zmiana rangi: ${fields.maleName}.`)
    return done(CHANGED)
  }),

  remove: editor.input(byRole).mutation(async ({ ctx, input }) => {
    const { tx } = ctx
    const role = await findRole(tx, input.roleId)
    await assertMasters(tx, ctx.permissions, role.id)
    if (role.isDefault) fail('Nie można skasować rangi domyślnej.')
    const members = await tx
      .select({ id: playerRoles.playerId })
      .from(playerRoles)
      .where(eq(playerRoles.roleId, role.id))
    for (const { id } of members) await revokeRole(tx, id, role.id)
    await tx.delete(roles).where(eq(roles.id, role.id))
    await assertAdministratorRemains(tx)
    for (const icon of [role.femaleIcon, role.maleIcon]) await removeImage(icon)
    await record(ctx, `Skasowanie rangi: ${role.maleName} (członków: ${members.length}).`)
    return done(`Skasowano rangę: ${role.maleName}.`, { goto: '/panel/role' })
  }),

  removeIcon: editor
    .input(byRole.extend({ gender: z.enum(['male', 'female']) }))
    .mutation(async ({ ctx, input }) => {
      const role = await findRole(ctx.tx, input.roleId)
      await assertMasters(ctx.tx, ctx.permissions, role.id)
      const column = `${input.gender}Icon` as const
      await ctx.tx
        .update(roles)
        .set({ [column]: DEFAULT_ICONS[column] })
        .where(eq(roles.id, role.id))
      await removeImage(role[column])
      await record(ctx, `Usunięcie obrazka rangi: ${role.maleName}.`)
      return done('Pomyślnie zmieniono ustawienia obrazków.')
    }),

  // --- członkowie ----------------------------------------------------------------------
  addMember: staffAction('editGroups', 'playerId')
    .input(byRole.extend({ playerId: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const player = await subordinate(ctx, input.playerId)
      const role = await findRole(ctx.tx, input.roleId)
      await assertMasters(ctx.tx, ctx.permissions, role.id)
      await addRole(ctx.tx, player.id, role.id)
      // Ranga może też odbierać uprawnienia.
      await assertAdministratorRemains(ctx.tx)
      await record(ctx, `Nadanie rangi: ${role.maleName}.`, player.id)
      return done('Pomyślnie dodano użytkownika do grupy.')
    }),

  removeMembers: editor
    .input(
      byRole.extend({
        playerIds: z.array(rules.id).min(1, 'Zaznacz, komu odebrać rangę').max(MAX_MEMBERS_SHOWN),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { tx } = ctx
      const role = await findRole(tx, input.roleId)
      await assertMasters(tx, ctx.permissions, role.id)
      const playerIds = [...new Set(input.playerIds)].sort((a, b) => a - b)
      for (const playerId of playerIds) {
        await subordinate(ctx, playerId)
        const others = and(eq(playerRoles.playerId, playerId), sql`${playerRoles.roleId} <> ${role.id}`)
        if (role.isDefault && !(await tx.$count(playerRoles, others))) {
          fail('Rangi domyślnej nie można odebrać komuś, kto nie ma żadnej innej.')
        }
        if (!(await revokeRole(tx, playerId, role.id))) fail('Ten gracz nie ma takiej rangi.')
        await record(ctx, `Odebranie rangi: ${role.maleName}.`, playerId)
      }
      await assertAdministratorRemains(tx)
      const users = plural(playerIds.length, 'użytkownika', 'użytkowników', 'użytkowników')
      return done(`Pomyślnie usunięto ${users} z grupy.`)
    }),

  /** Wszystkim naraz można dać tylko rangę honorową. */
  addEveryone: editor.input(byRole).mutation(async ({ ctx, input }) => {
    const { tx } = ctx
    const role = await findRole(tx, input.roleId)
    if (await hasPermissions(tx, role.id)) fail('Rangi z uprawnieniami nie można nadać wszystkim naraz.')
    const held = tx
      .select({ one: sql`1` })
      .from(playerRoles)
      .where(and(eq(playerRoles.playerId, players.id), eq(playerRoles.roleId, role.id)))
    const missing = await tx.select({ id: players.id }).from(players).where(notExists(held))
    if (!missing.length) fail('Wszyscy gracze mają już tę rangę.')
    await tx.insert(playerRoles).select(
      tx
        .select({
          playerId: sql<number>`${players.id}`.as('player_id'),
          roleId: sql<number>`${role.id}::int`.as('role_id'),
          isMain: sql<boolean>`false`.as('is_main'),
        })
        .from(players)
        .where(notExists(held)),
    )
    await record(ctx, `Nadanie rangi wszystkim graczom: ${role.maleName}.`)
    return done('Pomyślnie dodano wszystkich graczy do grupy.')
  }),

  // --- uprawnienia ---------------------------------------------------------------------
  /** Przenosi uprawnienia rangi między „dozwolone”, „zabronione” i „nie ustawione” (null). */
  setPermissions: staffAction('grantPerms')
    .input(
      byRole.extend({
        permissions: z.array(z.enum(PERMISSIONS)).min(1, 'Zaznacz uprawnienia'),
        allowed: z.boolean().nullable(),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { tx } = ctx
      const role = await findRole(tx, input.roleId)
      await assertMasters(tx, ctx.permissions, role.id)
      const permissions: Permission[] = [...new Set(input.permissions)]
      if (permissions.some((permission) => !ctx.permissions.has(permission))) {
        forbid('Możesz rozporządzać tylko tymi uprawnieniami, które masz.')
      }
      if (role.isDefault && input.allowed !== null) fail('Ranga domyślna nie może dawać uprawnień.')
      await tx
        .delete(rolePermissions)
        .where(and(eq(rolePermissions.roleId, role.id), inArray(rolePermissions.permission, permissions)))
      if (input.allowed !== null) {
        const allowed = input.allowed
        await tx
          .insert(rolePermissions)
          .values(permissions.map((permission) => ({ roleId: role.id, permission, allowed })))
      }
      await assertAdministratorRemains(tx)
      const change = { true: 'dozwolone', false: 'zabronione', null: 'nie ustawione' }[`${input.allowed}`]
      await record(ctx, `Uprawnienia rangi ${role.maleName}: ${permissions.join(', ')} - ${change}.`)
      return done('Pomyślnie zmieniono uprawnienia.')
    }),
})
