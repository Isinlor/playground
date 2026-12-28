import type { Permission } from '@orodlin/shared'
import { eq, sql } from 'drizzle-orm'
import { type Actor, lockPlayer } from '../../core/actor.ts'
import { fail, forbid } from '../../core/errors.ts'
import { permissionsOf, playersWith } from '../../core/permissions.ts'
import { players } from '../../core/schema.ts'
import { action, page } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { isBanned } from '../auth/service.ts'
import { staffActions } from './schema.ts'

type Permissions = ReadonlySet<Permission>
type Allowed = Permission | readonly Permission[]

/** Strona władz: otwiera się zewsząd, także z lochów i przed dokończeniem własnej postaci. */
export const staffPage = (can: Allowed) => page.meta({ can, incomplete: true })
/** Działanie władz. `locks` nazywa pole z numerem gracza, którego ono dotyczy. */
export const staffAction = (can: Allowed, locks?: string) =>
  action.meta({ can, incomplete: true, during: '*', ...(locks ? { locks } : {}) })

/** Osoba z władz wykonująca akcję; pasuje tu wprost `ctx` akcji. */
export interface Official {
  actor: Actor
  permissions: Permissions
  tx: Tx
}

/** Wpis do dziennika władz. */
export async function record({ actor, tx }: Official, body: string, playerId?: number): Promise<void> {
  await tx.insert(staffActions).values({ actorId: actor.id, playerId: playerId ?? null, body })
}

/** Od najwyższego urzędu: kto nadaje uprawnienia, kto rządzi krainą, kto ma pod sobą jej część. */
const OFFICES: readonly (readonly Permission[])[] = [
  ['grantPerms'],
  ['adminStuff', 'editGroups'],
  ['princeStuff', 'techStuff', 'judgeStuff', 'gamemasterStuff', 'innkeeperStuff'],
]
export const STAFF_PERMISSIONS = OFFICES.flat()
/** 0 = zwykły gracz, 3 = najwyższa władza. */
export function authorityOf(permissions: Permissions): number {
  const office = OFFICES.findIndex((required) => required.some((permission) => permissions.has(permission)))
  return office === -1 ? 0 : OFFICES.length - office
}

/** Gracz, któremu władze coś dają; może nim być sam urzędnik. */
export const recipient = async ({ actor, tx }: Official, playerId: number): Promise<Actor> =>
  playerId === actor.id ? actor : lockPlayer(tx, playerId)

export async function assertNotSuperior(
  tx: Executor,
  permissions: Permissions,
  playerId: number,
): Promise<void> {
  if (authorityOf(await permissionsOf(tx, playerId)) > authorityOf(permissions)) {
    forbid('Ta osoba stoi wyżej od Ciebie.')
  }
}
/** Gracz, którego władze karzą albo poprawiają. Nikt nie sięga po osoby stojące wyżej od siebie. */
export async function subordinate(official: Official, playerId: number): Promise<Actor> {
  const player = await recipient(official, playerId)
  await assertNotSuperior(official.tx, official.permissions, playerId)
  return player
}

/** Uprawnienia, bez których nikt nie naprawi złego rozdania rang. */
const MASTER_KEYS = ['adminStuff', 'editGroups', 'grantPerms'] as const

/**
 * Pilnuje, by w grze pozostał choć jeden administrator, który może wejść do gry. Wywołuj po zmianie:
 * odmowa wycofuje całą akcję. Blokada doradcza sprawia, że dwie takie zmiany naraz widzą swoje skutki.
 */
export async function assertAdministratorRemains(tx: Tx): Promise<void> {
  await tx.execute(sql`select pg_advisory_xact_lock(hashtext('orodlin_administrators'))`)
  const [first, ...others] = await Promise.all(MASTER_KEYS.map((permission) => playersWith(tx, permission)))
  for (const id of first!.filter((id) => others.every((ids) => ids.includes(id)))) {
    const [player] = await tx.select().from(players).where(eq(players.id, id))
    if (player && !(await isBanned(tx, { ...player, ip: player.lastIp }))) return
  }
  fail('Kraina nie może zostać bez administratora.')
}
