import { hash } from '@node-rs/argon2'
import type { Resource } from '@orodlin/shared'
import { eq, sql } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import { giveResource } from './actor.ts'
import { type Player, playerRoles, players, roles } from './schema.ts'
import { bumpSetting } from './settings.ts'

/** Argon2id z parametrami zalecanymi przez OWASP (19 MiB, 2 przebiegi). */
export const hashPassword = (password: string): Promise<string> =>
  hash(password, { memoryCost: 19_456, timeCost: 2, parallelism: 1 })

export type NewPlayer = Omit<typeof players.$inferInsert, 'passwordHash'> &
  ({ password: string } | { passwordHash: string })

/** Surowce, z którymi zaczyna każdy mieszkaniec. */
export const STARTING_RESOURCES = { mithril: 50, pine: 50 } as const satisfies Partial<
  Record<Resource, number>
>

/** Zakłada konto: wiersz gracza, domyślna ranga i surowce na start. */
export async function createPlayer(tx: Executor, data: NewPlayer): Promise<Player> {
  const { password, passwordHash, ...rest } = data as NewPlayer & { password?: string; passwordHash?: string }
  const [player] = await tx
    .insert(players)
    .values({ ...rest, passwordHash: passwordHash ?? (await hashPassword(password!)) })
    .returning()
  const id = player!.id
  await tx.insert(playerRoles).select(
    tx
      .select({
        playerId: sql<number>`${id}::int`.as('player_id'),
        roleId: roles.id,
        isMain: sql<boolean>`true`.as('is_main'),
      })
      .from(roles)
      .where(eq(roles.isDefault, true))
      .limit(1),
  )
  for (const [resource, amount] of Object.entries(STARTING_RESOURCES)) {
    await giveResource(tx, id, resource as Resource, amount)
  }
  await bumpSetting(tx, 'playersEver')
  return player!
}
