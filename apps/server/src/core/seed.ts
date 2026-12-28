import { readFile } from 'node:fs/promises'
import type { Permission } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import type { Db, Tx } from '../db/client.ts'
import { badWords, itemCatalog, monsters, potionCatalog, rolePermissions, roles, spells } from './schema.ts'

/** Wczytuje dane startowe z `src/content/<name>.json`. */
export async function content<T>(name: string): Promise<T[]> {
  return JSON.parse(await readFile(new URL(`../content/${name}.json`, import.meta.url), 'utf8')) as T[]
}

/** Po wstawieniu wierszy z jawnym id przesuwa sekwencję za największe z nich. */
export async function syncIdentity(tx: Tx, table: string): Promise<void> {
  await tx.execute(
    sql`select setval(pg_get_serial_sequence(${table}, 'id'), (select coalesce(max(id), 1) from ${sql.identifier(table)}))`,
  )
}

type RoleSeed = typeof roles.$inferInsert & { id: number; permissions: Permission[] }

async function seedCore(tx: Tx): Promise<void> {
  const roleSeeds = await content<RoleSeed>('roles')
  await tx.insert(roles).values(roleSeeds.map(({ permissions, ...role }) => role))
  await tx
    .insert(rolePermissions)
    .values(roleSeeds.flatMap((r) => r.permissions.map((permission) => ({ roleId: r.id, permission }))))
  await tx.insert(itemCatalog).values(await content<typeof itemCatalog.$inferInsert>('item-catalog'))
  await tx.insert(potionCatalog).values(await content<typeof potionCatalog.$inferInsert>('potion-catalog'))
  await tx.insert(spells).values(await content<typeof spells.$inferInsert>('spells'))
  await tx.insert(monsters).values(await content<typeof monsters.$inferInsert>('monsters'))
  await tx.insert(badWords).values((await content<string>('bad-words')).map((word) => ({ word })))
  for (const table of ['roles', 'spells', 'monsters']) await syncIdentity(tx, table)
}

/** Zapełnia pustą bazę światem gry. Zwraca false, gdy świat już istnieje. */
export async function seedWorld(db: Db): Promise<boolean> {
  const { moduleHooks } = await import('../modules/hooks.ts')
  return db.transaction(async (tx) => {
    const [existing] = await tx.select({ id: roles.id }).from(roles).limit(1)
    if (existing) return false
    await seedCore(tx)
    for (const hooks of moduleHooks) await hooks.seed?.(tx)
    return true
  })
}
