import type { Resource } from '@orodlin/shared'
import { getTableColumns, sql } from 'drizzle-orm'
import { fail } from '../../core/errors.ts'
import { STARTING_RESOURCES } from '../../core/new-player.ts'
import {
  astralPieces,
  astralPlans,
  encounters,
  items,
  jailSentences,
  type Player,
  playerResources,
  players,
  potions,
  unvisited,
} from '../../core/schema.ts'
import { bumpSetting, getSetting, SETTING_DEFAULTS, setSetting } from '../../core/settings.ts'
import type { Tx } from '../../db/client.ts'

/** Tyle zostaje z konta; reszta kolumn wraca do wartości, z którymi zaczyna nowa postać. */
const KEPT: readonly (keyof Player)[] = [
  'id',
  'name',
  'email',
  'passwordHash',
  'googleId',
  'facebookId',
  'createdAt',
  'lastSeenAt',
  'lastPage',
  'lastIp',
  'logins',
  'frozenDays',
  'age',
  'avatar',
  'description',
  'contacts',
  'preferences',
]
const RESTARTED = Object.fromEntries(
  Object.keys(getTableColumns(players))
    .filter((column) => !(KEPT as string[]).includes(column))
    .map((column) => [column, sql`default`]),
)

/**
 * Dorobek graczy z tabel wspólnych; dane modułów czyszczą ich haki `newEra`. Losowe zdarzenia trwają
 * dalej, tak samo jak pula kawałków mapy skarbów.
 */
const BELONGINGS = [
  encounters,
  jailSentences,
  items,
  potions,
  playerResources,
  astralPieces,
  astralPlans,
  unvisited,
]
/** Ustawienia, które wracają do stanu z pierwszego dnia ery. */
const RESTORED = [
  'day',
  'heroId',
  'astralTribeId',
  'portalPrize',
  'caravan',
  'currentMarriage',
  'slotJackpot',
  'truceUntil',
] as const

/**
 * Zaczyna nową erę: mieszkańcy tracą wszystko prócz konta, imienia, profilu, rang, reputacji,
 * osiągnięć i zapisków, a świat wraca do pierwszego dnia. Zwraca numer nowej ery.
 */
export async function startNewEra(tx: Tx): Promise<number> {
  if ((await getSetting(tx, 'closedByAdmin')) === null) {
    fail('Najpierw zamknij grę, żeby nikt nie grał w trakcie zmiany ery.')
  }
  // Ta sama blokada, co w resetach: era nie może się zmienić w połowie któregoś z nich.
  await tx.execute(sql`select pg_advisory_xact_lock(hashtext('orodlin_reset'))`)
  for (const table of BELONGINGS) await tx.delete(table)
  const { moduleHooks } = await import('../hooks.ts')
  for (const hooks of moduleHooks) await hooks.newEra?.(tx)

  await tx.update(players).set(RESTARTED)
  for (const [resource, amount] of Object.entries(STARTING_RESOURCES)) {
    await tx.insert(playerResources).select(
      tx
        .select({
          playerId: sql<number>`${players.id}`.as('player_id'),
          resource: sql<Resource>`${resource}::text`.as('resource'),
          amount: sql<number>`${amount}::bigint`.as('amount'),
        })
        .from(players),
    )
  }
  for (const key of RESTORED) await setSetting(tx, key, SETTING_DEFAULTS[key])
  return bumpSetting(tx, 'era')
}
