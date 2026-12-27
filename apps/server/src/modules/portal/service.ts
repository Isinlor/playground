import type { Permission } from '@orodlin/shared'
import type { Player } from '../../core/schema.ts'
import { getSetting } from '../../core/settings.ts'
import type { Executor } from '../../db/client.ts'

/** Tyle kawałków mapy skarbów wskazuje drogę do zamku Pierwszych. */
export const PORTAL_MAP_PIECES = 10

/** Czy starzec ze stajni przeniesie gracza do portalu: tylko z mapą i dopóki era nie ma bohatera. */
export async function mayMeetGuardian(
  tx: Executor,
  player: Pick<Player, 'mapPieces'>,
  permissions: ReadonlySet<Permission>,
): Promise<boolean> {
  if (player.mapPieces < PORTAL_MAP_PIECES || permissions.has('heroStuff')) return false
  return (await getSetting(tx, 'heroId')) === null
}
