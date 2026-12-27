import { PLACES } from '@orodlin/shared'
import { asc, eq, gt, sql, sum } from 'drizzle-orm'
import { playerRefs } from '../../core/player-ref.ts'
import { playerRoles, players, roles } from '../../core/schema.ts'
import { onlineSince } from '../../core/session.ts'
import type { Executor } from '../../db/client.ts'
import { reputationEntries } from './schema.ts'

export { achievementCount, awardAchievements } from './achievements.ts'
export { rankPoints } from './rank-points.ts'
export {
  decideVerification,
  dropVerification,
  isAdventurer,
  listVerifications,
  takeVerification,
} from './verification.ts'

/** Dopisuje graczowi punkty reputacji (ujemne = kara) wraz z powodem. */
export async function addReputation(
  tx: Executor,
  playerId: number,
  points: number,
  description: string,
): Promise<void> {
  await tx.insert(reputationEntries).values({ playerId, points, description })
}

export async function reputationOf(tx: Executor, playerId: number): Promise<number> {
  const [row] = await tx
    .select({ points: sum(reputationEntries.points).mapWith(Number) })
    .from(reputationEntries)
    .where(eq(reputationEntries.playerId, playerId))
  return row?.points ?? 0
}

/** Warunek: gracz odezwał się w ciągu ostatnich pięciu minut. */
export const isOnline = () => gt(players.lastSeenAt, onlineSince())

/** Gracze przemierzający teraz krainę, wraz z danymi do dymka. */
export async function onlinePlayers(
  tx: Executor,
  { order, limit, offset = 0 }: { order: 'role' | 'id'; limit: number; offset?: number },
) {
  const reputation = tx
    .select({
      playerId: reputationEntries.playerId,
      points: sum(reputationEntries.points).mapWith(Number).as('points'),
    })
    .from(reputationEntries)
    .groupBy(reputationEntries.playerId)
    .as('reputation')
  const rows = await tx
    .select({
      id: players.id,
      gender: players.gender,
      race: players.race,
      avatar: players.avatar,
      description: players.description,
      lastPage: players.lastPage,
      location: players.location,
      alive: sql<boolean>`${players.hp} > 0`,
      reputation: sql<number>`coalesce(${reputation.points}, 0)`.mapWith(Number),
      role: roles,
    })
    .from(players)
    .leftJoin(playerRoles, sql`${playerRoles.playerId} = ${players.id} and ${playerRoles.isMain}`)
    .leftJoin(roles, eq(roles.id, playerRoles.roleId))
    .leftJoin(reputation, eq(reputation.playerId, players.id))
    .where(isOnline())
    .orderBy(...(order === 'role' ? [asc(roles.sort)] : []), asc(players.id))
    .limit(limit)
    .offset(offset)
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.id),
  )
  return rows.map(({ id, gender, role, lastPage, location, ...row }) => {
    const female = gender === 'female'
    return {
      ...refs.get(id)!,
      ...row,
      gender,
      icon: (female ? role?.femaleIcon : role?.maleIcon) ?? null,
      role: (female ? role?.femaleName : role?.maleName) ?? null,
      /** Strona „Miasto” wygląda inaczej w każdym mieście, więc podajemy nazwę miasta. */
      place: lastPage === PLACES.city.label ? { location } : { page: lastPage },
    }
  })
}
