import type { Skill, Stat } from '@orodlin/shared'
import { SKILLS, STATS } from '@orodlin/shared'
import { and, asc, count, eq, inArray, type SQL, sql } from 'drizzle-orm'
import { addLog } from '../../core/log.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { playerStatistics, players } from '../../core/schema.ts'
import { content } from '../../core/seed.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { brokenEngagements } from '../chapel/schema.ts'
import { premiumPoints } from '../crafting/schema.ts'
import { playerAchievements, reputationEntries } from './schema.ts'

export const SECTIONS = {
  general: 'Ogólne',
  stats: 'Statystyki',
  combat: 'Umiejętności bojowe',
  crafts: 'Umiejętności rzemieślnicze',
  other: 'Inne',
} as const

const COLUMNS = ['age', 'level', 'logins', 'wins', ...STATS, ...SKILLS] as const
const STATISTICS = ['astralMonstersKilled', 'astralComponentsCreated'] as const
type Metric =
  | (typeof COLUMNS)[number]
  | (typeof STATISTICS)[number]
  | 'reputation'
  | 'premiumPoints'
  | 'brokenEngagements'

interface Level {
  key: string
  goal: number
  title: string
  /** Nazwa obrazka; bez niej medal ma wygląd zastępczy. */
  icon?: string
}
interface Group {
  section: keyof typeof SECTIONS
  name: string
  hint: string
  metric: Metric
  levels: Level[]
}
const GROUPS = await content<Group>('achievements')
const LEVELS = new Map(
  GROUPS.flatMap((group) =>
    group.levels.map((level) => [level.key, { ...level, hint: group.hint }] as const),
  ),
)

const own = (query: SQL): SQL => sql`coalesce((${query}), 0)`
/** Wartość, od której zależy osiągnięcie, liczona dla wiersza z tabeli `players`. */
const METRICS = {
  ...Object.fromEntries(COLUMNS.map((column) => [column, sql`${players[column]}`])),
  ...Object.fromEntries(
    STATISTICS.map((key) => [
      key,
      own(
        sql`select ${playerStatistics.value} from ${playerStatistics} where ${playerStatistics.playerId} = ${players.id} and ${playerStatistics.key} = ${key}`,
      ),
    ]),
  ),
  reputation: own(
    sql`select sum(${reputationEntries.points}) from ${reputationEntries} where ${reputationEntries.playerId} = ${players.id}`,
  ),
  premiumPoints: own(
    sql`select ${premiumPoints.era} from ${premiumPoints} where ${premiumPoints.playerId} = ${players.id}`,
  ),
  brokenEngagements: own(
    sql`select ${brokenEngagements.count} from ${brokenEngagements} where ${brokenEngagements.playerId} = ${players.id}`,
  ),
} as Record<Metric | Stat | Skill, SQL>

/** Przyznaje wszystkim graczom osiągnięcia, których próg właśnie przekroczyli. */
export async function awardAchievements(tx: Tx): Promise<void> {
  for (const { metric, levels } of GROUPS) {
    const goals = sql.join(
      levels.map(({ key, goal }) => sql`(${key}::text, ${goal}::integer)`),
      sql`, `,
    )
    const earned = await tx.execute<{ player_id: number; key: string; female: boolean }>(sql`
      with earned as (
        insert into ${playerAchievements} (player_id, key)
        select ${players.id}, level.key
        from ${players} join (values ${goals}) as level (key, goal) on ${METRICS[metric]} >= level.goal
        on conflict do nothing
        returning player_id, key
      )
      select earned.*, coalesce(${players.gender} = 'female', false) as female
      from earned join ${players} on ${players.id} = earned.player_id
      order by earned.player_id, earned.key`)
    for (const { player_id: playerId, key, female } of earned) {
      await addLog(
        tx,
        playerId,
        `${female ? 'Zdobyłaś' : 'Zdobyłeś'} osiągnięcie [b]${LEVELS.get(key)!.title}[/b]. Zajrzyj do [url=/osiagniecia/gracz/${playerId}]swoich osiągnięć[/url].`,
      )
    }
  }
}

/** Zdobyte i wszystkie osiągnięcia gracza, pokazywane w menu i na profilu. */
export async function achievementCount(
  tx: Executor,
  playerId: number,
): Promise<{ done: number; all: number }> {
  const [row] = await tx
    .select({ done: count() })
    .from(playerAchievements)
    .where(
      and(eq(playerAchievements.playerId, playerId), inArray(playerAchievements.key, [...LEVELS.keys()])),
    )
  return { done: row!.done, all: LEVELS.size }
}

/** Postęp gracza we wszystkich osiągnięciach. */
async function progressOf(tx: Executor, playerId: number): Promise<Record<Metric, number>> {
  const metrics = GROUPS.map((group) => group.metric)
  const [row] = await tx.execute<Record<Metric, number>>(sql`
    select ${sql.join(
      metrics.map((metric) => sql`(${METRICS[metric]})::double precision as ${sql.identifier(metric)}`),
      sql`, `,
    )}
    from ${players} where ${players.id} = ${playerId}`)
  return row!
}

/** Osiągnięcia gracza działami. Własny postęp zna tylko on sam (`withProgress`). */
export async function achievementsOf(tx: Executor, playerId: number, withProgress: boolean) {
  const earned = new Map(
    (await tx.select().from(playerAchievements).where(eq(playerAchievements.playerId, playerId))).map(
      (row) => [row.key, row.earnedAt],
    ),
  )
  const progress = withProgress ? await progressOf(tx, playerId) : null
  return Object.entries(SECTIONS).map(([key, name]) => ({
    key,
    name,
    groups: GROUPS.filter((group) => group.section === key).map(({ name, hint, metric, levels }) => ({
      name,
      hint,
      levels: levels.map((level) => ({
        key: level.key,
        title: level.title,
        goal: level.goal,
        icon: level.icon ?? null,
        earnedAt: earned.get(level.key) ?? null,
        progress: progress && Math.min(Math.floor(progress[metric]), level.goal),
      })),
    })),
  }))
}

const PERCENT = 100
const shareOf = (part: number, all: number) => Math.round((part / all) * PERCENT * 100) / 100

/** Ilu mieszkańców zdobyło każde z osiągnięć, od najpopularniejszego. */
export async function landAchievements(tx: Executor) {
  const [{ all } = { all: 0 }] = await tx.select({ all: count() }).from(players)
  const counts = new Map(
    (
      await tx
        .select({ key: playerAchievements.key, owners: count() })
        .from(playerAchievements)
        .groupBy(playerAchievements.key)
    ).map((row) => [row.key, row.owners]),
  )
  return [...LEVELS.values()]
    .map(({ key, title, hint, goal, icon }) => {
      const owners = counts.get(key) ?? 0
      return { key, title, hint, goal, icon: icon ?? null, owners, percent: shareOf(owners, all) }
    })
    .sort((a, b) => b.owners - a.owners)
}

/** Osiągnięcie wraz z listą zdobywców w kolejności zdobycia; null = nie ma takiego. */
export async function achievementOwners(tx: Executor, key: string) {
  const achievement = (await landAchievements(tx)).find((level) => level.key === key)
  if (!achievement) return null
  const rows = await tx
    .select()
    .from(playerAchievements)
    .where(eq(playerAchievements.key, key))
    .orderBy(asc(playerAchievements.earnedAt), asc(playerAchievements.playerId))
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.playerId),
  )
  return {
    ...achievement,
    list: rows.map((row) => ({ player: refs.get(row.playerId)!, earnedAt: row.earnedAt })),
  }
}
