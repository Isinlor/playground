import type { Skill, Stat } from '@orodlin/shared'
import { count, desc, gt, sql } from 'drizzle-orm'
import { playerRefs } from '../../core/player-ref.ts'
import { type Player, players } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { bankDeposits } from '../bank/schema.ts'

// --- ranking -----------------------------------------------------------------------
/** Ile punktów cechy lub umiejętności waży tyle co jeden poziom postaci. */
const WEIGHTS: Record<Stat | Skill, number> = {
  agility: 40,
  strength: 40,
  intelligence: 40,
  willpower: 40,
  speed: 40,
  endurance: 40,
  herbalism: 40,
  smithing: 4,
  fletching: 4,
  jewelling: 4,
  alchemy: 4,
  attack: 4,
  shooting: 4,
  magic: 4,
  breeding: 4,
  robbery: 4,
  smelting: 4,
  dodge: 6,
  lumberjacking: 6,
  leadership: 8,
  mining: 20,
  espionage: 50,
}
const RANKING_SIZE = 50
const points = sql<number>`(${players.level} + ${sql.join(
  Object.entries(WEIGHTS).map(([key, weight]) => sql`${players[key as Stat | Skill]} / ${weight}`),
  sql` + `,
)})::float`

/** Pięćdziesięciu najlepszych i, jeśli jest dalej, miejsce pytającego gracza. */
export async function ranking(tx: Executor, me: Player | null) {
  const rows = await tx
    .select({ id: players.id, level: players.level, points })
    .from(players)
    .orderBy(desc(points), players.id)
    .limit(RANKING_SIZE)
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.id),
  )
  const top = rows.map((row, index) => ({ place: index + 1, player: refs.get(row.id)!, ...row }))
  if (!me || top.some((row) => row.id === me.id)) return { top, mine: null }
  const [own] = await tx.select({ points }).from(players).where(sql`${players.id} = ${me.id}`)
  const [better] = await tx.select({ count: count() }).from(players).where(gt(points, own!.points))
  return { top, mine: { place: better!.count + 1, level: me.level, points: own!.points } }
}

// --- posągi ------------------------------------------------------------------------
const MONUMENTS = {
  level: players.level,
  wins: players.wins,
  gold: sql<number>`${players.gold} + ${players.bank} + coalesce((
    select sum(${bankDeposits.amount}) from ${bankDeposits} where ${bankDeposits.playerId} = ${players.id}), 0)`,
  strength: players.strength,
  endurance: players.endurance,
  intelligence: players.intelligence,
  willpower: players.willpower,
  speed: players.speed,
  agility: players.agility,
  attack: players.attack,
  shooting: players.shooting,
  magic: players.magic,
  dodge: players.dodge,
  leadership: players.leadership,
  smithing: players.smithing,
  fletching: players.fletching,
  alchemy: players.alchemy,
  herbalism: players.herbalism,
  jewelling: players.jewelling,
  breeding: players.breeding,
  mining: players.mining,
  lumberjacking: players.lumberjacking,
  smelting: players.smelting,
} as const
export type Monument = keyof typeof MONUMENTS
const MONUMENT_SIZE = 5

export async function monuments(tx: Executor) {
  const lists = await Promise.all(
    Object.entries(MONUMENTS).map(async ([key, column]) => ({
      key: key as Monument,
      rows: await tx
        .select({ id: players.id, value: sql<number>`(${column})::float` })
        .from(players)
        .orderBy(desc(column), players.id)
        .limit(MONUMENT_SIZE),
    })),
  )
  const refs = await playerRefs(
    tx,
    lists.flatMap((list) => list.rows.map((row) => row.id)),
  )
  return lists.map(({ key, rows }) => ({
    key,
    top: rows.map(({ id, value }) => ({ player: refs.get(id)!, value })),
  }))
}

// --- statystyki krainy --------------------------------------------------------------
export async function landStats(tx: Executor) {
  const [total] = await tx.select({ count: count() }).from(players)
  const distribution = async <K extends 'gender' | 'race' | 'class' | 'deity'>(key: K) => {
    const column = players[key]
    const rows = await tx
      .select({ value: column, count: count() })
      .from(players)
      .groupBy(column)
      .orderBy(desc(count()), column)
    return rows.map((row) => ({
      value: row.value as Player[K],
      count: row.count,
      percent: Math.round((row.count / total!.count) * 10_000) / 100,
    }))
  }
  return {
    population: total!.count,
    gender: await distribution('gender'),
    race: await distribution('race'),
    class: await distribution('class'),
    deity: await distribution('deity'),
  }
}
