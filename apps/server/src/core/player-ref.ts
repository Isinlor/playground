import { and, eq, inArray } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import { players, tribeMembers, tribeRanks, tribes } from './schema.ts'

/** Gracz w postaci potrzebnej do wyświetlenia odnośnika: [tag klanu]Imię[końcówka rangi]. */
export interface PlayerRef {
  id: number
  name: string
  tag: string
  tagSuffix: string
}
/** Autor usuniętego konta. */
export const DEAD_SOUL: PlayerRef = { id: 0, name: 'Martwa dusza', tag: '', tagSuffix: '' }

export async function playerRefs(
  tx: Executor,
  ids: Iterable<number | null>,
): Promise<Map<number, PlayerRef>> {
  const unique = [...new Set([...ids].filter((id): id is number => id !== null))]
  if (!unique.length) return new Map()
  const rows = await tx
    .select({ id: players.id, name: players.name, tag: tribes.tag, tagSuffix: tribeRanks.tagSuffix })
    .from(players)
    .leftJoin(tribeMembers, and(eq(tribeMembers.playerId, players.id), eq(tribeMembers.active, true)))
    .leftJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
    .leftJoin(tribeRanks, eq(tribeRanks.id, tribeMembers.rankId))
    .where(inArray(players.id, unique))
  return new Map(rows.map((r) => [r.id, { ...r, tag: r.tag ?? '', tagSuffix: r.tagSuffix ?? '' }]))
}
export async function playerRef(tx: Executor, id: number): Promise<PlayerRef> {
  return (await playerRefs(tx, [id])).get(id) ?? DEAD_SOUL
}

/** Dołącza do wierszy autora; tekst po usuniętym koncie podpisuje „Martwa dusza”. */
export async function withAuthors<T extends { authorId: number | null }>(
  tx: Executor,
  rows: readonly T[],
): Promise<(T & { author: PlayerRef })[]> {
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.authorId),
  )
  return rows.map((row) => ({ ...row, author: refs.get(row.authorId ?? 0) ?? DEAD_SOUL }))
}
