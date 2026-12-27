import type { VisitKind } from '@orodlin/shared'
import { and, eq, sql } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import { players, unvisited } from './schema.ts'

/** Oznacza coś jako „nowe” dla wszystkich graczy (dawna klasa ToVisit). */
export async function markNew(tx: Executor, kind: VisitKind, element = ''): Promise<void> {
  await tx
    .insert(unvisited)
    .select(
      tx
        .select({
          playerId: players.id,
          kind: sql<VisitKind>`${kind}`.as('kind'),
          element: sql<string>`${element}`.as('element'),
        })
        .from(players),
    )
    .onConflictDoNothing()
}

/** Gracz odwiedził miejsce; bez `element` znika cały znacznik. */
export async function markVisited(
  tx: Executor,
  playerId: number,
  kind: VisitKind,
  element?: string,
): Promise<void> {
  await tx
    .delete(unvisited)
    .where(
      and(
        eq(unvisited.playerId, playerId),
        eq(unvisited.kind, kind),
        element === undefined ? undefined : eq(unvisited.element, element),
      ),
    )
}

export async function unvisitedKinds(tx: Executor, playerId: number): Promise<VisitKind[]> {
  const rows = await tx
    .selectDistinct({ kind: unvisited.kind })
    .from(unvisited)
    .where(eq(unvisited.playerId, playerId))
  return rows.map((r) => r.kind)
}
