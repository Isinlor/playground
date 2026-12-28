import { eq, sql } from 'drizzle-orm'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import type { Tx } from '../../db/client.ts'
import { outposts } from './schema.ts'

/**
 * Losowe zdarzenia dotykające pojedynczych strażnic. Wybiera je i losuje ofiary moduł zdarzeń;
 * każda funkcja mówi, czy gracz miał strażnicę, a więc czy coś się stało.
 */
const MAX_TURNS = 25

export const playersWithOutposts = async (tx: Tx): Promise<number[]> =>
  (await tx.select({ id: outposts.playerId }).from(outposts)).map(({ id }) => id)

async function changeTurns(tx: Tx, playerId: number, by: number, message: string): Promise<boolean> {
  const changed = await tx
    .update(outposts)
    .set({ turns: sql`greatest(${outposts.turns} + ${by}, 0)` })
    .where(eq(outposts.playerId, playerId))
    .returning({ playerId: outposts.playerId })
  if (!changed.length) return false
  await addLog(tx, playerId, message, 'event')
  return true
}

/** Łaska króla: dodatkowe Punkty Akcji. */
export function royalGrant(tx: Tx, playerId: number): Promise<boolean> {
  const turns = rng.int(1, MAX_TURNS)
  return changeTurns(tx, playerId, turns, `Król nadał Twojej strażnicy Punkty Akcji: ${turns}.`)
}

/** Najazd goblinów zabiera Punkty Akcji, ale niczego nie niszczy. */
export function goblinRaid(tx: Tx, playerId: number): Promise<boolean> {
  const turns = rng.int(1, MAX_TURNS)
  return changeTurns(
    tx,
    playerId,
    -turns,
    'Twoją strażnicę najechała banda goblinów. Dzięki brawurze Twoich żołnierzy nie dokonały żadnych ' +
      `zniszczeń, straciłeś jedynie Punkty Akcji: ${turns}.`,
  )
}
