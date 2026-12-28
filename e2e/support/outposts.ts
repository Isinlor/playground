import type { Outpost } from '@orodlin/server/modules/outposts/schema'
import { eq } from 'drizzle-orm'
import type { Game } from './fixtures.ts'

export async function buildOutpost(
  game: Game,
  playerId: number,
  fields: Partial<Outpost> = {},
): Promise<void> {
  await game.db.insert(game.schema.outposts).values({ playerId, ...fields })
}
export async function outpostOf(game: Game, playerId: number): Promise<Outpost | null> {
  const { outposts } = game.schema
  const [row] = await game.db.select().from(outposts).where(eq(outposts.playerId, playerId))
  return row ?? null
}
export async function updateOutpost(game: Game, playerId: number, fields: Partial<Outpost>): Promise<void> {
  const { outposts } = game.schema
  await game.db.update(outposts).set(fields).where(eq(outposts.playerId, playerId))
}
