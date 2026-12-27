import { eq } from 'drizzle-orm'
import type { Game } from './fixtures.ts'

type CoreRow = Game['schema']['cores']['$inferSelect']

/** Daje graczowi zdrowego, dojrzałego chowańca; brakujące cechy bierze z gatunku (domyślnie Wilk). */
export async function giveCore(
  game: Game,
  owner: { id: number },
  fields: Partial<CoreRow> = {},
): Promise<CoreRow> {
  const { coreSpecies, cores } = game.schema
  const [species] = await game.db
    .select()
    .from(coreSpecies)
    .where(eq(coreSpecies.id, fields.speciesId ?? 8))
  const { id: speciesId, attack, defence, speed, maturity } = species!
  const maxHp = fields.maxHp ?? species!.maxHp
  const [core] = await game.db
    .insert(cores)
    .values({
      ownerId: owner.id,
      speciesId,
      gender: 'male',
      attack,
      defence,
      speed,
      maxHp,
      hp: maxHp,
      age: maturity,
      ...fields,
    })
    .returning()
  return core!
}

export async function coreRow(game: Game, id: number): Promise<CoreRow | undefined> {
  const { cores } = game.schema
  const [core] = await game.db.select().from(cores).where(eq(cores.id, id))
  return core
}
export async function updateCore(game: Game, id: number, fields: Partial<CoreRow>): Promise<void> {
  const { cores } = game.schema
  await game.db.update(cores).set(fields).where(eq(cores.id, id))
}
export function coresOf(game: Game, owner: { id: number }): Promise<CoreRow[]> {
  const { cores } = game.schema
  return game.db.select().from(cores).where(eq(cores.ownerId, owner.id)).orderBy(cores.id)
}
/** Treść najnowszego wpisu w dzienniku gracza. */
export async function lastLog(game: Game, player: { id: number }): Promise<string> {
  const { logEntries } = game.schema
  const rows = await game.db.select().from(logEntries).where(eq(logEntries.playerId, player.id))
  return rows.sort((a, b) => a.id - b.id).at(-1)?.body ?? ''
}
