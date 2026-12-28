import { and, asc, eq } from 'drizzle-orm'
import type { Game, PlayerSetup, Session } from './fixtures.ts'

/** Łotrzyk z zapasem energii, którego cechy nie mają znaczenia, bo o wyniku decyduje `hero.roll`. */
export const ROGUE = {
  class: 'rogue',
  level: 20,
  energy: 100,
  robbery: 20,
  espionage: 20,
  exp: 0,
} as const satisfies PlayerSetup

export async function sentenceOf(game: Game, player: { id: number }) {
  const { jailSentences } = game.schema
  const [row] = await game.db.select().from(jailSentences).where(eq(jailSentences.playerId, player.id))
  return row
}
type Sentence = Omit<Game['schema']['jailSentences']['$inferInsert'], 'playerId'>
/** Wtrąca gracza do lochów z pominięciem interfejsu; domyślnie za sprawkę, przy której wolno uciekać. */
export async function lockUp(game: Game, player: { id: number }, sentence: Partial<Sentence> = {}) {
  const { jailSentences, players } = game.schema
  await game.db.insert(jailSentences).values({
    playerId: player.id,
    verdict: 'Szpiegostwo',
    duration: 4,
    baseDuration: 4,
    bail: 1001,
    arrestedAt: 'altara',
    canEscape: true,
    ...sentence,
  })
  await game.db.update(players).set({ location: 'jail' }).where(eq(players.id, player.id))
}

export async function escapesOf(game: Game, player: { id: number }) {
  const { rogueEscapes } = game.schema
  const [row] = await game.db.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, player.id))
  return row
}

/** Pamiętane do resetu przestępstwa łotrzyka wobec jednej ofiary, np. `[['player_theft', 2]]`. */
export async function offencesOf(game: Game, rogue: { id: number }, target: { id: number }) {
  const { rogueOffences } = game.schema
  const rows = await game.db
    .select()
    .from(rogueOffences)
    .where(and(eq(rogueOffences.rogueId, rogue.id), eq(rogueOffences.targetId, target.id)))
    .orderBy(asc(rogueOffences.kind))
  return rows.map(({ kind, times }) => [kind, times])
}

/** Profil upatrzonej ofiary. */
export const visit = (rogue: Session, victim: { id: number }) => rogue.goto(`/gracz/${victim.id}`)
export const crimes = (rogue: Session) => rogue.section('Łotrzykowskie sztuczki')
export const crimeRow = (rogue: Session, crime: string) =>
  crimes(rogue)
    .getByRole('row')
    .filter({ has: rogue.page.getByRole('cell', { name: crime, exact: true }) })

export async function rowOf(game: Game, player: { id: number }) {
  const { players } = game.schema
  const [row] = await game.db.select().from(players).where(eq(players.id, player.id))
  return row!
}
