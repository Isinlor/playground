import type { Locator } from '@playwright/test'
import { and, eq } from 'drizzle-orm'
import { expect, type Game, type Session } from './fixtures.ts'

/** Najsilniejszy cios pięścią to połowa siły; `punch(MIGHT)` powala każdego strażnika. */
export const MIGHT = 500_000
/** Postać silniejsza od każdego strażnika. */
export const TITAN = {
  strength: 2 * MIGHT,
  agility: 500_000,
  speed: 500_000,
  endurance: 500_000,
  hp: 5000,
  maxHp: 5000,
  energy: 100,
  gold: 0,
  exp: 0,
  level: 60,
  attack: 0,
  shooting: 0,
  magic: 0,
  dodge: 0,
} as const

/** Zamyka opis zakończonej walki i czeka na stronę, na której kończy się przygoda. */
export async function leaveFight(hero: Session, path: string, message?: string): Promise<void> {
  const button = hero.page.getByRole('button', { name: 'Dalej' })
  await (message ? hero.act(button, message) : button.click())
  await expect(hero.page).toHaveURL(path)
}

/** Trwający przebieg gracza albo undefined. */
export async function encounterOf(game: Game, hero: Session) {
  const { encounters } = game.schema
  const [row] = await game.db.select().from(encounters).where(eq(encounters.playerId, hero.id))
  return row
}

/** Elementy astralne gracza. */
export function astralOf(game: Game, hero: Session) {
  const { astralPieces } = game.schema
  return game.db
    .select({
      kind: astralPieces.kind,
      tier: astralPieces.tier,
      piece: astralPieces.piece,
      amount: astralPieces.amount,
    })
    .from(astralPieces)
    .where(eq(astralPieces.ownerId, hero.id))
}

/** Daje graczowi skompletowane mapy astralnego planu. */
export async function giveMap(game: Game, hero: Session, tier: number, amount = 1): Promise<void> {
  await game.db.insert(game.schema.astralPlans).values({ ownerId: hero.id, kind: 'M', tier, amount })
}
export async function mapsOf(game: Game, hero: Session): Promise<number> {
  const { astralPlans } = game.schema
  const rows = await game.db
    .select()
    .from(astralPlans)
    .where(and(eq(astralPlans.ownerId, hero.id), eq(astralPlans.kind, 'M')))
  return rows.reduce((sum, { amount }) => sum + amount, 0)
}

/** Pole z energią na wędrówkę. */
export const energyField = (hero: Session) =>
  hero.page.getByRole('textbox', { name: /^Ile energii przeznaczysz na wędrówkę/ })
export async function wander(hero: Session, energy: string, message: string | RegExp): Promise<void> {
  await energyField(hero).fill(energy)
  await hero.act('Wędruj', message)
}

/** Zmienia gracza w bazie dopiero po wczytaniu strony, więc ekran wciąż pokazuje dawny stan. */
export async function changeBehind(
  hero: Session,
  path: string,
  shown: Locator,
  fields: Parameters<Session['set']>[0],
): Promise<void> {
  await hero.goto(path)
  await expect(shown).toBeVisible()
  await hero.set(fields)
}
