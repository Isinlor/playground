import { eq } from 'drizzle-orm'
import { expect, type Game, type Session } from './fixtures.ts'

const { QUESTS } = await import('@orodlin/server/modules/quests/registry')
const { startRandomQuest } = await import('@orodlin/server/modules/quests/service')
const { lockPlayer } = await import('@orodlin/server/core/actor')
const { forceRolls, withRngScope } = await import('@orodlin/server/core/rng')

type Settings = (typeof QUESTS)[string]['defaults']

/**
 * Zmienia ustawienia zadania. Bez `patch` włącza je na stałe w domyślnym miejscu. Zadanie spotkają tylko
 * postacie utworzone z `quests: [id]`, więc testy sobie nie przeszkadzają.
 */
export async function openQuest(game: Game, id: string, patch: Partial<Settings> = {}): Promise<void> {
  const { questSettings } = game.schema
  const values = { quest: id, ...QUESTS[id]!.defaults, enabled: true, chance: 100, ...patch }
  await game.db
    .insert(questSettings)
    .values(values)
    .onConflictDoUpdate({ target: questSettings.quest, set: values })
}

/** Rozgląda się po okolicy tak, jak robi to moduł wędrówek. */
export function lookAround(game: Game, hero: Session, place: string, rolls: number[] = []) {
  const key = `quests:${hero.id}`
  forceRolls(key, rolls)
  return withRngScope(key, () =>
    game.db.transaction(async (tx) => startRandomQuest(await lockPlayer(tx, hero.id), place)),
  )
}

/** Kolejne kroki zadania: nazwa przycisku i fragment ekranu, który po nim widać. */
export type Step = [button: string, tale: string]
export async function follow(hero: Session, steps: Step[]): Promise<void> {
  const { page } = hero
  for (const [button, tale] of steps) {
    await page.getByRole('article').getByRole('button', { name: button }).click()
    await expect(page.getByRole('article')).toContainText(tale)
  }
}
export async function finish(hero: Session, path: string): Promise<void> {
  await hero.page.getByRole('button', { name: 'Zakończ przygodę' }).click()
  await expect(hero.page).toHaveURL(path)
}

export async function hasTaken(game: Game, hero: Session, quest: string): Promise<boolean> {
  const { takenQuests } = game.schema
  const rows = await game.db.select().from(takenQuests).where(eq(takenQuests.playerId, hero.id))
  return rows.some((row) => row.quest === quest)
}
export async function inEncounter(game: Game, hero: Session): Promise<boolean> {
  const { encounters } = game.schema
  return (await game.db.select().from(encounters).where(eq(encounters.playerId, hero.id))).length > 0
}
