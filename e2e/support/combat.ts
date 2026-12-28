import { and, eq } from 'drizzle-orm'
import { expect, type Game, type Session } from './fixtures.ts'

/** Postać, która bez trudu bije zwierzynę z areny, i rzuty, które to gwarantują. */
export const HERO = {
  strength: 100,
  agility: 1000,
  speed: 500,
  endurance: 100,
  hp: 50,
  maxHp: 50,
  energy: 50,
  gold: 0,
  attack: 0,
  shooting: 0,
  magic: 0,
  dodge: 0,
} as const

/** Powołanie potwora: złoto, doświadczenie i odchylenia wytrzymałości, siły, zręczności i szybkości. */
export const summoned = (gold: number, exp: number): number[] => [gold, exp, 0, 0, 0, 0]

/** Cios pięścią: siła ciosu, premia poziomu, rzut obrony, trafienie (1 = na pewno, 100 = pudło). */
export const punch = (power: number, hit = 1): number[] => [power, 1, 1, hit]
/** Cios lub strzał: rzut na cios krytyczny (1000 = zwykły), potem premia, obrona i trafienie. */
export const strike = (hit = 1): number[] => [1000, 1, 1, hit]
/** Atak potwora na gracza, który nie traci od niego zbroi. */
export const clawed = (hit = 1): number[] => (hit < 100 ? [1, 1, hit, 4] : [1, 1, hit])
export const missed = clawed(100)

export const SWORD = {
  name: 'Miecz próbny',
  type: 'weapon',
  power: 20,
  durability: 40,
  maxDurability: 40,
} as const
export const BOW = { name: 'Łuk próbny', type: 'bow', power: 10, durability: 40, maxDurability: 40 } as const
export const ARROWS = {
  name: 'Strzały próbne',
  type: 'arrows',
  power: 5,
  durability: 20,
  maxDurability: 20,
} as const

/** Założone przedmioty gracza danego rodzaju. */
export async function worn(game: Game, hero: Session, type: 'weapon' | 'bow' | 'arrows' | 'ring' | 'armor') {
  const { items } = game.schema
  return game.db
    .select()
    .from(items)
    .where(and(eq(items.ownerId, hero.id), eq(items.place, 'equipped'), eq(items.type, type)))
}

export async function learnSpell(game: Game, hero: Session, spellId: number, equipped = false) {
  await game.db.insert(game.schema.playerSpells).values({ playerId: hero.id, spellId, equipped })
}

/** Ruch w walce turowej. Nie ma po nim komunikatu, więc czekamy na odpowiedź serwera. */
export async function move(hero: Session, button: string): Promise<void> {
  const answered = hero.page.waitForResponse((response) => response.url().includes('combat.fight.act'))
  await hero.page.getByRole('button', { name: button, exact: true }).click()
  await answered
}

/** Stan trwającej walki turowej z bazy. */
export async function fightState(game: Game, hero: Session) {
  const { encounters } = game.schema
  const [row] = await game.db.select().from(encounters).where(eq(encounters.playerId, hero.id))
  return row?.state as
    | {
        round: number
        points: number
        exhaustion: number
        foes: { hp: number }[]
        result: { outcome: string } | null
      }
    | undefined
}
export async function changeFight(
  game: Game,
  hero: Session,
  patch: Partial<NonNullable<Awaited<ReturnType<typeof fightState>>>> & { activeAt?: string },
) {
  const { encounters } = game.schema
  const state = { ...(await fightState(game, hero)), ...patch }
  await game.db.update(encounters).set({ state }).where(eq(encounters.playerId, hero.id))
}

/** Zamyka opis zakończonej walki i czeka na powrót do potwora na arenie. */
export async function leaveArena(hero: Session, monsterId: number): Promise<void> {
  await hero.page.getByRole('button', { name: 'Dalej' }).click()
  await expect(hero.page).toHaveURL(`/arena/potwory/${monsterId}`)
}

/** Rozpoczyna walkę turową na arenie. */
export async function enterArena(hero: Session, monsterId: number, count = 1): Promise<void> {
  await hero.goto(`/arena/potwory/${monsterId}`)
  const form = hero.section('Turowa walka')
  await form.getByLabel('Ile potworów naraz').fill(String(count))
  await hero.act('Wejdź na arenę', `Wchodzisz na arenę. Przeciwnicy: ${count}.`)
  await expect(hero.page).toHaveURL('/walka')
}
