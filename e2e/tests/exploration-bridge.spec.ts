import { eq } from 'drizzle-orm'
import { HERO } from '../support/combat.ts'
import { encounterOf, wander } from '../support/exploration.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

/** Odpowiedzi na zagadki o numerach 0, 1 i 2. */
const ANSWERS = ['Tartus', 'Luzubal', 'Anea'] as const

async function reachBridge(hero: Session): Promise<void> {
  await hero.goto('/wyprawa')
  await hero.roll(20, 1, 0)
  await wander(hero, '0,5', 'Ktoś stoi ci na drodze i ma dla ciebie propozycję.')
}
async function reply(hero: Session, answer: string, message: string | RegExp): Promise<void> {
  await hero.page.getByLabel('Twoja odpowiedź').fill(answer)
  await hero.act('Odpowiedz', message)
}
/** Przechodzi most; `reward` to rzuty na rodzaj i wielkość nagrody. */
async function cross(hero: Session, reward: number[], message: string | RegExp): Promise<void> {
  await reachBridge(hero)
  await hero.roll(0, 1, 2)
  await hero.act('Tak', 'Podejmujesz wyzwanie.')
  const bridge = hero.section('Most Śmierci')
  await expect(bridge).toContainText('Dobrze, oto pierwsze pytanie:')
  await reply(hero, ANSWERS[0], 'Dobra odpowiedź!')
  await expect(bridge).toContainText('Oto drugie pytanie:')
  // Wielkość liter nie ma znaczenia.
  await reply(hero, ANSWERS[1].toUpperCase(), 'Dobra odpowiedź!')
  await expect(bridge).toContainText('Cóż za niezwykła inteligencja! Oto trzecie pytanie:')
  await hero.roll(...reward)
  await reply(hero, ANSWERS[2], message)
}
const removeEncounter = (game: Game, hero: Session) =>
  game.db.delete(game.schema.encounters).where(eq(game.schema.encounters.playerId, hero.id))

const MOUNTAINEER = { ...HERO, level: 10, location: 'mountains' } as const

test('trzy dobre odpowiedzi otwierają drogę do nagrody', async ({ game }) => {
  // Na 10. poziomie skala to ⌈√10⌉ = 4, a nagroda 3 × rzut od 2 do 4.
  const hero = await game.play({ ...MOUNTAINEER, energy: 10 })
  await cross(
    hero,
    [0, 4],
    'Doskonale, odpowiedziałeś na trzecie pytanie! Nie minie cię nagroda. Ogarnia cię przypływ',
  )
  await expect(hero.section('Most Śmierci')).toContainText('Teraz możesz przejść przez most!')
  expect(await hero.row()).toMatchObject({ energy: 21.5 })
  expect(await encounterOf(game, hero)).toBeUndefined()

  await cross(hero, [1, 2], 'Otrzymujesz 6 000 sztuk złota.')
  expect(await hero.row()).toMatchObject({ gold: 6000 })
  await cross(hero, [2, 3], 'Otrzymujesz: 90 brył adamantium, 45 kryształów, 23 kawałków meteorytu.')
  await cross(hero, [3, 2], 'Otrzymujesz: 240 Illani, 180 Illanias, 120 Nutari, 60 Dynallca.')
  expect(await hero.resources()).toMatchObject({
    adamantium: 90,
    crystal: 45,
    meteor: 23,
    illani: 240,
    dynallca: 60,
  })
})

test('zła odpowiedź zabija', async ({ game }) => {
  const hero = await game.play(MOUNTAINEER)
  await reachBridge(hero)
  await hero.roll(0, 0, 0)
  await hero.act('Tak', 'Podejmujesz wyzwanie.')
  await reply(hero, ANSWERS[0], 'Dobra odpowiedź!')
  // Ta sama zagadka może paść dwa razy, ale zbędnego odstępu strażnik nie wybaczy.
  await reply(hero, `${ANSWERS[0]} `, 'Zła odpowiedź. Giniesz!')
  await expect(hero.section('Most Śmierci')).toContainText('Kiedy wypowiedziałeś odpowiedź')
  await expect(hero.page.getByText('Nie możesz wędrować po górach')).toBeVisible()
  expect(await hero.row()).toMatchObject({ hp: 0, location: 'mountains' })
  expect(await encounterOf(game, hero)).toBeUndefined()
})

test('milczenie to też zła odpowiedź', async ({ game }) => {
  const hero = await game.play(MOUNTAINEER)
  await reachBridge(hero)
  await hero.act('Tak', 'Podejmujesz wyzwanie.')
  await hero.act('Odpowiedz', 'Zła odpowiedź. Giniesz!')
  expect(await hero.row()).toMatchObject({ hp: 0 })
})

test('można odmówić strażnikowi, ale tylko zanim zada pytania', async ({ game }) => {
  const hero = await game.play(MOUNTAINEER)
  await reachBridge(hero)
  await expect(hero.section('Most Śmierci')).toContainText('most linowy przerzucony nad przepaścią')
  await hero.act('Nie', 'Rezygnujesz z wyzwania i idziesz dalej.')
  await expect(hero.page.getByRole('button', { name: 'Wędruj' })).toBeVisible()

  // Druga karta przeglądarki wciąż pokazuje propozycję.
  await reachBridge(hero)
  for (const button of ['Nie', 'Tak']) {
    const other = await hero.context.newPage()
    await other.goto('/wyprawa')
    const choice = other.getByRole('button', { name: button, exact: true })
    await expect(choice).toBeVisible()
    await hero.goto('/wyprawa')
    await hero.act('Tak', 'Podejmujesz wyzwanie.')
    await choice.click()
    await expect(other.getByTestId('flash')).toContainText('Pytania już padły. Nie ma odwrotu.')
    await other.close()
    await removeEncounter(game, hero)
    await reachBridge(hero)
  }
  await hero.act('Tak', 'Podejmujesz wyzwanie.')
  await expect(hero.page.getByLabel('Twoja odpowiedź')).toBeVisible()

  await removeEncounter(game, hero)
  await reply(hero, 'Tartus', 'Nikt tu na ciebie nie czeka.')
})

test('zabity przed mostem porzuca wyzwanie', async ({ game }) => {
  const hero = await game.play(MOUNTAINEER)
  await reachBridge(hero)
  await expect(hero.page.getByRole('button', { name: 'Tak', exact: true })).toBeVisible()
  await hero.set({ hp: 0 })
  await hero.act('Tak', 'Martwi nie odpowiadają na pytania.')
  await hero.act('Porzuć wyzwanie', 'Postać w kapturze pochyla się nad twoim ciałem')
  await expect(hero.page).toHaveURL('/gory')
  await expect(hero.page.getByRole('button', { name: 'Pozostań na miejscu' })).toBeVisible()
  expect(await encounterOf(game, hero)).toBeUndefined()

  await hero.set({ hp: 50 })
  await reachBridge(hero)
  await hero.roll(0, 0, 0)
  await hero.act('Tak', 'Podejmujesz wyzwanie.')
  await expect(hero.page.getByLabel('Twoja odpowiedź')).toBeVisible()
  await hero.set({ hp: 0 })
  await reply(hero, ANSWERS[0], 'Martwi nie odpowiadają na pytania.')
})
