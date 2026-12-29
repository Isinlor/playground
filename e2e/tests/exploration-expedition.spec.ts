import { eq } from 'drizzle-orm'
import { HERO as FIGHTER, punch, summoned } from '../support/combat.ts'
import {
  astralOf,
  changeBehind,
  encounterOf,
  energyField,
  leaveFight,
  wander,
} from '../support/exploration.ts'
import { expect, PASSWORD, test } from '../support/fixtures.ts'

/** Przy tej sile jeden cios pięścią zabija goblina. */
const HERO = { ...FIGHTER, strength: 200, resources: { mithril: 0 } } as const

test('las: zdobycze z kilku zwiedzań sumują się w jednej wędrówce', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'forest', energy: 10 })
  await hero.goto('/wyprawa')
  await expect(hero.page.getByText('Przed sobą widzisz ścianę Lasu Krętych Ścieżek.')).toBeVisible()
  await expect(hero.page.getByText('Każde zwiedzanie kosztuje 0,5 energii.')).toBeVisible()

  // Nic; 700 złota; 2 energii; 3 i 4 Illani; Illanias; Nutari; Dynallca; mapa i ślad astralny bez szczęścia.
  await hero.roll(1, 9, 700, 10, 2, 11, 3, 13, 4, 15, 5, 16, 6, 17, 7, 18, 49, 19, 1)
  await wander(
    hero,
    '5',
    'Przeznaczyłeś na zwiedzanie lasu 5 energii. Zdobyłeś: 700 sztuk złota, 2 energii, 7 Illani, 5 Illanias, 6 Nutari, 7 Dynallca.',
  )
  expect(await hero.row()).toMatchObject({ energy: 7, gold: 700, mapPieces: 0 })
  expect(await hero.resources()).toMatchObject({ illani: 7, illanias: 5, nutari: 6, dynallca: 7 })

  await hero.roll(5)
  await wander(
    hero,
    '0,5',
    'Przeznaczyłeś na zwiedzanie lasu 0,5 energii. Niestety nic ciekawego nie znalazłeś.',
  )
  expect(await hero.row()).toMatchObject({ energy: 6.5 })
})

test('kawałek mapy skarbów i element astralny', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'forest', gender: 'female' })
  await hero.goto('/wyprawa')
  await hero.roll(18, 50, 19, 2, 0, 3, 6)
  await wander(hero, '1', /Zdobyłaś: 1 kawałek mapy skarbów, fragment mapy astralnej\./)
  expect(await hero.row()).toMatchObject({ mapPieces: 1 })
  expect(await astralOf(game, hero)).toEqual([{ kind: 'M', tier: 6, piece: 3, amount: 1 }])

  // Więcej niż dwudziestu kawałków nie da się unieść, a bohater już ich nie szuka.
  await hero.set({ mapPieces: 20 })
  await hero.roll(18, 50)
  await wander(hero, '0.5', 'Niestety nic ciekawego nie znalazłaś.')
  const veteran = await game.play({ ...HERO, location: 'mountains', roles: [19] })
  await veteran.goto('/wyprawa')
  await veteran.roll(17, 50)
  await wander(veteran, '0.5', 'Niestety nic ciekawego nie znalazłeś.')
  expect(await veteran.row()).toMatchObject({ mapPieces: 0 })
})

test('góry, plaża i grota kryją własne skarby', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'mountains', energy: 20 })
  await hero.goto('/wyprawa')
  await expect(hero.page.getByText('wysokie szczyty Gór Migotliwych')).toBeVisible()
  // 1–10 to puste szlaki, a na Most Śmierci trafia się raz na piętnaście razy.
  await hero.roll(10, 11, 1000, 12, 15, 13, 5, 14, 10, 15, 5, 16, 10, 18, 1, 20, 2)
  await wander(
    hero,
    '4,5',
    'Przeznaczyłeś na zwiedzanie gór 4,5 energii. Zdobyłeś: 1 000 sztuk złota, 15 kawałków meteorytu, 5 Illani, 10 Illanias, 5 Nutari, 10 Dynallca.',
  )

  await hero.set({ location: 'beach', gold: 0 })
  await hero.goto('/wyprawa')
  await expect(hero.page.getByText('Przed sobą widzisz szeroką plażę.')).toBeVisible()
  await hero.roll(2, 900, 4, 1, 6, 500, 7, 1, 8, 1, 13, 20)
  await wander(
    hero,
    '3,5',
    'Przeznaczyłeś na zwiedzanie plaży 3,5 energii. Zdobyłeś: 1 400 sztuk złota, 1 energii.',
  )

  await hero.set({ location: 'cave' })
  await hero.goto('/wyprawa')
  await expect(hero.page.getByText('W Grocie panuje martwa cisza.')).toBeVisible()
  await hero.roll(1, 5, 2, 4, 3, 5, 4, 3, 5, 1, 6, 1, 30)
  await wander(
    hero,
    '3,5',
    'Przeznaczyłeś na zwiedzanie jaskini 3,5 energii. Zdobyłeś: 9 mithrilu, 5 kryształów, 3 brył adamantium.',
  )
  expect(await hero.resources()).toMatchObject({ meteor: 15, mithril: 9, crystal: 5, adamantium: 3 })
  await hero.page.getByRole('link', { name: 'Wróć: Grota Piratów' }).click()
  await expect(hero.page).toHaveURL('/grota-piratow')
})

test('wędrówka wymaga energii, życia i rozsądnej liczby', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'forest', energy: 2 })
  await changeBehind(hero, '/wyprawa', energyField(hero), { energy: 1 })
  await wander(hero, '1,5', 'Nie masz tyle energii.')
  await energyField(hero).fill('0')
  await hero.act('Wędruj', 'Podaj liczbę większą od zera')
  await energyField(hero).fill('')
  await hero.act('Wędruj', 'Podaj, ile energii chcesz przeznaczyć')

  // Każda odmowa odświeża stronę, więc zaczynamy od świeżego formularza.
  await changeBehind(hero, '/wyprawa', energyField(hero), { hp: 0 })
  await wander(hero, '0,5', 'Nie możesz wędrować po lesie, ponieważ jesteś martwy.')
  await hero.goto('/wyprawa')
  await expect(hero.page.getByText('Nie możesz wędrować po lesie, bo nie ma w tobie życia.')).toBeVisible()
  expect(await hero.row()).toMatchObject({ energy: 1 })
})

test('potwór przerywa wędrówkę: szybka walka na miejscu', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'forest', energy: 10 })
  await hero.goto('/wyprawa')
  // Goblin przy pierwszym kroku; reszta energii zostaje.
  await hero.roll(6, 4, 0)
  await wander(
    hero,
    '3',
    'Przeznaczyłeś na zwiedzanie lasu 0,5 energii. Napotkałeś: Goblin. Czy chcesz spróbować walki?',
  )
  expect(await hero.row()).toMatchObject({ energy: 9.5 })
  const meeting = hero.section('Spotkanie')
  await expect(meeting).toContainText('Na twojej drodze: Goblin (poziom 2).')

  // Dopóki potwór czeka, nie da się zająć niczym innym.
  await hero.goto('/stajnia')
  await hero.act(
    hero.page
      .getByRole('listitem')
      .filter({ hasText: 'Meredith' })
      .getByRole('button', { name: 'Teleportacja' })
      .first(),
    'Najpierw dokończ to, co zacząłeś.',
  )
  await hero.goto('/wyprawa')

  await hero.roll(...summoned(21, 5), ...punch(100))
  await hero.act('Tak (szybka walka)', 'zwyciężyłeś')
  await expect(hero.section('Przebieg walki')).toContainText('Goblin')
  await expect(hero.page.getByText('Czy chcesz zwiedzać dalej?')).toBeVisible()
  expect(await hero.row()).toMatchObject({ energy: 8.5 })
  expect(await encounterOf(game, hero)).toBeUndefined()

  // Następna wędrówka zamyka opis poprzedniej walki.
  await hero.roll(1)
  await wander(hero, '0,5', 'Niestety nic ciekawego')
  await expect(hero.section('Przebieg walki')).toHaveCount(0)
})

test('rzadki potwór i walka turowa z powrotem na szlak', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'mountains', energy: 1.2, gold: 0 })
  await hero.goto('/wyprawa')
  await hero.roll(19, 5, 0)
  await wander(hero, '0,5', /Napotkałeś: .+\. Czy chcesz/)
  await expect(hero.section('Spotkanie')).toContainText('(poziom 105)')
  await hero.roll(1, 1)
  await hero.act('Nie, uciekam', 'Udało ci się uciec! Zdobywasz za to 11 PD.')
  expect(await hero.row()).toMatchObject({ exp: 11, energy: 0.7 })

  await hero.roll(19, 1, 0)
  await wander(hero, '0,5', 'Napotkałeś: Goblin.')
  await hero.roll(...summoned(30, 2))
  await hero.act('Tak (turowa walka)', 'Rozpoczyna się walka!')
  await expect(hero.page).toHaveURL('/walka')
  await hero.roll(...punch(100))
  await hero.act('Normalny atak', 'Zwycięstwo!')
  await leaveFight(hero, '/wyprawa')
  // Walka kosztuje jeden punkt energii, ale nie zabierze więcej, niż zostało.
  expect(await hero.row()).toMatchObject({ energy: 0, location: 'mountains' })
})

test('nieudana ucieczka kończy się walką, a śmierć w lesie u pustelnika', async ({ game }) => {
  const hero = await game.play({ ...HERO, speed: 1, location: 'forest', energy: 5 })
  await hero.goto('/wyprawa')
  await hero.roll(8, 4, 1)
  await wander(hero, '0,5', 'Napotkałeś: Ork.')
  await hero.roll(1, 10, ...summoned(40, 6))
  await hero.act('Nie, uciekam', 'Nie udało ci się uciec! Ścigają cię:')
  await expect(hero.page).toHaveURL('/walka')
  await hero.set({ hp: 0 })
  await hero.act('Normalny atak', 'Giniesz w walce…')
  await leaveFight(hero, '/las')
  await expect(hero.page.getByRole('button', { name: 'Pozostań na miejscu' })).toBeVisible()
  expect(await hero.row()).toMatchObject({ hp: 0, energy: 3.5, location: 'forest' })

  // Gracza zabito, zanim podjął decyzję: potwór odchodzi, a dusza jest wolna.
  await hero.set({ hp: 50 })
  await hero.goto('/wyprawa')
  await hero.roll(8, 4, 1)
  await wander(hero, '0,5', 'Napotkałeś: Ork.')
  await hero.set({ hp: 0 })
  await hero.act('Nie, uciekam', 'Potwór obwąchuje twoje ciało i odchodzi.')
  await expect(hero.page).toHaveURL('/las')
  expect(await encounterOf(game, hero)).toBeUndefined()
})

test('piraci z groty: banda i samotnik', async ({ game }) => {
  const hero = await game.play({ ...HERO, hp: 5000, maxHp: 5000, level: 1, location: 'cave', energy: 5 })
  // Szybkość ścigającego pirata, a potem szczęście przy ucieczce.
  const getaway = [82, 1, 1]
  await hero.goto('/wyprawa')
  await hero.roll(7, 7, 7)
  await wander(hero, '0,5', 'Napotkałeś: 7 × Pirat. Czy chcesz spróbować walki?')
  await expect(hero.section('Spotkanie')).toContainText('Na twojej drodze: 7 × Pirat (poziom 1).')
  await hero.roll(...getaway)
  await hero.act('Nie, uciekam', 'Udało ci się uciec! Zdobywasz za to 7 PD.')

  for (const [rolls, herd] of [
    [[8, 3, 2], '2 × Pirat'],
    [[8, 6, 4], '4 × Pirat'],
    [[8, 20], 'Pirat'],
  ] as const) {
    await hero.goto('/wyprawa')
    await hero.roll(...rolls)
    await wander(hero, '0,5', `Napotkałeś: ${herd}. Czy`)
    await hero.roll(...getaway)
    await hero.act('Nie, uciekam', 'Udało ci się uciec!')
  }
})

test('po ucieczce przed bandą piratów następny potwór zjawia się w tylu samych sztukach', async ({
  game,
}) => {
  const hero = await game.play({ ...HERO, hp: 5000, maxHp: 5000, level: 1, location: 'cave', energy: 5 })
  const fleePirates = async () => {
    await hero.set({ location: 'cave' })
    await hero.goto('/wyprawa')
    await hero.roll(8, 3, 2)
    await wander(hero, '0,5', 'Napotkałeś: 2 × Pirat. Czy')
    await hero.roll(82, 1, 1)
    await hero.act('Nie, uciekam', 'Udało ci się uciec!')
    await hero.set({ location: 'beach' })
    await hero.goto('/wyprawa')
  }
  await fleePirates()
  await hero.roll(12, 4, 2)
  await wander(hero, '0,5', 'Napotkałeś: 2 × Cyklop.')
  await hero.act('Tak (szybka walka)', /./)
  await hero.set({ hp: 5000, energy: 5 })
  await hero.goto('/wyprawa')
  await hero.roll(12, 4, 2)
  await wander(hero, '0,5', 'Napotkałeś: Cyklop.')

  // Nowe logowanie zaciera ślad po bandzie.
  await game.db.delete(game.schema.encounters).where(eq(game.schema.encounters.playerId, hero.id))
  await fleePirates()
  expect(await hero.row()).toMatchObject({ packSize: 2 })
  const page = await game.guest()
  await page.goto('/logowanie')
  await page.getByLabel('E-mail').fill(hero.player.email)
  await page.getByLabel('Hasło').fill(PASSWORD)
  await page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(page).toHaveURL('/miasto')
  expect(await hero.row()).toMatchObject({ packSize: 1 })
})

test('nieaktualna strona spotkania: potwora już nie ma', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'beach' })
  await hero.goto('/wyprawa')
  await hero.roll(12, 4, 2)
  await wander(hero, '0,5', 'Napotkałeś: Cyklop.')
  await expect(hero.section('Spotkanie')).toContainText('Cyklop')
  await game.db.delete(game.schema.encounters).where(eq(game.schema.encounters.playerId, hero.id))
  await hero.act('Tak (szybka walka)', 'Nie ma tu nikogo, z kim można by walczyć.')
  await expect(hero.page.getByRole('button', { name: 'Wędruj' })).toBeVisible()
})
