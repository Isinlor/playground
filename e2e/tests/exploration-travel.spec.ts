import type { Locator } from '@playwright/test'
import { changeFight, HERO, missed, punch } from '../support/combat.ts'
import { leaveFight } from '../support/exploration.ts'
import { expect, type Session, test } from '../support/fixtures.ts'

const route = (hero: Session, to: string): Locator =>
  hero
    .section('Dokąd jedziesz?')
    .locator('.card')
    .filter({ has: hero.page.getByRole('heading', { name: to }) })
const CALM = 1
const AMBUSH = 5
/** Wytrzymałość i życie, dwa krańce doświadczenia, siła, zręczność i szybkość bandyty. */
const BANDIT = [10, 40, 20, 10, 10, 10]
/** Powołanie bandyty: złoto, doświadczenie i cztery odchylenia od wzorca. */
const SUMMONED = [50, 30, 0, 0, 0, 0]
const TRAVELLER = { ...HERO, strength: 200, gold: 10_000, energy: 20 } as const

test('stajnia w Meredith: karawana, spacer i teleportacja', async ({ game }) => {
  const hero = await game.play({ ...TRAVELLER, location: 'altara' })
  await hero.goto('/stajnia')
  await expect(hero.page.getByText('Idziesz w okolice Bramy Miasta')).toBeVisible()
  const forest = route(hero, 'Las Krętych Ścieżek')
  await expect(forest).toContainText('500 sztuk złota i 1 energii')
  await expect(forest).toContainText('2,5 energii')
  await expect(forest).toContainText('5 000 sztuk złota')
  await hero.roll(CALM)
  await hero.act('Podróżuj z karawaną', 'Podróż przebiegała spokojnie', { within: forest })
  await expect(hero.flash).toContainText('Dotarłeś do Lasu Krętych Ścieżek.')
  await expect(hero.page).toHaveURL('/las')
  expect(await hero.row()).toMatchObject({ location: 'forest', gold: 9500, energy: 19 })

  await hero.page.getByRole('main').getByRole('link', { name: 'Stajnia' }).click()
  await hero.roll(CALM)
  await hero.act('Idź na piechotę', 'Dotarłeś do Gór Migotliwych.', { within: route(hero, 'Góry Migotliwe') })
  await expect(hero.page).toHaveURL('/gory')
  expect(await hero.row()).toMatchObject({ location: 'mountains', gold: 9500, energy: 14 })

  // Z gór nad morze prowadzi tylko magiczny portal.
  await hero.goto('/stajnia')
  const haven = route(hero, 'Piracka Przystań')
  await expect(haven.getByRole('button')).toHaveCount(1)
  await hero.act('Teleportacja', 'Przechodzisz przez portal i po chwili jesteś na miejscu.', {
    within: haven,
  })
  await expect(hero.page).toHaveURL('/miasto')
  expect(await hero.row()).toMatchObject({ location: 'town3', gold: 3500, energy: 14 })
})

test('port: kuter rybacki i statek handlowy', async ({ game }) => {
  const hero = await game.play({ ...TRAVELLER, location: 'town3' })
  await hero.goto('/stajnia')
  await expect(hero.page.getByRole('heading', { name: 'Port', level: 1 })).toBeVisible()
  await hero.roll(CALM)
  await hero.act('Pracuj na statku rybackim', 'Dotarłeś do Meredith.', { within: route(hero, 'Meredith') })
  expect(await hero.row()).toMatchObject({ location: 'altara', gold: 10_000, energy: 15 })
  await hero.goto('/stajnia')
  await hero.roll(CALM)
  await hero.act('Płyń na statku handlowym', 'Dotarłeś do Pirackiej Przystani.', {
    within: route(hero, 'Piracka Przystań'),
  })
  expect(await hero.row()).toMatchObject({ location: 'town3', gold: 9200, energy: 14 })
})

test('na podróż trzeba mieć życie, energię i złoto', async ({ game }) => {
  const hero = await game.play({ ...TRAVELLER, location: 'ardulith', gold: 0, energy: 5.5 })
  await hero.goto('/stajnia')
  await expect(hero.page.getByText('Witaj w stajniach.')).toBeVisible()
  const forest = route(hero, 'Las Krętych Ścieżek')
  await hero.act('Idź na piechotę', 'Nie masz energii, aby podróżować!', { within: forest })
  await hero.act('Podróżuj z karawaną', 'Nie masz tyle pieniędzy!', { within: forest })
  await hero.act('Teleportacja', 'Nie masz tyle pieniędzy!', { within: forest })
  await hero.set({ hp: 0 })
  await hero.act('Idź na piechotę', 'Nie możesz podróżować, ponieważ jesteś martwy!', { within: forest })
  await hero.goto('/stajnia')
  await expect(hero.page.getByText('Nie możesz podróżować, bo nie ma w tobie życia.')).toBeVisible()

  // Gracz przeniósł się w inne miejsce, a strona pokazuje dawny rozkład jazdy.
  await hero.set({ hp: 50, energy: 20, gold: 10_000 })
  await hero.goto('/stajnia')
  await expect(forest).toBeVisible()
  await hero.set({ location: 'forest' })
  await hero.act('Idź na piechotę', 'Nikt stąd tam nie jeździ.', { within: forest })
  await hero.set({ location: 'altara' })
  await hero.goto('/stajnia')
  await expect(route(hero, 'Piracka Przystań').getByRole('button')).toHaveCount(3)
  await hero.set({ location: 'mountains' })
  await hero.act('Pracuj na statku rybackim', 'Prowadzi tam tylko magiczny portal.', {
    within: route(hero, 'Piracka Przystań'),
  })
})

test('pieszo można iść nawet z długiem w sakwie', async ({ game }) => {
  const hero = await game.play({ ...TRAVELLER, location: 'altara', gold: -50 })
  await hero.goto('/stajnia')
  await hero.roll(CALM)
  await hero.act('Idź na piechotę', 'Dotarłeś do Agarakar.', { within: route(hero, 'Agarakar') })
  expect(await hero.row()).toMatchObject({ location: 'ardulith', gold: -50, energy: 15 })
})

test('zasadzka: po zwycięstwie podróż trwa dalej', async ({ game }) => {
  const hero = await game.play({ ...TRAVELLER, location: 'altara', gold: 1000 })
  await hero.goto('/stajnia')
  await hero.roll(AMBUSH, ...BANDIT, ...SUMMONED)
  await hero.act('Podróżuj z karawaną', 'z pobocza drogi wyskakują bandyci', {
    within: route(hero, 'Agarakar'),
  })
  await expect(hero.page).toHaveURL('/walka')
  await expect(hero.page.getByLabel('Stan walki')).toBeVisible()
  expect(await hero.row()).toMatchObject({ location: 'travel', gold: 1000 })

  // W drodze stajnia odsyła do trwającej walki.
  await hero.goto('/stajnia')
  await hero.page.getByRole('link', { name: 'Wróć do walki' }).click()
  await hero.roll(...punch(100))
  await hero.act('Normalny atak', 'Zwycięstwo!')
  const { gold } = await hero.row()
  expect(gold).toBeGreaterThan(1000)
  await leaveFight(hero, '/miasto', 'Po pokonaniu przeciwników ponownie wyruszasz w drogę.')
  // Karawana kosztuje 1000 sztuk złota i energię, a walka jeszcze jeden jej punkt.
  expect(await hero.row()).toMatchObject({ location: 'ardulith', gold: gold - 1000, energy: 18 })
})

test('zasadzka: ucieczka i remis też prowadzą do celu', async ({ game }) => {
  const hero = await game.play({ ...TRAVELLER, location: 'forest', gold: 0 })
  for (const [to, path] of [
    ['Góry Migotliwe', '/gory'],
    ['Las Krętych Ścieżek', '/las'],
  ] as const) {
    await hero.goto('/stajnia')
    await hero.roll(AMBUSH, ...BANDIT, ...SUMMONED)
    await hero.act('Idź na piechotę', 'wyskakują bandyci', { within: route(hero, to) })
    if (path === '/gory') {
      await hero.roll(1, 1)
      await hero.act('Uciekaj', 'Udało ci się uciec!')
    } else {
      await changeFight(game, hero, { round: 24 })
      await hero.roll(...missed)
      await hero.act('Odpocznij', 'Walka nie została rozstrzygnięta!')
    }
    await leaveFight(hero, path, 'Bandyci zostają daleko w tyle')
  }
  expect(await hero.row()).toMatchObject({ location: 'forest', energy: 20 - 6 - 7 })
})

test('zasadzka: poległy traci część majątku i zostaje tam, skąd wyruszył', async ({ game }) => {
  const hero = await game.play({
    ...TRAVELLER,
    location: 'mountains',
    gold: 1000,
    resources: { mithril: 50 },
  })
  await hero.goto('/stajnia')
  await hero.roll(AMBUSH, ...BANDIT, ...SUMMONED)
  await hero.act('Idź na piechotę', 'wyskakują bandyci', { within: route(hero, 'Meredith') })
  await hero.set({ hp: 0 })
  await hero.act('Normalny atak', 'Giniesz w walce…')
  await hero.roll(10, 15)
  await leaveFight(hero, '/gory', 'Straciłeś życie, 100 sztuk złota oraz 8 sztuk mithrilu!')
  await expect(hero.page.getByRole('button', { name: 'Pozostań na miejscu' })).toBeVisible()
  expect(await hero.row()).toMatchObject({ location: 'mountains', gold: 900, hp: 0, energy: 19 })
  expect(await hero.resources()).toMatchObject({ mithril: 42 })
})

test('zasadzka na zmęczonego: śmierć bez walki', async ({ game }) => {
  const hero = await game.play({
    ...TRAVELLER,
    gender: 'female',
    location: 'altara',
    gold: 1000,
    energy: 1.5,
  })
  await hero.goto('/stajnia')
  await hero.roll(AMBUSH, 5, 5)
  await hero.act('Podróżuj z karawaną', 'Hipnotyzujące ruchy konia usypiają cię.', {
    within: route(hero, 'Las Krętych Ścieżek'),
  })
  await expect(hero.flash).toContainText('Straciłaś życie, 50 sztuk złota oraz 3 sztuk mithrilu!')
  await expect(hero.page).toHaveURL('/uzdrowiciel')
  expect(await hero.row()).toMatchObject({ location: 'altara', gold: 950, hp: 0, energy: 0.5 })
})
