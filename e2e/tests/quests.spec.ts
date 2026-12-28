import { eq } from 'drizzle-orm'
import { changeFight, HERO, move, punch, summoned } from '../support/combat.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'
import { finish, follow, hasTaken, inEncounter, lookAround, openQuest, type Step } from '../support/quests.ts'

const { saveEncounter } = await import('@orodlin/server/core/world')
const FRESH = { race: null, class: null, gender: null, homeland: null, maxEnergy: 0 } as const
const NEXT = 'Dalej'
const INVITATION = 'Pierwsze kroki w krainie? Zapraszamy do samouczka'

const forfeit = (hero: Session) => hero.page.getByRole('button', { name: 'Rezygnuję z przygody' }).click()
const confirm = (hero: Session) => hero.page.getByRole('button', { name: 'Potwierdź' }).click()
const tale = (hero: Session) => hero.page.getByRole('article')

/** Stawia gracza na ekranie zadania próbnego (`test-support.ts`), którego nie da się spotkać w grze. */
async function onTheBridge(game: Game, hero: Session, node: string): Promise<void> {
  const state = { quest: 'trial', node, attempt: 1, changes: {} }
  await saveEncounter(game.db, hero.id, { kind: 'quest', path: '/zadanie', state })
  await hero.goto('/zadanie')
  await expect(tale(hero)).toBeVisible()
}

const TUTORIAL: Step[] = [
  [NEXT, 'O czym chcesz się dowiedzieć?'],
  ['I. Zasady gry', '1. System rozgrywki'],
  [NEXT, '2. Energia i resety'],
  [NEXT, '3. Inne sposoby na zdobycie energii'],
  [NEXT, '4. O resetach ciąg dalszy'],
  [NEXT, '5. Co to jest era?'],
  [NEXT, 'Co teraz?'],
  [NEXT, '1. Wstęp'],
  [NEXT, '2. Rasy'],
  [NEXT, '3. Klasy'],
  [NEXT, '4. Bóstwa'],
  [NEXT, 'Co teraz?'],
  [NEXT, '1. Widok lokacji'],
  [NEXT, '2. Menu główne'],
  [NEXT, '3. Opcje konta'],
  [NEXT, '4. Panel nawigacji'],
  [NEXT, '5. Pasek statystyk'],
  [NEXT, '6. Lista graczy'],
  [NEXT, 'Co teraz?'],
  [NEXT, '1. Przydatne odnośniki'],
  [NEXT, 'Co teraz?'],
  ['Przenieś mnie do spisu zawartości', 'O czym chcesz się dowiedzieć?'],
  ['IV. Więcej informacji', '1. Przydatne odnośniki'],
  [NEXT, 'Co teraz?'],
  ['Koniec', 'przekraczasz próg miasta'],
]

test('samouczek zaprasza niedoświadczonych, a przeczytać go można nieraz', async ({ game }) => {
  const hero = await game.play({ logins: 30, quests: ['tutorial'] })
  const { page } = hero
  await hero.goto('/miasto')
  await expect(page.getByText(INVITATION)).toBeVisible()
  await page.getByRole('button', { name: 'Rozpocznij przygodę' }).click()
  await expect(tale(hero)).toContainText('Witaj w naszym świecie!')
  await expect(page.getByText(INVITATION)).toHaveCount(0)
  await follow(hero, TUTORIAL)
  expect(await hasTaken(game, hero, 'tutorial')).toBe(true)
  await finish(hero, '/miasto')
  await expect(page.getByText(INVITATION)).toBeVisible()

  // Stałym bywalcom gra już się nie narzuca, ale odnośnik u dołu strony zostaje.
  await hero.set({ logins: 31 })
  await hero.goto('/miasto')
  await expect(page.getByTestId('gold')).toBeVisible()
  await expect(page.getByText(INVITATION)).toHaveCount(0)
  await page.getByRole('contentinfo').getByRole('link', { name: 'Samouczek' }).click()
  await expect(page.getByText('Nie jesteś w trakcie wykonywania żadnej przygody!')).toBeVisible()
  await page.getByRole('button', { name: 'Samouczek' }).click()
  for (const [chapter, first] of [
    ['II. Tworzenie postaci', '1. Wstęp'],
    ['III. Interfejs gry', '1. Widok lokacji'],
  ] as const) {
    await follow(hero, [
      [NEXT, 'O czym chcesz się dowiedzieć?'],
      [chapter, first],
    ])
    await forfeit(hero)
    await confirm(hero)
    await expect(tale(hero)).toContainText('przekraczasz próg miasta')
    await finish(hero, '/miasto')
    await hero.goto('/zadanie')
    await page.getByRole('button', { name: 'Samouczek' }).click()
  }
})

test('samouczek pomaga już przy tworzeniu postaci', async ({ game }) => {
  const hero = await game.play({ ...FRESH, logins: 1, quests: ['tutorial', 'first-steps'] })
  await hero.goto('/kreator-postaci')
  await expect(hero.page.getByText(INVITATION)).toBeVisible()
  await hero.page.getByRole('button', { name: 'Rozpocznij przygodę' }).click()
  await expect(tale(hero)).toContainText('Witaj w naszym świecie!')
  await follow(hero, [[NEXT, 'O czym chcesz się dowiedzieć?']])
  await forfeit(hero)
  await confirm(hero)
  await expect(tale(hero)).toContainText('przekraczasz próg miasta')
  await hero.page.getByRole('button', { name: 'Zakończ przygodę' }).click()
  // Bez postaci nie ma jeszcze wstępu do miasta.
  await expect(hero.page).toHaveURL('/kreator-postaci')
})

test('nową postać poradnik wita sam, ale tylko raz', async ({ game }) => {
  const hero = await game.play({ logins: 1, quests: ['tutorial', 'first-steps'] })
  await hero.goto('/notatnik')
  await expect(hero.page).toHaveURL('/zadanie')
  await expect(hero.page.getByRole('heading', { name: 'Pierwsze kroki' })).toBeVisible()
  await expect(tale(hero)).toContainText('Ponieważ jesteś tu nowy')

  // Odświeżenie strony niczego nie zmienia, a zamknięcie okna potwierdzenia nie kończy zadania.
  await hero.page.reload()
  await forfeit(hero)
  await hero.page.getByRole('button', { name: 'Anuluj' }).click()
  expect(await inEncounter(game, hero)).toBe(true)
  await forfeit(hero)
  await confirm(hero)
  await finish(hero, '/miasto')
  await hero.goto('/notatnik')
  await expect(hero.page.getByText(INVITATION)).toBeVisible()
  await expect(hero.page).toHaveURL('/notatnik')

  // Kto sam przeczytał poradnik, tego gra nie wita drugi raz.
  const reader = await game.play({ logins: 1, quests: ['first-steps'] })
  await reader.goto('/notatnik')
  await expect(reader.page.getByText(INVITATION)).toBeVisible()
  await expect(reader.page).toHaveURL('/notatnik')
})

test('w trakcie zadania nie można robić nic innego, a rezygnacja je zamyka', async ({ game }) => {
  await openQuest(game, 'royal-envoy')
  const hero = await game.play({ quests: ['royal-envoy'], gold: 10 })
  await hero.goto('/notatnik')
  await expect(tale(hero)).toContainText('głos królewskiego wysłannika')
  await hero.goto('/trening')
  await hero.act('Trenuj', 'Najpierw dokończ to, co zacząłeś.', { confirm: true })
  await hero.page.getByRole('link', { name: 'Wróć do niej' }).click()
  await forfeit(hero)
  await confirm(hero)
  await expect(tale(hero)).toContainText('Uciekasz, ile sił w nogach')
  expect(await hasTaken(game, hero, 'royal-envoy')).toBe(true)
  await finish(hero, '/wiesci')
  await hero.goto('/notatnik')
  await expect(hero.page).toHaveURL('/notatnik')
})

test('zagadka ma trzy próby', async ({ game }) => {
  const hero = await game.play(HERO)
  const answer = hero.page.getByLabel('Twoja odpowiedź')
  await onTheBridge(game, hero, 'riddle')
  await hero.page.getByRole('button', { name: 'Wyślij' }).click()
  await expect(tale(hero)).toContainText('to pole nie może być puste')
  await answer.fill('trzy')
  await hero.act('Wyślij', 'To zła odpowiedź.')
  await expect(tale(hero)).toContainText('Próba 2 z 3')
  await hero.act('Wyślij', 'To zła odpowiedź.')
  await expect(tale(hero)).toContainText('Próba 3 z 3')
  await hero.page.getByRole('button', { name: 'Wyślij' }).click()
  await expect(tale(hero)).toContainText('Dziadek spycha Cię z mostu.')
  await finish(hero, '/miasto')

  await onTheBridge(game, hero, 'riddle')
  await answer.fill(' CZTERY ')
  await hero.page.getByRole('button', { name: 'Wyślij' }).click()
  await expect(tale(hero)).toContainText('czeka łasica')
})

test('walka w zadaniu: brak energii, zwycięstwo z awansem i ucieczka', async ({ game }) => {
  const hero = await game.play({ ...HERO, energy: 0.5, mana: 5 })
  await onTheBridge(game, hero, 'weasel')
  await hero.act('Walcz', 'Nie masz tyle energii')
  await hero.set({ energy: 10 })
  await hero.roll(...summoned(20, 2), ...summoned(30, 1))
  await hero.page.getByRole('button', { name: 'Walcz' }).click()
  await expect(hero.page).toHaveURL('/walka')
  expect((await hero.row()).energy).toBe(9)
  await hero.roll(...punch(30), ...punch(30))
  await move(hero, 'Normalny atak')
  // Dopiero gdy strona pokaże padłą łasicę, następny cios trafi w drugą.
  await expect(hero.section('Przeciwnicy').locator('[role=meter][aria-valuenow="0"]')).toHaveCount(1)
  await hero.act('Normalny atak', 'Zwycięstwo!')
  await hero.act(NEXT, 'Awansujesz o')
  await expect(hero.page).toHaveURL('/zadanie')
  await expect(tale(hero)).toContainText('Droga wolna.')
  await expect(tale(hero)).toContainText('Punkty magii +1')
  expect(await hero.row()).toMatchObject({ mana: 6 })
  await finish(hero, '/miasto')

  await onTheBridge(game, hero, 'weasel')
  await hero.page.getByRole('button', { name: 'Walcz' }).click()
  await expect(hero.page).toHaveURL('/walka')
  await hero.roll(1, 1)
  await hero.act('Uciekaj', 'Udało ci się uciec!')
  await hero.page.getByRole('button', { name: NEXT }).click()
  await expect(tale(hero)).toContainText('Uciekasz przed łasicą.')
})

test('przegrana walka w zadaniu prowadzi do innego zakończenia', async ({ game }) => {
  const hero = await game.play(HERO)
  await onTheBridge(game, hero, 'weasel')
  await hero.page.getByRole('button', { name: 'Walcz' }).click()
  await expect(hero.page).toHaveURL('/walka')
  await changeFight(game, hero, { points: 1 })
  await hero.set({ hp: 0 })
  await hero.act('Normalny atak', 'Giniesz w walce…')
  await hero.page.getByRole('button', { name: NEXT }).click()
  await expect(tale(hero)).toContainText('Łasica była silniejsza.')
  await finish(hero, '/uzdrowiciel')

  // Martwy nie stanie do walki, ale może z niej zrezygnować.
  await onTheBridge(game, hero, 'weasel')
  await hero.act('Walcz', 'Nie możesz walczyć, ponieważ jesteś martwy!')
  await forfeit(hero)
  await confirm(hero)
  await expect(tale(hero)).toContainText('Uciekasz, ile sił w nogach')
})

test('nieaktualna strona zadania nie przesuwa opowieści', async ({ game }) => {
  const hero = await game.play(HERO)
  const elsewhere = (node: string) =>
    saveEncounter(game.db, hero.id, {
      kind: 'quest',
      path: '/zadanie',
      state: { quest: 'trial', node, attempt: 1, changes: {} },
    })
  await onTheBridge(game, hero, 'weasel')
  await elsewhere('riddle')
  await hero.act('Walcz', 'Ta opowieść potoczyła się już dalej.')
  await expect(tale(hero)).toContainText('Cegła waży')
  await elsewhere('won')
  await hero.act('Rezygnuję z przygody', 'Ta przygoda dobiegła już końca.', { confirm: true })
  await expect(tale(hero)).toContainText('Droga wolna.')
  await elsewhere('riddle')
  await hero.act('Zakończ przygodę', 'Ta przygoda jeszcze trwa.')
  await expect(tale(hero)).toContainText('Cegła waży')
  await game.db.delete(game.schema.encounters).where(eq(game.schema.encounters.playerId, hero.id))
  await hero.act('Rezygnuję z przygody', 'Nie jesteś w trakcie wykonywania żadnej przygody!', {
    confirm: true,
  })
  await expect(tale(hero)).toHaveCount(0)
})

test('martwy, zajęty i pechowy nie spotykają zadań', async ({ game }) => {
  const quests = ['crumbling-wall', 'sewer-corridor', 'sewer-boulder']
  for (const quest of quests) await openQuest(game, quest)
  const hero = await game.play({ ...HERO, quests, hp: 0, logins: 30 })
  await hero.goto('/notatnik')
  await expect(hero.page.getByRole('heading', { name: 'Notatnik' })).toBeVisible()
  expect(await lookAround(game, hero, 'sewers')).toBeNull()
  await hero.goto('/zadanie')
  await hero.act('Samouczek', 'jesteś martwy')

  // Liczba logowań nie dzieli się przez wylosowaną; przy połowie szczęścia 51 to już za dużo.
  await hero.set({ hp: 10 })
  expect(await lookAround(game, hero, 'sewers', [7])).toBeNull()
  expect(await lookAround(game, hero, 'sewers', [15, 250, 51, 51])).toBeNull()
  expect(await lookAround(game, hero, 'forest')).toBeNull()
  expect(await inEncounter(game, hero)).toBe(false)
  // Drugie w kolejności zadanie dostaje własny rzut.
  expect(await lookAround(game, hero, 'sewers', [15, 250, 51, 50])).toBe('/zadanie')
  const { encounters } = game.schema
  const [row] = await game.db.select().from(encounters).where(eq(encounters.playerId, hero.id))
  expect(row).toMatchObject({ kind: 'quest', state: { quest: 'sewer-boulder', node: 'junk' } })
  expect(await lookAround(game, hero, 'sewers')).toBeNull()
})

test('adres strony nie wystarczy, by spotkać zadanie z drugiego końca krainy', async ({ game }) => {
  await openQuest(game, 'mine-gas')
  const hero = await game.play({ quests: ['mine-gas'] })
  await hero.goto('/kopalnia-gorska')
  await expect(hero.page.getByTestId('gold')).toBeVisible()
  await hero.goto('/miasto')
  expect(await inEncounter(game, hero)).toBe(false)
  await hero.set({ location: 'mountains' })
  await hero.goto('/kopalnia-gorska')
  await expect(hero.page).toHaveURL('/zadanie')
})

test('wędrówka po okolicy może się skończyć zadaniem, zanim zabierze energię', async ({ game }) => {
  await openQuest(game, 'beauty-contest', { place: 'beach' })
  const hero = await game.play({ ...HERO, quests: ['beauty-contest'], location: 'beach', energy: 5 })
  await hero.goto('/wyprawa')
  await hero.page.getByRole('textbox', { name: 'Ile energii przeznaczysz' }).fill('2')
  await hero.page.getByRole('button', { name: 'Wędruj' }).click()
  await expect(hero.page).toHaveURL('/zadanie')
  expect((await hero.row()).energy).toBe(5)
})
