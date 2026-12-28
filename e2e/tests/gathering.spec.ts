import { eq } from 'drizzle-orm'
import { expect, type Game, PASSWORD, type Session, test } from '../support/fixtures.ts'

const license = (game: Game, hero: Session, level: number) =>
  game.db.insert(game.schema.lumberLicences).values({ playerId: hero.id, level })
const deposit = (game: Game, hero: Session, kind: 'copper' | 'iron' | 'coal', amount: number) =>
  game.db.insert(game.schema.mineDeposits).values({ playerId: hero.id, deposit: kind, amount })
const depositsOf = async (game: Game, hero: Session) => {
  const { mineDeposits } = game.schema
  const rows = await game.db.select().from(mineDeposits).where(eq(mineDeposits.playerId, hero.id))
  return Object.fromEntries(rows.map((row) => [row.deposit, row.amount]))
}
const searchOf = async (game: Game, hero: Session) => {
  const { mineSearches } = game.schema
  const [row] = await game.db.select().from(mineSearches).where(eq(mineSearches.playerId, hero.id))
  return row
}

// --- las ---------------------------------------------------------------------------
test('wyrąb: drewno, złoto i przygniecenie drzewem', async ({ game }) => {
  const hero = await game.play({ location: 'forest', energy: 10, hp: 15 })
  await license(game, hero, 2)
  await hero.goto('/wyrab')
  const kinds = hero.page.getByLabel('Na jakim rodzaju drewna')
  await expect(kinds.getByRole('option')).toHaveText(['sosnowe', 'leszczynowe'])
  await kinds.selectOption('hazel')
  await hero.page.getByRole('textbox', { name: 'Ile energii' }).fill('5')
  // Leszczyna z najlepszym cięciem, sosna z najgorszym, 50 złota, drzewo za 10 obrażeń i nic.
  await hero.roll(5, 1, 20, 6, 0, 1, 7, 50, 8, 10, 1)
  await hero.act('Rąb drewno', 'Przeznaczyłeś na wyrąb lasu 5 energii.')
  await expect(hero.flash).toContainText('1 sztukę drewna sosnowego, 9 sztuk drewna z leszczyny')
  await expect(hero.flash).toContainText('50 sztuk złota, 0,2 do umiejętności drwalnictwo oraz 2 punkty')
  await expect(hero.flash).toContainText('Spadając, zadało Ci 10 obrażeń.')
  expect(await hero.row()).toMatchObject({ energy: 5, gold: 50, hp: 5, lumberjacking: 0.21, exp: 2 })
  expect(await hero.resources()).toMatchObject({ pine: 51, hazel: 9 })

  await hero.page.getByRole('textbox', { name: 'Ile energii' }).fill('2')
  await hero.roll(8, 16, 3)
  await hero.act('Rąb drewno', 'Niestety nic nie znalazłeś.')
  await expect(hero.flash).toContainText('Na szczęście zdążyłeś uniknąć przygniecenia')
  expect(await hero.row()).toMatchObject({ energy: 3, hp: 5 })
})

test('wyrąb: błogosławieństwo zdrowia szkodzi, a śmierć przerywa pracę', async ({ game }) => {
  const hero = await game.play({ location: 'forest', hp: 30, energy: 20, blessing: 'hp', blessingValue: 20 })
  await license(game, hero, 1)
  await hero.goto('/wyrab')
  await hero.page.getByRole('textbox', { name: 'Ile energii' }).fill('2')
  await hero.roll(8, 15, 8, 3)
  await hero.act('Rąb drewno', 'zadało Ci 18 obrażeń')
  await expect(hero.flash).toContainText('zabiera Ci jeszcze 2 punkty życia')
  expect(await hero.row()).toMatchObject({ hp: 10, blessing: null, blessingValue: 0, energy: 18 })

  await hero.page.getByRole('textbox', { name: 'Ile energii' }).fill('10')
  await hero.roll(8, 15, 0)
  await hero.act('Rąb drewno', 'Podczas rąbania drewna potknąłeś się')
  // Próba, której gracz nie przeżył, nic nie kosztuje.
  expect(await hero.row()).toMatchObject({ hp: 0, energy: 18 })
  await expect(hero.page.getByText('Nie możesz wyrąbywać drewna, ponieważ jesteś martwy!')).toBeVisible()
  await expect(hero.page.getByRole('button', { name: 'Rąb drewno' })).toHaveCount(0)
})

test('wyrąb wymaga licencji, energii i pobytu w lesie', async ({ game }) => {
  const hero = await game.play({ location: 'forest', energy: 3 })
  await hero.goto('/wyrab')
  await expect(hero.page.getByText('Nie masz licencji na wyrąb drewna w lesie!')).toBeVisible()
  await expect(hero.page.getByRole('link', { name: 'Tartaku' })).toHaveAttribute('href', '/tartak')
  await license(game, hero, 2)
  await hero.goto('/wyrab')
  await hero.page.getByLabel('Na jakim rodzaju drewna').selectOption('hazel')
  await hero.page.getByRole('textbox', { name: 'Ile energii' }).fill('4')
  await hero.act('Rąb drewno', 'Nie masz tyle energii!')
  await hero.goto('/wyrab')
  await hero.page.getByLabel('Na jakim rodzaju drewna').selectOption('hazel')
  await hero.page.getByRole('textbox', { name: 'Ile energii' }).fill('1')
  const { lumberLicences } = game.schema
  await game.db.update(lumberLicences).set({ level: 1 }).where(eq(lumberLicences.playerId, hero.id))
  await hero.act('Rąb drewno', 'Twoja licencja nie pozwala na wyrąb tego gatunku drzew.')
  await hero.set({ location: 'altara' })
  await hero.goto('/wyrab')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

// --- góry --------------------------------------------------------------------------
test('kopalnia w górach: minerały i złoto', async ({ game }) => {
  const hero = await game.play({ location: 'mountains', level: 4, energy: 5.5 })
  await hero.goto('/kopalnia-gorska')
  await expect(hero.page.getByText('Witaj w kopalniach Gór Migotliwych')).toBeVisible()
  // Prób jest najwyżej tyle, na ile starcza energii.
  await hero.page.getByRole('textbox', { name: 'Ile razy' }).fill('9')
  await hero.roll(5, 20, 6, 10, 7, 3, 9, 100, 4)
  await hero.act('Szukaj minerałów', 'Wybrałeś się na poszukiwanie minerałów 5 razy.')
  await expect(hero.flash).toContainText(
    'Zdobyłeś: 3 sztuki kryształów, 3 sztuki brył adamantium, 2 sztuki mithrilu, 103 sztuki złota, ' +
      '0,4 do umiejętności górnictwo oraz 8 punktów doświadczenia.',
  )
  expect(await hero.row()).toMatchObject({ energy: 0.5, gold: 103, mining: 0.41, exp: 8 })
  expect(await hero.resources()).toMatchObject({ crystal: 3, adamantium: 3, mithril: 52 })
  await hero.act('Szukaj minerałów', 'Wybrałeś się na poszukiwanie minerałów 0 razy.')
})

test('kopalnia w górach: zawały ranią, a w końcu zabijają', async ({ game }) => {
  const hero = await game.play({ location: 'mountains', hp: 15, energy: 20 })
  await hero.goto('/kopalnia-gorska')
  const dig = async (times: number, message: string, ...rolls: number[]) => {
    await hero.page.getByRole('textbox', { name: 'Ile razy' }).fill(String(times))
    await hero.roll(...rolls)
    await hero.act('Szukaj minerałów', message)
  }
  await dig(1, 'w porę odskoczyłeś', 10, 30)
  await dig(1, 'tracisz 6 punktów życia', 10, 6)
  expect(await hero.row()).toMatchObject({ hp: 9, energy: 18 })
  await hero.set({ blessing: 'hp', blessingValue: 5 })
  await dig(1, 'tracisz 7 punktów życia', 10, 7)
  // Błogosławieństwo dodaje życia na stałe.
  expect(await hero.row()).toMatchObject({ hp: 7, blessing: null })
  await dig(5, 'Niestety podczas kopania zawalił się strop', 10, 8, 0)
  expect(await hero.row()).toMatchObject({ hp: 0, energy: 17 })
  await expect(hero.page.getByText('ponieważ jesteś martwy!')).toBeVisible()
})

test('w kopalni nie pracują martwi ani nieobecni', async ({ game }) => {
  const hero = await game.play({ location: 'mountains' })
  await hero.goto('/kopalnia-gorska')
  await hero.page.getByRole('textbox', { name: 'Ile razy' }).fill('1')
  await hero.set({ hp: 0 })
  await hero.act('Szukaj minerałów', 'Nie możesz pracować w kopalni, ponieważ jesteś martwy!')
  await hero.set({ location: 'ardulith', hp: 5 })
  await hero.goto('/kopalnia-gorska')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

// --- kopalnie Agarakar -------------------------------------------------------------
test('wydobycie kończy się razem ze złożem', async ({ game }) => {
  const hero = await game.play({
    location: 'ardulith',
    level: 4,
    energy: 20,
    blessing: 'strength',
    blessingValue: 5,
  })
  await deposit(game, hero, 'iron', 5)
  await deposit(game, hero, 'coal', 500)
  await hero.goto('/kopalnia')
  await expect(hero.page.getByRole('row', { name: /Kopalnia żelaza/ })).toContainText('5')
  const digging = hero.section('Wydobywanie złóż')
  await hero.act('Wydobywaj', 'Wybierz kopalnię.')
  await digging.getByLabel('Kopalnia').selectOption('iron')
  await digging.getByRole('textbox', { name: 'Ile energii' }).fill('10')
  await hero.roll(20, 20)
  await hero.act('Wydobywaj', 'Przeznaczyłeś na wydobycie 2 energii. Zdobyłeś w zamian 5 sztuk rudy żelaza')
  await expect(hero.flash).toContainText('0,2 do umiejętności górnictwo oraz 4 punkty doświadczenia.')
  // Praca pod ziemią odbiera każde błogosławieństwo.
  expect(await hero.row()).toMatchObject({ energy: 18, mining: 0.21, exp: 4, blessing: null })
  expect((await hero.resources()).iron_ore).toBe(5)

  await digging.getByLabel('Kopalnia').selectOption('coal')
  await digging.getByRole('textbox', { name: 'Ile energii' }).fill('2')
  await hero.roll(10, 1)
  // 10 × (1 + 0,21/20) + 1 × (1 + 0,31/20 + 1/200) - 1 = 10,1.
  await hero.act('Wydobywaj', '11 sztuk brył węgla')
  expect(await depositsOf(game, hero)).toEqual({ iron: 0, coal: 489 })
})

test('wydobycia odmawia bez energii, życia i złóż', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith', energy: 2 })
  await hero.goto('/kopalnia')
  await expect(hero.section('Wydobywanie złóż')).toContainText('Nie masz teraz złóż')
  await deposit(game, hero, 'copper', 50)
  await hero.goto('/kopalnia')
  const digging = hero.section('Wydobywanie złóż')
  await digging.getByLabel('Kopalnia').selectOption('copper')
  await digging.getByRole('textbox', { name: 'Ile energii' }).fill('3')
  await hero.act('Wydobywaj', 'Nie masz tyle energii!')
  await digging.getByRole('textbox', { name: 'Ile energii' }).fill('1')
  await hero.set({ hp: 0 })
  await hero.act('Wydobywaj', 'Nie możesz kopać, ponieważ jesteś martwy!')
  await hero.set({ hp: 5 })
  await hero.goto('/kopalnia')
  await digging.getByLabel('Kopalnia').selectOption('copper')
  await digging.getByRole('textbox', { name: 'Ile energii' }).fill('1')
  await game.db.delete(game.schema.mineDeposits).where(eq(game.schema.mineDeposits.playerId, hero.id))
  await hero.act('Wydobywaj', 'Nie ma złóż w tej kopalni!')
})

test('zlecenie dla geologa kosztuje złoto i minerały', async ({ game }) => {
  const hero = await game.play({
    location: 'ardulith',
    gold: 2910,
    resources: { mithril: 50, adamantium: 10, crystal: 20 },
  })
  await hero.goto('/kopalnia')
  const office = hero.section('Poszukiwanie złóż')
  await office.getByLabel('Przyślijcie').selectOption('3')
  await expect(office).toContainText('Należy się 2 911 sztuk złota, 5 mithrilu, 11 adamantium i 5 kryształu')
  await hero.act(
    'Zapłać',
    'nie masz wystarczającej ilości sztuk: złota, potrzeba 2 911; adamantium, potrzeba 11.',
  )
  await hero.set({ gold: 3000 })
  await hero.give('adamantium', 10)
  await hero.act(
    'Zapłać',
    'Wydałeś geologowi polecenie poszukiwania złóż miedzi. Dostaniesz 3 raporty, codziennie.',
  )
  expect(await searchOf(game, hero)).toMatchObject({
    deposit: 'copper',
    interval: 1,
    daysLeft: 1,
    reportsLeft: 3,
  })
  expect((await hero.row()).gold).toBe(89)
  expect(await hero.resources()).toMatchObject({ mithril: 45, adamantium: 9, crystal: 15 })
  await expect(office).toContainText('Ekipa jeszcze szuka złóż miedzi')
  await expect(office).toContainText('Wyślą Tobie jeszcze 3 raporty. Najbliższy za 1 dzień')
})

test('geolog obsługuje jedno zlecenie naraz', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith', gold: 10_000 })
  await hero.goto('/kopalnia')
  const pay = hero.page.getByRole('button', { name: 'Zapłać' })
  await expect(pay).toBeVisible()
  await game.db
    .insert(game.schema.mineSearches)
    .values({ playerId: hero.id, deposit: 'tin', interval: 3, daysLeft: 2, reportsLeft: 1 })
  await hero.act(pay, 'Twój geolog jest zajęty jeszcze przez 2 dni.')
  expect((await hero.row()).gold).toBe(10_000)
})

test('rozmowa z krasnoludem prowadzącym kapownik', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith' })
  const search = { playerId: hero.id, deposit: 'tin', interval: 2, daysLeft: 1, reportsLeft: 2 } as const
  await game.db.insert(game.schema.mineSearches).values(search)
  await hero.goto('/kopalnia')
  await hero.act('Aha.', 'Krasnolud wrócił do swoich spraw.')
  await hero.act('Co sądzisz o leśnych elfach?', 'To samo co o teściowej.')
  await hero.act('Panie szanowny, co z tym Oro?', 'Stołki co chwilę mają nowy tyłek do trzymania')
  await hero.act('Cuchniesz jak opasła świnia, umyj się!', 'wyprowadziło Cię za drzwi')
  await expect(hero.page).toHaveURL(/\/miasto$/)
  await hero.goto('/kopalnia')
  await hero.act('Chciałem odwołać geologów z poszukiwań.', 'Zapomnij, że oddamy pieniądze!')
  expect(await searchOf(game, hero)).toBeUndefined()
  await expect(hero.page.getByRole('button', { name: 'Zapłać' })).toBeVisible()
})

test('kopalnie są tylko w Agarakar', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/kopalnia')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

// --- praca i przytułek -------------------------------------------------------------
test('praca dla miasta', async ({ game }) => {
  const hero = await game.play({ level: 5, energy: 4 })
  await hero.goto('/oczyszczanie-miasta')
  await expect(hero.page.getByRole('heading', { name: 'Oczyszczanie miasta' })).toBeVisible()
  await expect(hero.page.getByText('za każdy pełny mogę zaoferować Ci 35 sztuk złota.')).toBeVisible()
  await hero.page.getByRole('textbox', { name: 'Ile razy' }).fill('5')
  await hero.act('Pracuj', 'Nie masz tyle energii, aby pracować.')
  await hero.page.getByRole('textbox', { name: 'Ile razy' }).fill('3')
  await hero.act('Pracuj', 'Podczas pracy zużyłeś 3 energii i zarobiłeś 105 sztuk złota.')
  await hero.page.getByRole('textbox', { name: 'Ile razy' }).fill('0,5')
  await hero.act('Pracuj', 'Podczas pracy zużyłeś 0,5 energii i zarobiłeś 18 sztuk złota.')
  expect(await hero.row()).toMatchObject({ energy: 0.5, gold: 123 })
  // Strona musi najpierw odświeżyć stan postaci, inaczej zauważy śmierć i zabierze przycisk przed kliknięciem.
  await expect(hero.page.getByTestId('gold')).toHaveText('123')
  await hero.set({ hp: 0 })
  await hero.act('Pracuj', 'Nie możesz pracować, ponieważ jesteś martwy!')
  await expect(hero.page.getByRole('button', { name: 'Pracuj' })).toHaveCount(0)
  for (const [location, title, text] of [
    ['ardulith', 'Podziemna wartownia', 'pracę strażnika podziemi'],
    ['town3', 'Łajba', 'Wypływamy na połów ryb'],
  ] as const) {
    await hero.set({ location, hp: 5 })
    await hero.goto('/oczyszczanie-miasta')
    await expect(hero.page.getByRole('heading', { name: title })).toBeVisible()
    await expect(hero.page.getByText(text)).toBeVisible()
  }
  await hero.set({ location: 'forest' })
  await hero.goto('/oczyszczanie-miasta')
  await expect(hero.page.getByRole('alert')).toContainText('Nie znajdujesz się w mieście.')
})

test('przytułek: nocleg wylogowuje, a śpiącego budzi dopiero logowanie', async ({ game }) => {
  const hero = await game.play({ level: 3, gold: 149 })
  await hero.goto('/przytulek')
  await expect(hero.page.getByText('To będzie kosztować. Dla Ciebie… 150 sztuk złota.')).toBeVisible()
  await hero.act('Odpocznij', 'Nie masz takiej ilości pieniędzy!')
  await hero.set({ gold: 200 })
  await hero.page.getByRole('button', { name: 'Odpocznij' }).click()
  await expect(hero.page.getByRole('link', { name: 'Logowanie' })).toBeVisible()
  expect(await hero.row()).toMatchObject({ gold: 50, asleep: true, lastSeenAt: null })
  const { sessions } = game.schema
  expect(await game.db.select().from(sessions).where(eq(sessions.playerId, hero.id))).toHaveLength(0)

  await hero.goto('/logowanie')
  await hero.page.getByLabel('E-mail').fill((await hero.row()).email)
  await hero.page.getByLabel('Hasło').fill(PASSWORD)
  await hero.page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(hero.page.getByTestId('gold')).toBeVisible()
  expect((await hero.row()).asleep).toBe(false)

  await hero.set({ location: 'town3' })
  await hero.goto('/przytulek')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})
