import { eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

/** Klan gracza z ukończonym budynkiem felczera. */
async function joinFeldsherTribe(game: Game, hero: Session) {
  const { tribes, tribeMembers, tribeBuildings } = game.schema
  const [tribe] = await game.db
    .insert(tribes)
    .values({ name: `Klan ${hero.name}`, ownerId: hero.id })
    .returning()
  await game.db.insert(tribeMembers).values({ playerId: hero.id, tribeId: tribe!.id, active: true })
  await game.db.insert(tribeBuildings).values({ tribeId: tribe!.id, type: 'feldsher', finished: true })
}

test('uzdrowiciel leczy w całości i po kawałku', async ({ game }) => {
  const hero = await game.play({ hp: 10, maxHp: 50, gold: 100 })
  await hero.goto('/uzdrowiciel')
  await expect(hero.section('Pełne leczenie')).toContainText('kosztowało 120 sztuk złota')
  await hero.act('Uzdrów mnie', 'Nie stać cię na leczenie. Potrzebujesz 120 sztuk złota.')
  // Formularz podpowiada tyle punktów, na ile gracza stać.
  const points = hero.page.getByLabel('Ile punktów życia', { exact: true })
  await expect(points).toHaveValue('33')
  await points.fill('41')
  await hero.act('Ulecz', 'Brakuje ci tylko 40 punktów życia.')
  await points.fill('10')
  await hero.act('Ulecz', 'Uleczyłeś 10 punktów życia.')
  expect(await hero.row()).toMatchObject({ hp: 20, gold: 70 })

  await hero.set({ gold: 1000 })
  await hero.act('Uzdrów mnie', 'Jesteś kompletnie wyleczony.')
  expect(await hero.row()).toMatchObject({ hp: 50, gold: 910 })
  await expect(hero.page.getByText('Nie marnuj mojego czasu!')).toBeVisible()

  // Strona sprzed uleczenia.
  await hero.set({ hp: 49 })
  await hero.goto('/uzdrowiciel')
  await expect(hero.section('Pełne leczenie')).toBeVisible()
  await hero.set({ hp: 50 })
  await hero.act('Uzdrów mnie', 'Nie marnuj mojego czasu!')
})

test('klanowy felczer obniża cenę o połowę', async ({ game }) => {
  const hero = await game.play({ hp: 10, maxHp: 21, gold: 100, gender: 'female' })
  await joinFeldsherTribe(game, hero)
  await hero.goto('/uzdrowiciel')
  await expect(hero.section('Pełne leczenie')).toContainText('twój klan ma zniżkę na leczenie')
  await expect(hero.section('Częściowe leczenie')).toContainText('zapłacisz 1,5 sztuk złota')
  await hero.act('Uzdrów mnie', 'Jesteś kompletnie wyleczona.')
  expect(await hero.row()).toMatchObject({ hp: 21, gold: 83 })
})

test('wskrzeszenie kosztuje złoto i doświadczenie', async ({ game }) => {
  const hero = await game.play({ hp: 0, maxHp: 50, level: 2, exp: 101, gold: 100 })
  await hero.goto('/uzdrowiciel')
  await expect(hero.section('Wskrzeszenie')).toContainText('kosztowało 150 sztuk złota')
  await hero.act('Wskrześ mnie', 'Nie możesz zostać wskrzeszony. Potrzebujesz 150 sztuk złota.')
  await hero.set({ gold: 200 })
  await hero.act('Wskrześ mnie', 'Zostałeś wskrzeszony, ale straciłeś 3 Punktów Doświadczenia.')
  expect(await hero.row()).toMatchObject({ hp: 50, gold: 50, exp: 98 })

  await hero.set({ hp: 0, gold: 150, resurrectionCharm: 2 })
  await hero.goto('/uzdrowiciel')
  await expect(hero.page.getByText('Jesteś pod wpływem mikstury wskrzeszenia.')).toBeVisible()
  await hero.act('Wskrześ mnie', 'Zostałeś wskrzeszony bez utraty Punktów Doświadczenia.')
  expect(await hero.row()).toMatchObject({ hp: 50, gold: 0, exp: 98, resurrectionCharm: 0 })
})

test('uzdrowiciel nie myli żywych z martwymi', async ({ game }) => {
  const hero = await game.play({ hp: 0, maxHp: 50, gold: 1000 })
  await hero.goto('/uzdrowiciel')
  await expect(hero.section('Wskrzeszenie')).toBeVisible()
  await hero.set({ hp: 5 })
  await hero.act('Wskrześ mnie', 'Nie potrzebujesz wskrzeszenia!')
  await expect(hero.section('Pełne leczenie')).toBeVisible()
  await hero.set({ hp: 0 })
  await hero.act('Uzdrów mnie', 'Musisz być wskrzeszony, nie uleczony!')
  await hero.set({ location: 'forest' })
  await hero.goto('/uzdrowiciel')
  await expect(hero.page.getByRole('alert')).toContainText('Nie znajdujesz się w mieście.')
})

test('szkolenie zamienia energię na cechy zależnie od rasy i klasy', async ({ game }) => {
  const hero = await game.play({ race: 'elf', class: 'mage', energy: 35, agility: 10, willpower: 10 })
  await hero.goto('/trening')
  await expect(hero.page.getByText('Witaj w Akademii Umiejętności.')).toBeVisible()
  const prices = hero.page.getByRole('list', { name: 'Cennik' })
  await expect(prices).toContainText('10 energii za 0,67 siły')
  await expect(prices).toContainText('10 energii za 1,2 zręczności')
  await hero.page.getByLabel('Cecha').selectOption('agility')
  await hero.page.getByLabel('Ile razy', { exact: true }).fill('3')
  await hero.page.getByRole('button', { name: 'Trenuj' }).click()
  await expect(hero.page.getByRole('dialog')).toContainText(
    'Koszt treningu: 30 energii. Zyskasz 3,6 zręczności.',
  )
  await hero.page.getByRole('button', { name: 'Potwierdź' }).click()
  await expect(hero.flash).toContainText('Zyskujesz 3,6 zręczności.')
  expect(await hero.row()).toMatchObject({ energy: 5, agility: 13.6 })

  await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
  await hero.act('Trenuj', 'Nie masz wystarczającej ilości energii.', { confirm: true })
  await hero.set({ hp: 0, energy: 20 })
  await hero.act('Trenuj', 'Nie możesz się szkolić, ponieważ jesteś martwy!', { confirm: true })
  await hero.page.getByLabel('Ile razy', { exact: true }).fill('')
  await hero.act('Trenuj', /./)
  expect(await hero.row()).toMatchObject({ energy: 20, agility: 13.6 })

  await hero.set({ location: 'ardulith', hp: 5 })
  await hero.goto('/trening')
  await expect(hero.page.getByText('Uniwersytet imienia Agarakara')).toBeVisible()
  await hero.set({ location: 'town3' })
  await hero.goto('/trening')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

test('Astralne Punkty rozwijają cechy, a młody gracz może je odzyskać', async ({ game }) => {
  const hero = await game.play({ ap: 10, age: 3, energy: 20 })
  // Trening zostaje w kościach także po odzyskaniu punktów.
  await hero.goto('/trening')
  await hero.act('Trenuj', 'Zyskujesz 0,86 siły.', { confirm: true })
  await hero.act('Trenuj', 'Zyskujesz 0,86 siły.', { confirm: true })

  await hero.goto('/punkty-astralne')
  await expect(hero.page.getByTestId('ap')).toHaveText('10')
  await expect(hero.page.getByText('+2,65 wytrzymałości za 1 AP')).toBeVisible()
  await hero.act('Dodaj', 'Nie zostały przydzielone żadne Astralne Punkty!')
  await hero.page.getByLabel('Siła', { exact: true }).fill('8')
  await hero.page.getByLabel('Wytrzymałość').fill('3')
  await hero.act('Dodaj', 'Nie posiadasz tylu Astralnych Punktów!')
  await hero.page.getByLabel('Wytrzymałość').fill('2')
  await hero.act('Dodaj', 'Zyskujesz: 20 siły, 5,3 wytrzymałości.')
  expect(await hero.row()).toMatchObject({ ap: 0, strength: 24.72, endurance: 8.3 })
  await expect(hero.page.getByText('Nie posiadasz żadnych AP do rozdysponowania!')).toBeVisible()

  await hero.act('Odzyskaj AP', 'Odzyskałeś 10 Astralnych Punktów. Posiadasz teraz łącznie 10 AP', {
    confirm: true,
  })
  expect(await hero.row()).toMatchObject({ ap: 10, strength: 4.72, endurance: 3 })
  await hero.act('Odzyskaj AP', 'Nie możesz odzyskać więcej AP!', { confirm: true })

  await hero.goto('/punkty-astralne')
  await expect(hero.page.getByRole('button', { name: 'Odzyskaj AP' })).toBeVisible()
  await hero.set({ age: 4 })
  await hero.act('Odzyskaj AP', 'Wyrosłeś już z tej zabawki!', { confirm: true })
  await expect(hero.page.getByRole('button', { name: 'Odzyskaj AP' })).toHaveCount(0)
})

test('restart postaci czyści historię walk i księgę czarów, ale pamięta treningi', async ({ game }) => {
  const { hooks: combat } = await import('@orodlin/server/modules/combat/hooks')
  const { hooks: magic } = await import('@orodlin/server/modules/magic/hooks')
  const hero = await game.play({ class: 'mage' })
  const { trainedStats, fightLogs, playerSpells } = game.schema
  await game.db.insert(trainedStats).values({ playerId: hero.id, stat: 'speed', amount: 1 })
  await game.db.insert(fightLogs).values({ ownerId: hero.id, attackerId: hero.id, winner: 'none' })
  await game.db.insert(playerSpells).values({ playerId: hero.id, spellId: 16 })
  await hero.goto('/historia-walk')
  await expect(hero.page.getByRole('table', { name: 'Walki' })).toContainText(
    'walka nie została rozstrzygnięta',
  )

  await game.db.transaction(async (tx) => {
    await combat.resetPlayer!(tx, hero.id, false)
    await magic.resetPlayer!(tx, hero.id, false)
  })
  await hero.goto('/historia-walk')
  await expect(hero.page.getByText('Nie ma tu jeszcze żadnej walki.')).toBeVisible()
  await hero.goto('/ksiega-czarow')
  await expect(hero.section('Czary bojowe')).toContainText('Nie masz w księdze takich czarów.')
  expect(await game.db.select().from(trainedStats).where(eq(trainedStats.playerId, hero.id))).toHaveLength(1)
})
