import { and, eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const pack = (game: Game, hero: Session) =>
  game.db.select().from(game.schema.items).where(eq(game.schema.items.ownerId, hero.id))
const row = (hero: Session, name: string | RegExp) => hero.page.getByRole('row', { name })

test('zakupy u zbrojmistrza', async ({ game }) => {
  const hero = await game.play({ gold: 350 })
  await hero.goto('/zbrojmistrz')
  await hero.page.getByLabel('Ile sztuk').fill('3')
  const sword = row(hero, /Krótki miecz z miedzi/)
  await hero.act('Kup', 'Zapłaciłeś 300 sztuk złota i kupiłeś za to 3 szt. Krótki miecz z miedzi', {
    within: sword,
  })
  expect(await pack(game, hero)).toMatchObject([
    { name: 'Krótki miecz z miedzi', amount: 3, value: 75, durability: 40, place: 'backpack' },
  ])
  await hero.act('Kup', 'Nie stać Cię na to!', { within: sword })
  await hero.page.getByLabel('Ile sztuk').fill('')
  await hero.act('Kup', 'Podaj liczbę większą od zera', { within: sword })
  await expect(hero.page.getByRole('button', { name: 'Ukradnij' })).toHaveCount(0)
})

test('zbroje, hełmy, nagolenniki i tarcze u płatnerza', async ({ game }) => {
  const hero = await game.play({ gold: 500, location: 'ardulith' })
  await hero.goto('/platnerz')
  await hero.act('Kup', 'Anima z miedzi', { within: row(hero, /Anima z miedzi/) })
  for (const [tab, name] of [
    ['Hełmy', 'Kolczy czepiec z miedzi'],
    ['Nagolenniki', 'Ochraniacze kolcze z miedzi'],
    ['Tarcze', 'Mały puklerz z miedzi'],
  ] as const) {
    await hero.page.getByRole('button', { name: tab }).click()
    await hero.act('Kup', name, { within: row(hero, name) })
  }
  expect((await pack(game, hero)).map((item) => item.type).sort()).toEqual([
    'armor',
    'helmet',
    'legs',
    'shield',
  ])
  expect((await hero.row()).gold).toBe(0)
})

test('łuki i strzały u fleczera', async ({ game }) => {
  const hero = await game.play({ gold: 1000 })
  const master = await game.createPlayer({ shooting: Date.now() })
  await hero.goto('/fleczer')
  await expect(hero.page.getByText(`to przecież ${master.name}, najlepszy strzelec`)).toBeVisible()
  await hero.act('Kup', 'Łuk ćwiczebny z leszczyny', { within: row(hero, /Łuk ćwiczebny/) })
  await hero.page.getByRole('button', { name: 'Strzały' }).click()
  const arrows = row(hero, /Strzały ćwiczebne/)
  await hero.page.getByLabel('Ile sztuk').fill('2')
  await hero.act('Kup', 'Zapłaciłeś 260 sztuk złota i kupiłeś za to 70 szt.', { within: arrows })
  await hero.page.getByLabel('Kupuję').selectOption('arrow')
  await hero.page.getByLabel('Ile sztuk').fill('40')
  await hero.act('Kup', 'Zapłaciłeś 160 sztuk złota i kupiłeś za to 40 szt.', { within: arrows })
  expect((await hero.row()).gold).toBe(1000 - 100 - 260 - 160)
  const items = await pack(game, hero)
  expect(items.find((item) => item.type === 'bow')).toMatchObject({ twoHanded: true, value: 75 })
  const quivers = items.filter((item) => item.type === 'arrows').map((i) => [i.amount, i.durability, i.value])
  expect(quivers.sort()).toEqual([
    [1, 5, 98],
    [3, 35, 98],
  ])
})

test('sklepów z ekwipunkiem nie ma w Pirackiej Przystani', async ({ game }) => {
  const hero = await game.play({ location: 'town3' })
  for (const path of ['/zbrojmistrz', '/platnerz', '/fleczer', '/apteka', '/sklep-jubilera']) {
    await hero.goto(path)
    await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
  }
})

test('udana kradzież ze sklepu', async ({ game }) => {
  const hero = await game.play({
    class: 'rogue',
    level: 5,
    energy: 10,
    robbery: 10,
    blessing: 'agility',
    blessingValue: 3,
  })
  await hero.goto('/zbrojmistrz')
  const sword = row(hero, /Krótki miecz z miedzi/)
  await hero.roll(1)
  await hero.act('Ukradnij', 'Wyniosłeś stamtąd Krótki miecz z miedzi', { within: sword })
  expect(await pack(game, hero)).toMatchObject([{ name: 'Krótki miecz z miedzi', value: 1, amount: 1 }])
  expect(await hero.row()).toMatchObject({ energy: 8.5, robbery: 10.4, blessing: null, location: 'altara' })

  await hero.goto('/fleczer')
  await hero.page.getByRole('button', { name: 'Strzały' }).click()
  await hero.roll(1)
  await hero.act('Ukradnij', 'Wyniosłeś stamtąd Strzały ćwiczebne', {
    within: row(hero, /Strzały ćwiczebne/),
  })
  expect((await pack(game, hero)).find((item) => item.type === 'arrows')).toMatchObject({
    amount: 1,
    durability: 35,
    value: 1,
  })
})

test('nieudana kradzież kończy się w lochach', async ({ game }) => {
  const hero = await game.play({ class: 'rogue', level: 11, energy: 10, location: 'ardulith' })
  const { jailSentences, rogueEscapes } = game.schema
  await game.db
    .insert(rogueEscapes)
    .values({ playerId: hero.id, attempts: 1, successes: 1, rememberedResets: 4, unservedResets: 6 })
  await hero.goto('/platnerz')
  await hero.roll(100)
  await hero.act('Ukradnij', 'znalazłeś się w lochach', { within: row(hero, /Anima z miedzi/) })
  expect(await hero.row()).toMatchObject({ location: 'jail', energy: 8.5, robbery: 0.051 })
  const [sentence] = await game.db.select().from(jailSentences).where(eq(jailSentences.playerId, hero.id))
  // Dwa resety za kradzież oraz siedem za niedawną ucieczkę.
  expect(sentence).toMatchObject({ duration: 9, bail: 11_000, canEscape: true })
  expect(sentence!.verdict).toContain('Agarakar')
  await expect(hero.page).toHaveURL('/lochy')
  await hero.goto('/ekwipunek')
  await expect(hero.page.getByTestId('unread-log')).toHaveText('1')
})

test('kradzież wymaga sił, życia i odpowiedniej profesji', async ({ game }) => {
  const hero = await game.play({ class: 'rogue', energy: 1 })
  await hero.goto('/zbrojmistrz')
  const sword = row(hero, /Krótki miecz z miedzi/)
  await expect(sword).toContainText('nikła szansa, 1,5 energii')
  // Strona pamięta jeszcze dawną profesję, ale serwer sprawdza ją ponownie.
  await hero.set({ class: 'warrior' })
  await hero.act('Ukradnij', 'Tylko łotrzyk potrafi', { within: sword })
  await expect(hero.page.getByRole('button', { name: 'Ukradnij' })).toHaveCount(0)
  await hero.set({ class: 'rogue' })
  await hero.goto('/zbrojmistrz')
  await hero.act('Ukradnij', 'Jesteś zbyt zmęczony', { within: sword })
  await hero.set({ energy: 50, hp: 0 })
  await hero.act('Ukradnij', 'ponieważ jesteś martwy', { within: sword })
})

test('apteka sprzedaje mikstury do wyczerpania zapasu', async ({ game }) => {
  const hero = await game.play({ gold: 400 })
  await hero.goto('/apteka')
  const potion = row(hero, /^bardzo słaba mikstura z Nutari/)
  await hero.page.getByLabel('Ile sztuk').fill('4')
  await hero.act('Kup', 'Zapłaciłeś 240 sztuk złota i kupiłeś za to 4 szt.', { within: potion })
  await hero.act('Kup', 'Nie stać Cię na tyle mikstur!', { within: potion })
  await hero.page.getByLabel('Ile sztuk').fill('1000000')
  await hero.act('Kup', 'Nie ma tyle mikstur w sklepie!', { within: potion })
  const { potions } = game.schema
  const owned = await game.db
    .select()
    .from(potions)
    .where(and(eq(potions.ownerId, hero.id), eq(potions.type, 'mana')))
  expect(owned).toMatchObject([{ name: 'bardzo słaba mikstura z Nutari', amount: 4, power: 20 }])

  const elsewhere = await game.play({ location: 'ardulith' })
  await elsewhere.goto('/apteka')
  await expect(elsewhere.page.getByText('Servalon')).not.toHaveCount(0)
})

test('jubiler ma ograniczony zapas pierścieni', async ({ game }) => {
  const hero = await game.play({ gold: 1000 })
  const { ringStock } = game.schema
  const enduranceRing = eq(ringStock.name, 'pierścień nowicjusza wytrzymałości')
  await game.db.update(ringStock).set({ amount: 28 }).where(enduranceRing)
  await hero.goto('/sklep-jubilera')
  const ring = row(hero, /nowicjusza wytrzymałości/)
  await hero.act('Kup', 'Kupiłeś pierścień nowicjusza wytrzymałości za 500', { within: ring })
  await expect(ring).toContainText('27')
  await game.db.update(ringStock).set({ amount: 0 }).where(enduranceRing)
  await hero.act('Kup', 'Niestety nie ma tego pierścienia na składzie', { within: ring })
  await hero.act('Kup', 'Kupiłeś', { within: row(hero, /nowicjusza szybkości/) })
  await hero.act('Kup', 'Nie masz tylu pieniędzy', { within: ring })
  expect((await pack(game, hero)).map((item) => [item.type, item.power, item.value])).toEqual([
    ['ring', 1, 50],
    ['ring', 1, 50],
  ])
})
