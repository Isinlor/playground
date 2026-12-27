import { addAstralPlan } from '@orodlin/server/core/inventory'
import { behindBack, choose, fill, givePlans, itemsOf } from '../support/crafting.ts'
import { expect, test } from '../support/fixtures.ts'

const JEWELLER = {
  location: 'ardulith',
  class: 'artisan',
  level: 50,
  jewelling: 100,
  strength: 100,
  speed: 100,
} as const
const PLAIN = { name: 'pierścień', type: 'ring', minLevel: 1, power: 0, value: 3 } as const

test('plany pierścieni z premią są tylko dla rzemieślników', async ({ game }) => {
  const warrior = await game.play({ location: 'ardulith', gold: 5000 })
  await warrior.goto('/jubiler')
  await warrior.page.getByRole('link', { name: 'Możesz go kupić na miejscu' }).click()
  await expect(warrior.page.getByRole('cell', { name: 'Tylko dla rzemieślników' })).toHaveCount(14)
  await warrior.act('Kup', 'Zapłaciłeś 50 sztuk złota i kupiłeś za to nowy plan przedmiotu: pierścień.')

  const artisan = await game.play({ ...JEWELLER, gold: 1100 })
  await artisan.goto('/jubiler/plany')
  const row = (name: string) => artisan.page.getByRole('row').filter({ hasText: name })
  await artisan.act('Kup', 'nowy plan przedmiotu: pierścień ucznia.', { within: row('pierścień ucznia') })
  expect((await artisan.row()).gold).toBe(100)
  await behindBack(artisan, row('pierścień nowicjusza'), () => artisan.set({ class: 'warrior' }))
  await artisan.act('Kup', 'Tylko rzemieślnik może kupić ten plan!', { within: row('pierścień nowicjusza') })
})

test('zwykłe pierścienie', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith', level: 50, jewelling: 0.5, energy: 10 })
  await givePlans(game, hero.id, 'jeweller', 'pierścień')
  await hero.give('adamantium', 4)
  await hero.goto('/jubiler')
  await fill(hero, 'Liczba prób', 3)
  // Szansa wynosi 50%.
  await hero.roll(50, 51, 1)
  await hero.act('Wykonuj', 'Wykonałeś zwykłe pierścienie: 2. Zdobywasz 2 PD')
  await expect(hero.page.getByText('Gotowych pierścieni w plecaku: 2')).toBeVisible()
  expect(await itemsOf(game, hero.id)).toMatchObject([{ ...PLAIN, amount: 2 }])
  expect(await hero.row()).toMatchObject({ energy: 7, jewelling: 0.53 })

  await fill(hero, 'Liczba prób', 2)
  await hero.act('Wykonuj', 'Nie masz tyle brył adamantium.')
  await hero.page.getByRole('button', { name: /Liczba prób: wszystko \(1\)/ }).click()
  await hero.roll(100)
  await hero.act('Wykonuj', 'niestety nie udało się')
  await hero.give('adamantium', 7)
  await fill(hero, 'Liczba prób', 7)
  await hero.act('Wykonuj', 'Nie masz tyle energii.')
  await hero.set({ hp: 0 })
  await hero.act('Wykonuj', 'jesteś martwy')
})

test('artefakty z wybraną i losową cechą', async ({ game }) => {
  const hero = await game.play({
    ...JEWELLER,
    energy: 100,
    resources: { adamantium: 200, crystal: 100, meteor: 50 },
  })
  await givePlans(game, hero.id, 'jeweller', 'pierścień', 'pierścień adepta', 'pierścień mistrza')
  await hero.giveItem(PLAIN, { amount: 3 })
  await hero.goto('/jubiler/artefakty')
  await choose(hero, 'Pierścień', 'pierścień adepta')
  await expect(hero.page.getByText('Jedna próba: zwykły pierścień, 20 energii')).toBeVisible()
  await choose(hero, 'Premia do cechy', 'siły')
  await fill(hero, 'Energia do zużycia', 45)
  await hero.roll(1, 60, 100)
  await hero.act('Wykonuj', 'Wykonałeś 1 szt. pierścień adepta siły (+19).')
  await expect(hero.flash).toContainText('1 200 PD')
  expect(await itemsOf(game, hero.id)).toMatchObject([
    { name: 'pierścień', amount: 1 },
    { name: 'pierścień adepta siły', power: 17 + 2, minLevel: 10, value: 13 },
  ])
  // Pobiera się tylko energię zużytą na całe próby.
  expect((await hero.row()).energy).toBe(60)
  expect(await hero.resources()).toMatchObject({ adamantium: 180, crystal: 90, meteor: 44 })

  await choose(hero, 'Pierścień', 'pierścień mistrza')
  await expect(hero.page.getByText('jej wybór wymaga 280 poziomu jubilerstwa')).toBeVisible()
  await choose(hero, 'Pierścień', 'pierścień adepta')
  await choose(hero, 'Premia do cechy', 'losowa')
  await fill(hero, 'Energia do zużycia', 20)
  // Cecha 4 = szybkość.
  await hero.roll(4, 96)
  await hero.act('Wykonuj', 'Próbowałeś wykonać pierścień adepta szybkości, niestety nie udało się')
  await fill(hero, 'Energia do zużycia', 20)
  await hero.act('Wykonuj', 'Nie masz tylu pierścieni.')
  await hero.set({ energy: 10 })
  await hero.act('Wykonuj', 'Nie masz tyle energii.')
})

test('artefakt na raty', async ({ game }) => {
  const hero = await game.play({
    ...JEWELLER,
    energy: 30,
    resources: { adamantium: 10, crystal: 5, meteor: 3 },
  })
  await givePlans(game, hero.id, 'jeweller', 'pierścień adepta')
  await hero.giveItem(PLAIN)
  await hero.goto('/jubiler/artefakty')
  await choose(hero, 'Pierścień', 'pierścień adepta')
  await choose(hero, 'Premia do cechy', 'szybkości')
  await fill(hero, 'Energia do zużycia', 5)
  await hero.act('Wykonuj', 'Pracowałeś nad pierścień adepta szybkości, zużywając 5 energii')
  expect(await itemsOf(game, hero.id)).toEqual([])
  expect(await hero.resources()).toMatchObject({ adamantium: 0, crystal: 0, meteor: 0 })
  // Zaczęty artefakt widać też przy reliktach.
  await hero.goto('/jubiler/relikty')
  await expect(hero.section('Zaczęta praca')).toContainText('pierścień adepta szybkości')
  await fill(hero, 'Energia', 15)
  await hero.roll(1, 60)
  await hero.act('Pracuj dalej', 'Wykonałeś 1 szt. pierścień adepta szybkości (+19).')
  expect((await hero.row()).energy).toBe(10)
})

const ARTEFACT = {
  name: 'pierścień ucznia siły',
  type: 'ring',
  minLevel: 5,
  power: 5,
  value: 25,
} as const

test('relikty: krasnoludzki, boski i porażka', async ({ game }) => {
  const hero = await game.play({ ...JEWELLER, energy: 100, resources: { meteor: 12 } })
  await hero.giveItem(ARTEFACT, { amount: 5 })
  await hero.giveItem({ ...ARTEFACT, name: 'Elfi pierścień ucznia szybkości' })
  await hero.goto('/jubiler/relikty')
  await expect(hero.page.getByText('Nie masz w plecaku pierścieni, do których znasz plan')).toBeVisible()
  await givePlans(game, hero.id, 'jeweller', 'pierścień ucznia')
  await hero.page.reload()
  await expect(hero.page.getByText('Szansa powodzenia: 6%')).toBeVisible()
  await expect(hero.page.getByLabel('Pierścień', { exact: true }).locator('option')).toHaveCount(2)
  await choose(hero, 'Pierścień', 'pierścień ucznia siły')
  await expect(hero.page.getByText('Jedna próba: 7,5 energii')).toBeVisible()
  await fill(hero, 'Energia do zużycia', 23)
  await hero.roll(6, 1, 1, 7)
  await hero.act('Przekuj', 'Przekułeś 2 szt.')
  await expect(hero.flash).toContainText('Krasnoludzki pierścień ucznia siły (+10)')
  await expect(hero.flash).toContainText('Boski pierścień ucznia siły (+20)')
  expect(await itemsOf(game, hero.id)).toMatchObject([
    { name: 'Boski pierścień ucznia siły', power: 20 },
    { name: 'Elfi pierścień ucznia szybkości' },
    { name: 'Krasnoludzki pierścień ucznia siły', power: 10, value: 3 },
    { name: 'pierścień ucznia siły', amount: 2 },
  ])
  expect((await hero.row()).energy).toBe(77.5)

  await fill(hero, 'Energia do zużycia', 23)
  await hero.act('Przekuj', 'Nie masz tylu pierścieni.')
  await fill(hero, 'Energia do zużycia', 15)
  await hero.act('Przekuj', 'Nie masz takiej ilości brył meteorytu.')
  await fill(hero, 'Energia do zużycia', 8)
  await hero.roll(100)
  await hero.act('Przekuj', 'niestety nie udało się')
})

test('relikt na raty kosztuje dokładnie tyle energii, ile potrzeba', async ({ game }) => {
  const hero = await game.play({ ...JEWELLER, energy: 20, resources: { meteor: 3 } })
  await hero.giveItem(ARTEFACT)
  await givePlans(game, hero.id, 'jeweller', 'pierścień ucznia')
  await hero.goto('/jubiler/relikty')
  await choose(hero, 'Pierścień', 'pierścień ucznia siły')
  await fill(hero, 'Energia do zużycia', 5)
  await hero.act('Przekuj', 'potrzebujesz jeszcze 2,5 energii')
  await expect(hero.section('Zaczęta praca')).toContainText('relikt z: pierścień ucznia siły')
  await hero
    .section('Zaczęta praca')
    .getByRole('button', { name: /wszystko \(3\)/ })
    .click()
  await hero.roll(2)
  await hero.act('Pracuj dalej', 'Przekułeś 1 szt.: Krasnoludzki pierścień ucznia siły (+10).')
  expect((await hero.row()).energy).toBe(12.5)
})

test('inne klasy nie robią artefaktów ani reliktów', async ({ game }) => {
  const hero = await game.play({ ...JEWELLER, energy: 50, resources: { meteor: 10 } })
  await hero.giveItem(ARTEFACT)
  await givePlans(game, hero.id, 'jeweller', 'pierścień ucznia')
  await hero.goto('/jubiler/relikty')
  await choose(hero, 'Pierścień', 'pierścień ucznia siły')
  await fill(hero, 'Energia do zużycia', 8)
  await hero.set({ class: 'mage' })
  await hero.act('Przekuj', 'Tylko rzemieślnik może wykonywać takie pierścienie!')
  for (const page of ['relikty', 'artefakty']) {
    await hero.goto(`/jubiler/${page}`)
    await expect(hero.page.getByText('Tylko rzemieślnik może wykonywać takie pierścienie!')).toBeVisible()
  }
})

test('astralna biżuteria', async ({ game }) => {
  const keys = ['adamantium', 'crystal', 'meteor', 'copper', 'bronze', 'brass', 'iron', 'steel', 'coal']
  const resources = Object.fromEntries([...keys, 'mithril'].map((key) => [key, 20_000]))
  const hero = await game.play({ ...JEWELLER, jewelling: 300, energy: 100, resources })
  await addAstralPlan(game.db, { ownerId: hero.id }, { kind: 'Y', tier: 0 })
  await hero.goto('/jubiler/astral')
  await expect(hero.page.getByText('Szansa: 75%. Energia: 50.')).toBeVisible()
  // Rzemieślnik traci przy porażce dwa razy więcej: 2 × 1/3 surowców.
  await hero.roll(76, 12, 20)
  await hero.act('Wykonaj', 'niestety nie udało się')
  expect((await hero.resources()).adamantium).toBe(20_000 - 2640)
  await hero.roll(75, 20, 1000)
  await hero.act('Wykonaj', 'Zdobywasz 4 500 punktów doświadczenia')
  expect((await hero.row()).jewelling).toBe(301)
})
