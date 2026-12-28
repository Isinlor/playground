import { eq } from 'drizzle-orm'
import { behindBack, choose, fill, itemsOf } from '../support/crafting.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const SMELTER = { location: 'ardulith', level: 50 } as const
const gear = (name: string, type: 'weapon' | 'armor' | 'shield', minLevel: number) =>
  ({ name, type, minLevel, power: 10, durability: 40, maxDurability: 40, agilityPenalty: 2 }) as const

const buildSmelter = (game: Game, hero: Session, level: number) =>
  game.db
    .insert(game.schema.smelters)
    .values({ playerId: hero.id, level })
    .onConflictDoUpdate({ target: game.schema.smelters.playerId, set: { level } })

test('rozbudowa huty do piątego poziomu', async ({ game }) => {
  const hero = await game.play({ ...SMELTER, gold: 206_000 })
  await hero.goto('/huta')
  await expect(hero.section('Wytapianie sztabek')).toBeHidden()
  await hero.act('Kup hutę', 'Rozbudowałeś swoją hutę do poziomu 1.')
  await hero.act('Ulepsz hutę', 'do poziomu 2')
  await hero.act('Ulepsz hutę', 'do poziomu 3')
  await hero.act('Ulepsz hutę', 'do poziomu 4')
  await hero.set({ gold: 119_999 })
  await hero.act('Ulepsz hutę', 'Nie masz tyle sztuk złota!')
  await hero.set({ gold: 120_001 })
  await hero.act('Ulepsz hutę', 'do poziomu 5')
  expect((await hero.row()).gold).toBe(1)
  await expect(hero.page.getByText('Twoja huta jest już w pełni rozbudowana.')).toBeVisible()
  await expect(hero.page.getByRole('table', { name: 'Receptury' }).getByRole('row')).toHaveCount(6)
})

test('w pełni rozbudowanej huty nie da się ulepszyć', async ({ game }) => {
  const hero = await game.play({ ...SMELTER, gold: 200_000 })
  await buildSmelter(game, hero, 4)
  await hero.goto('/huta')
  await behindBack(hero, hero.page.getByRole('button', { name: 'Ulepsz hutę' }), () =>
    buildSmelter(game, hero, 5),
  )
  await hero.act('Ulepsz hutę', 'Nie możesz więcej rozbudowywać huty!')
})

test('wytapianie sztabek', async ({ game }) => {
  const hero = await game.play({
    ...SMELTER,
    smelting: 40,
    energy: 1,
    resources: { copper_ore: 4, tin_ore: 4, coal: 8 },
  })
  await buildSmelter(game, hero, 2)
  await hero.goto('/huta')
  await choose(hero, 'Metal', 'Sztabki brązu')
  await hero.page.getByRole('button', { name: /Liczba prób: wszystko \(4\)/ }).click()
  // Szansa: 100 + 40 − 80 = 60%, musi być wyższa od rzutu.
  await hero.roll(1, 61, 59, 100)
  await hero.act('Wytapiaj', 'Uzyskałeś sztabki brązu: 2 (prób: 4).')
  await expect(hero.flash).toContainText('6 PD. Zużyłeś na to 0,2 energii')
  expect(await hero.resources()).toMatchObject({ copper_ore: 0, tin_ore: 0, coal: 0, bronze: 2 })
  expect((await hero.row()).energy).toBe(0.8)
  // Bez rudy nic się nie wytopi, ale błogosławieństwo i tak przepada.
  await hero.set({ blessing: 'smelting', blessingValue: 5 })
  await fill(hero, 'Liczba prób', 1)
  await hero.act('Wytapiaj', 'Nie uzyskałeś ani jednej sztabki')
  expect((await hero.row()).blessing).toBeNull()

  // Energia kończy się przed rudą.
  await hero.set({ energy: 0.12 })
  await hero.give('copper_ore', 100)
  await hero.give('coal', 50)
  await choose(hero, 'Metal', 'Sztabki miedzi')
  await fill(hero, 'Liczba prób', 50)
  await hero.roll(95, 100)
  await hero.act('Wytapiaj', 'Uzyskałeś sztabki miedzi: 0 (prób: 2).')
  expect(await hero.resources()).toMatchObject({ copper_ore: 96, coal: 48 })
  await fill(hero, 'Liczba prób', 1)
  await hero.act('Wytapiaj', 'Nie uzyskałeś ani jednej sztabki')

  await hero.page.reload()
  await choose(hero, 'Metal', 'Sztabki brązu')
  await fill(hero, 'Liczba prób', 1)
  await buildSmelter(game, hero, 1)
  await hero.act('Wytapiaj', 'Zbyt niski poziom huty.')
})

test('przetapianie jednego przedmiotu', async ({ game }) => {
  const hero = await game.play({ ...SMELTER, smelting: 200, energy: 30, resources: { coal: 6 } })
  await buildSmelter(game, hero, 2)
  await hero.goto('/huta/przetapianie')
  await expect(hero.page.getByText('Nie masz w plecaku niczego, co można by przetopić.')).toBeVisible()
  await hero.giveItem(gear('Szabla z brązu', 'weapon', 10), { amount: 3 })
  await hero.giveItem(gear('Szabla ze stali', 'weapon', 10))
  await hero.page.reload()
  const swords = hero.section('Broń')
  await expect(swords.getByRole('row').filter({ hasText: 'ze stali' })).toContainText(
    'zbyt niski poziom huty',
  )
  await expect(
    hero.page.getByLabel('Przedmiot').locator('option').filter({ hasText: 'stali' }),
  ).toBeDisabled()

  await choose(hero, 'Przedmiot', 'Szabla z brązu')
  await fill(hero, 'Liczba sztuk', 2)
  // Przedmiot poziomu 10 jest wart 20 sztabek; z jednego udanego wraca najwyżej 16.
  await hero.roll(95, 1)
  await hero.act('Przetop', 'Uzyskałeś: Sztabki brązu: 16.')
  await expect(hero.flash).toContainText('0,02 poziomu')
  await expect(hero.flash).toContainText('Zużyłeś na to 8 energii')
  expect(await hero.resources()).toMatchObject({ bronze: 16, coal: 2 })
  expect((await hero.row()).energy).toBe(22)

  // Przetapia się najwyżej tyle, ile jest w plecaku.
  await fill(hero, 'Liczba sztuk', 4)
  await hero.roll(100)
  await hero.act('Przetop', 'Nie udało się odzyskać ani jednej sztabki.')
  expect(await itemsOf(game, hero.id)).toMatchObject([{ name: 'Szabla ze stali' }])
})

test('przetapianie całej grupy przedmiotów', async ({ game }) => {
  const hero = await game.play({ ...SMELTER, smelting: 100, energy: 9, resources: { coal: 4 } })
  await buildSmelter(game, hero, 2)
  await hero.giveItem(gear('Koszulka kolcza z miedzi', 'armor', 10))
  await hero.giveItem(gear('Koszulka kolcza z brązu', 'armor', 10), { amount: 2 })
  await hero.giveItem(gear('Sipar z miedzi', 'shield', 10))
  await hero.goto('/huta/przetapianie')
  const armors = hero.section('Zbroje')
  const all = { within: armors, confirm: true }
  await hero.act('Przetop wszystko: Zbroje', 'Nie masz energii, aby przetopić ekwipunek.', all)
  await hero.set({ energy: 30 })
  await hero.act('Przetop wszystko: Zbroje', 'Potrzebujesz 5 bryłek węgla.', all)
  await hero.give('coal', 1)
  await hero.roll(1, 1, 1)
  await hero.act('Przetop wszystko: Zbroje', 'Uzyskałeś:', all)
  // Zbroja poziomu 10 jest warta 40 sztabek, a odzyskać można 80%.
  expect(await hero.resources()).toMatchObject({ copper: 32, bronze: 64, coal: 0 })
  expect((await hero.row()).energy).toBe(10)
  expect(await itemsOf(game, hero.id)).toMatchObject([{ name: 'Sipar z miedzi' }])

  // Tarczę przeniesiono w międzyczasie z plecaka.
  const { items } = game.schema
  await behindBack(hero, hero.section('Tarcze'), () =>
    game.db.update(items).set({ place: 'house' }).where(eq(items.ownerId, hero.id)),
  )
  await hero.act('Przetop wszystko: Tarcze', 'Nie masz takiego przedmiotu!', { confirm: true })
})

test('huta przyjmuje tylko ekwipunek kowalski z odpowiednim poziomem', async ({ game }) => {
  const hero = await game.play({ ...SMELTER, smelting: 100, energy: 30, resources: { coal: 10 } })
  await buildSmelter(game, hero, 1)
  const item = await hero.giveItem(gear('Szabla z miedzi', 'weapon', 10))
  await hero.goto('/huta/przetapianie')
  await choose(hero, 'Przedmiot', 'Szabla z miedzi')
  const { items } = game.schema
  await game.db.update(items).set({ name: 'Szabla ze stali' }).where(eq(items.id, item.id))
  await hero.act('Przetop', 'Zbyt niski poziom huty.')
  const shield = await hero.giveItem({ name: 'Sipar', type: 'shield', minLevel: 1, power: 1 })
  await hero.page.reload()
  await choose(hero, 'Przedmiot', 'Sipar')
  await game.db.update(items).set({ type: 'cape' }).where(eq(items.id, shield.id))
  await hero.act('Przetop', 'Tego przedmiotu nie da się przetopić.')
})

test('rzemieślnik wzmacnia ekwipunek', async ({ game }) => {
  const hero = await game.play({
    ...SMELTER,
    class: 'artisan',
    smelting: 995,
    energy: 41,
    resources: { adamantium: 60, crystal: 30, meteor: 19 },
  })
  await hero.goto('/huta/wzmacnianie')
  await expect(hero.page.getByText('Nie masz w plecaku niczego, co można by wzmocnić.')).toBeVisible()
  await hero.giveItem(gear('Koszulka kolcza z miedzi', 'armor', 10))
  await hero.giveItem(gear('Szabla z miedzi', 'weapon', 10), { amount: 3 })
  await hero.page.reload()

  // Umiejętność 1000: siła wzmocnienia 50, szansa losowana od 20 do 80.
  await choose(hero, 'Przedmiot', 'Koszulka kolcza')
  await hero.page.getByLabel('Adamantium: 60').check()
  await hero.roll(50, 49)
  await hero.act('Wzmocnij', 'Udało Ci się wzmocnić przedmiot o 50 siły. Zdobywasz 0,2 poziomu', {
    confirm: true,
  })
  await expect(hero.flash).toContainText('10 PD')
  const armor = async () => (await itemsOf(game, hero.id)).find((item) => item.type === 'armor')
  expect(await armor()).toMatchObject({ power: 60, agilityPenalty: 2, reinforced: true })

  await expect(hero.page.getByLabel('Przedmiot').locator('option')).toHaveCount(2)
  await choose(hero, 'Przedmiot', 'Szabla')
  await hero.page.getByLabel('Kryształy: 30').check()
  await hero.roll(50, 10)
  await hero.act('Wzmocnij', 'o 51 zręczności', { confirm: true })
  await choose(hero, 'Przedmiot', 'Szabla')
  await hero.page.getByLabel('Meteoryt: 20').check()
  await hero.act('Wzmocnij', 'Nie masz minerałów potrzebnych do wzmocnienia tego przedmiotu!', {
    confirm: true,
  })
  await hero.give('meteor', 21)
  await hero.roll(40, 40)
  await hero.act('Wzmocnij', 'Niestety nie udało Ci się wzmocnić przedmiotu i uległ on zniszczeniu.', {
    confirm: true,
  })
  await choose(hero, 'Przedmiot', 'Szabla')
  await hero.roll(40, 0)
  await hero.act('Wzmocnij', 'siły i zręczności', { confirm: true })
  const swords = (await itemsOf(game, hero.id)).filter((item) => item.type === 'weapon')
  expect(swords).toMatchObject([
    { power: 10, agilityPenalty: 2 - 51, reinforced: true, amount: 1 },
    { power: 36, agilityPenalty: 2 - 26, reinforced: true, amount: 1 },
  ])
  expect((await hero.row()).energy).toBe(1)
})

test('odmowy przy wzmacnianiu', async ({ game }) => {
  const warrior = await game.play(SMELTER)
  await warrior.goto('/huta/wzmacnianie')
  await expect(warrior.page.getByText('Tylko rzemieślnik może wzmacniać przedmioty.')).toBeVisible()

  const hero = await game.play({ ...SMELTER, class: 'artisan', energy: 9, resources: { adamantium: 100 } })
  const item = await hero.giveItem(gear('Szabla z miedzi', 'weapon', 10))
  await hero.goto('/huta/wzmacnianie')
  const { items } = game.schema
  const attempt = async (message: string) => {
    await choose(hero, 'Przedmiot', 'Szabla')
    await hero.act('Wzmocnij', message, { confirm: true })
  }
  await attempt('Nie masz energii, aby wzmocnić przedmiot.')
  await behindBack(hero, hero.section('Wzmocnij przedmiot'), () => hero.set({ class: 'warrior' }))
  await attempt('Tylko rzemieślnik może wzmacniać przedmioty.')
  await hero.set({ class: 'artisan' })
  await hero.page.reload()
  await choose(hero, 'Przedmiot', 'Szabla')
  await game.db.update(items).set({ reinforced: true }).where(eq(items.id, item.id))
  await hero.act('Wzmocnij', 'Przedmiot był już wzmacniany!', { confirm: true })
  await game.db.update(items).set({ reinforced: false }).where(eq(items.id, item.id))
  await hero.page.reload()
  await choose(hero, 'Przedmiot', 'Szabla')
  await game.db.update(items).set({ type: 'staff' }).where(eq(items.id, item.id))
  await hero.act('Wzmocnij', 'Tego przedmiotu nie da się wzmocnić.', { confirm: true })
})
