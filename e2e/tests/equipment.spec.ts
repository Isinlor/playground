import { and, asc, eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const SWORD = {
  name: 'Miecz próbny',
  type: 'weapon',
  power: 12,
  minLevel: 5,
  durability: 40,
  maxDurability: 40,
  repairCost: 30,
  value: 100,
} as const
const BOW = { ...SWORD, name: 'Łuk próbny', type: 'bow', power: 0, speedBonus: 5, twoHanded: true } as const
const ARROWS = {
  name: 'Strzały próbne',
  type: 'arrows',
  power: 8,
  minLevel: 5,
  durability: 35,
  maxDurability: 35,
  value: 70,
} as const
const SHIELD = { ...SWORD, name: 'Tarcza próbna', type: 'shield' } as const
const ring = (name: string) => ({ name: `pierścień ${name}`, type: 'ring', power: 2, value: 50 }) as const

const belongings = (game: Game, hero: Session, place: 'backpack' | 'equipped') =>
  game.db
    .select()
    .from(game.schema.items)
    .where(and(eq(game.schema.items.ownerId, hero.id), eq(game.schema.items.place, place)))
    .orderBy(asc(game.schema.items.id))
const names = async (...args: Parameters<typeof belongings>) =>
  (await belongings(...args)).map((item) => item.name).sort()
const row = (hero: Session, name: string | RegExp) => hero.page.getByRole('row', { name })
const potionsOf = (game: Game, hero: Session) =>
  game.db.select().from(game.schema.potions).where(eq(game.schema.potions.ownerId, hero.id))

test('zakładanie i zdejmowanie broni, tarczy i łuku', async ({ game }) => {
  const hero = await game.play({ level: 5 })
  await hero.giveItem(SWORD, { amount: 2 })
  await hero.giveItem(SHIELD)
  await hero.giveItem(BOW)
  await hero.giveItem(ARROWS, { amount: 2 })
  await hero.goto('/ekwipunek')
  await expect(hero.page.getByText('Nie masz na sobie żadnego przedmiotu.')).toBeVisible()

  await hero.act('Załóż', 'nie masz założonego łuku', { within: row(hero, /Strzały próbne/) })
  await hero.act('Załóż', 'Założyłeś przedmiot: Miecz próbny', { within: row(hero, /Miecz próbny/) })
  await hero.act('Załóż', 'Założyłeś przedmiot: Tarcza próbna', { within: row(hero, /Tarcza próbna/) })
  expect(await names(game, hero, 'equipped')).toEqual(['Miecz próbny', 'Tarcza próbna'])
  expect(await belongings(game, hero, 'backpack')).toContainEqual(
    expect.objectContaining({ name: 'Miecz próbny', amount: 1 }),
  )

  await hero.act('Załóż', 'masz założoną tarczę', { within: row(hero, /Łuk próbny/) })
  await hero.act('Zdejmij', 'Przedmiot został zdjęty', { within: row(hero, /Tarcza próbna/) })
  await hero.act('Załóż', 'Założyłeś przedmiot: Łuk próbny', { within: row(hero, /Łuk próbny/) })
  await hero.act('Załóż', 'Założyłeś przedmiot: Strzały próbne', { within: row(hero, /Strzały próbne/) })
  await hero.act('Załóż', 'ponieważ używasz broni dwuręcznej', { within: row(hero, /Tarcza próbna/) })
  // Miecz wrócił do swojego stosu.
  expect(await belongings(game, hero, 'backpack')).toContainEqual(
    expect.objectContaining({ name: 'Miecz próbny', amount: 2 }),
  )

  // Broń biała zastępuje łuk razem ze strzałami.
  await hero.act('Załóż', 'Założyłeś przedmiot: Miecz próbny', { within: row(hero, /Miecz próbny/) })
  expect(await names(game, hero, 'equipped')).toEqual(['Miecz próbny'])
  expect(await belongings(game, hero, 'backpack')).toContainEqual(
    expect.objectContaining({ name: 'Strzały próbne', amount: 2, durability: 35 }),
  )
})

test('zdjęcie łuku odkłada też kołczan', async ({ game }) => {
  const hero = await game.play({ level: 5 })
  await hero.giveItem(BOW, { place: 'equipped' })
  await hero.giveItem({ ...ARROWS, durability: 10 }, { place: 'equipped' })
  await hero.giveItem({ ...ARROWS, durability: 30 })
  await hero.goto('/ekwipunek')
  await hero.act('Zdejmij', 'Przedmiot został zdjęty', { within: row(hero, /Łuk próbny/) })
  expect(await names(game, hero, 'equipped')).toEqual([])
  // 10 + 30 strzał to jeden pełny kołczan i pięć sztuk luzem.
  const arrows = (await belongings(game, hero, 'backpack')).filter((item) => item.type === 'arrows')
  expect(arrows.map((item) => [item.amount, item.durability])).toEqual([
    [1, 35],
    [1, 5],
  ])
})

test('ograniczenia poziomu, klasy i artefaktów', async ({ game }) => {
  const hero = await game.play({ level: 4, class: 'barbarian' })
  await hero.giveItem(SWORD)
  await hero.giveItem({ ...SHIELD, name: 'Magiczna tarcza', minLevel: 1, magic: true })
  await hero.giveItem(ring('ucznia siły'))
  await hero.giveItem({ name: 'różdżka próbna', type: 'staff', power: 5, durability: 1, maxDurability: 1 })
  await hero.giveItem({ ...SWORD, name: 'Miecz Vallheru', minLevel: 1 })
  await hero.goto('/ekwipunek')
  await hero.act('Załóż', 'za niski poziom doświadczenia', { within: row(hero, /Miecz próbny/) })
  await hero.act('Załóż', 'Barbarzyńcy nie mogą korzystać', { within: row(hero, /Magiczna tarcza/) })
  await hero.act('Załóż', 'Barbarzyńcy nie mogą korzystać', { within: row(hero, /ucznia siły/) })
  await hero.act('Załóż', 'Tylko mag może używać', { within: row(hero, /różdżka próbna/) })
  await hero.act('Załóż', 'nie jesteś bohaterem', { within: row(hero, /Miecz Vallheru/) })
  expect(await belongings(game, hero, 'equipped')).toHaveLength(0)
})

test('bohater ery może nosić artefakty', async ({ game }) => {
  const { rolePermissions } = game.schema
  const [role] = await game.db
    .select()
    .from(rolePermissions)
    .where(eq(rolePermissions.permission, 'heroStuff'))
  const hero = await game.play({ roles: [role!.roleId] })
  await hero.giveItem({ ...SWORD, name: 'Miecz Vallheru', minLevel: 1 })
  await hero.goto('/ekwipunek')
  await hero.act('Załóż', 'Założyłeś przedmiot: Miecz Vallheru', { within: row(hero, /Miecz Vallheru/) })
})

test('mag: szata zastępuje zbroję, a czar bojowy wyklucza broń', async ({ game }) => {
  const hero = await game.play({ class: 'mage', level: 5 })
  const { playerSpells, spells } = game.schema
  const [spell] = await game.db.select().from(spells).where(eq(spells.kind, 'battle')).limit(1)
  await game.db.insert(playerSpells).values({ playerId: hero.id, spellId: spell!.id, equipped: true })
  await hero.giveItem(SWORD)
  await hero.giveItem({ ...SWORD, name: 'Zbroja próbna', type: 'armor' }, { place: 'equipped' })
  await hero.giveItem({ name: 'szata próbna', type: 'cape', power: 20, durability: 1, maxDurability: 1 })
  await hero.giveItem({ name: 'różdżka próbna', type: 'staff', power: 5, durability: 1, maxDurability: 1 })
  await hero.goto('/ekwipunek')
  await hero.act('Załóż', 'gdy używasz czaru bojowego', { within: row(hero, /Miecz próbny/) })
  await hero.act('Załóż', 'Założyłeś przedmiot: szata próbna', { within: row(hero, /szata próbna/) })
  await hero.act('Załóż', 'Założyłeś przedmiot: różdżka próbna', { within: row(hero, /różdżka próbna/) })
  expect(await names(game, hero, 'equipped')).toEqual(['różdżka próbna', 'szata próbna'])
})

test('trzeci pierścień zastępuje pierwszy', async ({ game }) => {
  const hero = await game.play()
  await hero.giveItem(ring('siły'), { place: 'equipped' })
  await hero.giveItem(ring('szybkości'), { place: 'equipped' })
  await hero.giveItem(ring('siły woli'))
  await hero.goto('/ekwipunek')
  await hero.act('Załóż', 'Założyłeś przedmiot', { within: row(hero, /siły woli/) })
  expect(await names(game, hero, 'equipped')).toEqual(['pierścień siły woli', 'pierścień szybkości'])
  expect(await names(game, hero, 'backpack')).toEqual(['pierścień siły'])
})

test('uzupełnianie kołczanu', async ({ game }) => {
  const hero = await game.play({ level: 5 })
  await hero.giveItem(BOW, { place: 'equipped' })
  await hero.giveItem({ ...ARROWS, durability: 20 }, { place: 'equipped' })
  await hero.giveItem({ ...ARROWS, name: 'Strzały inne' })
  await hero.goto('/ekwipunek')
  await hero.act('Uzupełnij', 'Nie masz takich strzał w plecaku')
  await hero.giveItem(ARROWS)
  await hero.act('Uzupełnij', 'Uzupełniłeś kołczan')
  const quiver = (await belongings(game, hero, 'equipped')).find((item) => item.type === 'arrows')
  expect(quiver).toMatchObject({ durability: 35 })
  const spare = await belongings(game, hero, 'backpack')
  expect(spare.find((item) => item.name === 'Strzały próbne')).toMatchObject({ amount: 1, durability: 20 })
  await hero.act('Uzupełnij', 'Nie musisz uzupełniać kołczanu')
})

test('sprzedaż stosu i wszystkich przedmiotów danego rodzaju', async ({ game }) => {
  const hero = await game.play({ gold: 0 })
  await hero.giveItem(SWORD, { amount: 3 })
  await hero.giveItem({ ...SWORD, name: 'Miecz zniszczony', durability: 7 })
  await hero.giveItem(BOW)
  await hero.giveItem(ARROWS, { amount: 2 })
  await hero.giveItem({ ...ARROWS, durability: 18 })
  await hero.goto('/ekwipunek')
  await hero.act('Sprzedaj', 'Sprzedałeś przedmiot Miecz próbny za 300', {
    within: row(hero, /Miecz próbny/),
    confirm: true,
  })
  await expect(hero.page.getByTestId('gold')).toHaveText('300')

  const weapons = hero.section('Broń i łuki')
  await hero.act('Sprzedaj wszystkie zapasowe', 'Sprzedałeś zapasowe przedmioty za 100', {
    within: weapons,
    confirm: true,
  })
  // Uszkodzona broń zostaje, dopóki nie sprzeda się jej osobno.
  await expect(weapons.getByRole('row')).toHaveCount(2)
  await hero.act('Sprzedaj wszystkie zapasowe', 'Nie masz w plecaku nieuszkodzonych', {
    within: weapons,
    confirm: true,
  })
  await hero.act('Sprzedaj wszystkie zapasowe', 'Sprzedałeś zapasowe przedmioty za 176', {
    within: hero.section('Kołczany'),
    confirm: true,
  })
  expect((await hero.row()).gold).toBe(300 + 100 + 2 * 70 + 36)
  expect(await names(game, hero, 'backpack')).toEqual(['Miecz zniszczony'])
})

test('naprawa jednej sztuki i całego używanego rynsztunku', async ({ game }) => {
  const hero = await game.play({ gold: 100 })
  await hero.giveItem({ ...SWORD, durability: 5 }, { place: 'equipped' })
  await hero.giveItem({ ...SHIELD, durability: 39 }, { place: 'equipped' })
  await hero.giveItem({ ...SWORD, durability: 20 }, { amount: 2 })
  await hero.goto('/ekwipunek')
  const worn = hero.section('Obecnie używane przedmioty')
  await expect(worn.getByRole('row', { name: /Miecz próbny/ })).toContainText('Zaraz się rozpadnie!')

  // Z uszkodzonego stosu naprawiana jest jedna sztuka.
  await hero.act(/Napraw za 30/, 'Naprawiłeś Miecz próbny za 30', { within: hero.section('Broń i łuki') })
  expect((await belongings(game, hero, 'backpack')).map((i) => [i.amount, i.durability]).sort()).toEqual([
    [1, 20],
    [1, 40],
  ])
  await hero.act(/Napraw używane za 60/, 'Naprawiłeś wszystkie używane przedmioty za 60')
  expect((await belongings(game, hero, 'equipped')).every((item) => item.durability === 40)).toBe(true)
  await expect(hero.page.getByRole('button', { name: /Napraw używane/ })).toHaveCount(0)

  await hero.act(/Napraw za 30/, 'Nie masz tyle złota', { within: hero.section('Broń i łuki') })
  await hero.set({ gold: 1000 })
  const [sword] = await belongings(game, hero, 'equipped')
  await game.db.update(game.schema.items).set({ durability: 1 }).where(eq(game.schema.items.id, sword!.id))
  await hero.goto('/ekwipunek')
  await hero.act(/Napraw za 30/, 'Naprawiłeś Miecz próbny', { within: worn })
  expect((await belongings(game, hero, 'equipped'))[0]).toMatchObject({ durability: 40 })
})

test('picie mikstur leczniczych i many', async ({ game }) => {
  const hero = await game.play({ hp: 10, maxHp: 100, mana: 0, intelligence: 50, willpower: 50 })
  await hero.givePotion(
    { name: 'mikstura z Illani', type: 'healing', effect: 'regeneruje życie', power: 30 },
    9,
  )
  await hero.givePotion({ name: 'mikstura z Nutari', type: 'mana', effect: 'regeneruje manę', power: 60 }, 5)
  await hero.goto('/ekwipunek')
  await hero.act('Wypij', 'Wypiłeś mikstura z Illani i odzyskałeś 30 punktów życia', {
    within: row(hero, /mikstura z Illani/),
  })
  const doses = hero.page.getByLabel('Ile mikstur wypić naraz')
  await doses.fill('2')
  await hero.act('Wypij', 'Wypiłeś 2 mikstury mikstura z Illani i odzyskałeś wszystkie punkty życia', {
    within: row(hero, /mikstura z Illani/),
  })
  expect((await hero.row()).hp).toBe(100)
  await hero.act('Wypij', 'Nie musisz się leczyć', { within: row(hero, /mikstura z Illani/) })

  // Wystarczą dwie, więc pozostałe trzy zostają w plecaku.
  await doses.fill('5')
  await hero.act('Wypij', 'odzyskałeś wszystkie punkty magii', { within: row(hero, /mikstura z Nutari/) })
  expect((await hero.row()).mana).toBe(100)
  expect((await potionsOf(game, hero)).map((p) => [p.name, p.amount]).sort()).toEqual([
    ['mikstura z Illani', 6],
    ['mikstura z Nutari', 3],
  ])
  await hero.act('Wypij', 'Nie masz tylu mikstur', { within: row(hero, /mikstura z Nutari/) })
  await doses.fill('1')
  await hero.act('Wypij', 'Nie musisz regenerować punktów magii', { within: row(hero, /mikstura z Nutari/) })
  await hero.set({ hp: 0 })
  await hero.act('Wypij', 'Musisz się wskrzesić', { within: row(hero, /mikstura z Illani/) })
})

test('antidota i mikstura wskrzeszenia', async ({ game }) => {
  const hero = await game.play()
  const antidote = (name: string) => ({ name, type: 'antidote', effect: 'chroni', power: 100 }) as const
  await hero.givePotion(antidote('antidotum na truciznę z Dynallca'))
  await hero.givePotion(antidote('mikstura wskrzeszenia'))
  await hero.givePotion(antidote('antidotum na truciznę z Nutari (K)'), 2)
  await hero.goto('/ekwipunek')
  await hero.act('Wypij', 'czasową odporność na truciznę z Dynallca', { within: row(hero, /z Dynallca/) })
  await hero.act('Wypij', 'możliwość wskrzeszenia bez utraty', { within: row(hero, /mikstura wskrzeszenia/) })
  await hero.roll(50)
  await hero.act('Wypij', 'mikstura nie zadziałała', { within: row(hero, /z Nutari/) })
  expect(await hero.row()).toMatchObject({ antidoteDynallca: 100, antidoteNutari: 0, resurrectionCharm: 3 })
  await hero.roll(1)
  await hero.act('Wypij', 'Napój okazał się trucizną', { within: row(hero, /z Nutari/) })
  expect((await hero.row()).hp).toBe(0)
  expect(await potionsOf(game, hero)).toHaveLength(0)
})

test('wadliwa mikstura działa, zawodzi albo zabija', async ({ game }) => {
  const hero = await game.play({ hp: 10, maxHp: 100 })
  const faulty = { name: 'mikstura z Illani (K)', type: 'healing', effect: 'leczy', power: 20 } as const
  await hero.givePotion(faulty, 6)
  await hero.goto('/ekwipunek')
  await hero.roll(51)
  await hero.act('Wypij', 'odzyskałeś 20 punktów życia')
  await hero.roll(50)
  await hero.act('Wypij', 'nic się nie stało')
  expect((await hero.row()).hp).toBe(30)
  await hero.page.getByLabel('Ile mikstur wypić naraz').fill('4')
  await hero.roll(80, 1)
  await hero.act('Wypij', 'Martwy, padasz na ziemię')
  expect((await hero.row()).hp).toBe(0)
  expect(await potionsOf(game, hero)).toMatchObject([{ amount: 2 }])
})

test('zatruwanie broni i strzał', async ({ game }) => {
  const hero = await game.play({ level: 30 })
  const poison = (name: string, power: number) =>
    ({ name, type: 'poison', effect: 'premia do obrażeń', power }) as const
  await hero.givePotion(poison('słaba trucizna z Dynallca', 200))
  await hero.givePotion(poison('trucizna z Illani', 41))
  await hero.givePotion(poison('bardzo silna trucizna z Nutari', 60))
  await hero.givePotion(poison('słaba trucizna z Nutari (K)', 15), 2)
  await hero.giveItem({ ...SWORD, minLevel: 15 }, { amount: 2 })
  await hero.giveItem({ ...ARROWS, minLevel: 25 })
  await hero.giveItem({ ...SWORD, name: 'Miecz stracony', minLevel: 15 })
  await hero.goto('/ekwipunek')

  const form = hero.section('Zatruwanie broni')
  const choose = async (field: string, text: RegExp) => {
    const select = form.getByLabel(field)
    await select.selectOption(await select.locator('option', { hasText: text }).getAttribute('value'))
  }
  await hero.act('Zatruj', 'Wybierz truciznę.')
  await choose('Trucizna', /^bardzo silna trucizna z Nutari/)
  await choose('Broń', /Miecz próbny/)
  await hero.act('Zatruj', 'Trucizna jest zbyt mocna')
  await choose('Trucizna', /^słaba trucizna z Dynallca/)
  await hero.act('Zatruj', 'Zatrułeś Miecz próbny')
  await choose('Trucizna', /^trucizna z Illani/)
  await choose('Broń', /Strzały próbne/)
  await hero.act('Zatruj', 'Zatrułeś Strzały próbne')

  await choose('Trucizna', /\(K\)/)
  await choose('Broń', /Miecz stracony/)
  await hero.roll(20)
  await hero.act('Zatruj', 'trucizna nie zadziałała')
  await choose('Trucizna', /\(K\)/)
  await choose('Broń', /Miecz stracony/)
  await hero.roll(1)
  await hero.act('Zatruj', 'została kompletnie zniszczona')

  const pack = await belongings(game, hero, 'backpack')
  expect(pack.map((i) => [i.name, i.amount, i.poison, i.poisonKind]).sort()).toEqual([
    ['Miecz próbny', 1, 0, null],
    ['Zatruty Miecz próbny', 1, 15 * 7, 'dynallca'],
    ['Zatruty Strzały próbne', 1, 10, 'illani'],
  ])
  expect((await potionsOf(game, hero)).map((p) => p.name)).toEqual(['bardzo silna trucizna z Nutari'])
})

test('sprzedaż mikstur', async ({ game }) => {
  const hero = await game.play({ gold: 0 })
  await hero.givePotion({ name: 'mikstura z Nutari', type: 'mana', effect: 'mana', power: 100 }, 3)
  await hero.givePotion({ name: 'mikstura wskrzeszenia (S)', type: 'antidote', effect: 'życie', power: 150 })
  await hero.goto('/ekwipunek')
  await hero.act('Sprzedaj jedną', 'Sprzedałeś mikstura z Nutari za 40', {
    within: row(hero, /mikstura z Nutari/),
  })
  // 5 illani, 20 illanias, 5 nutari i 5 dynallca.
  await hero.act('Sprzedaj wszystkie mikstury', 'Sprzedałeś wszystkie posiadane mikstury za 310', {
    confirm: true,
  })
  expect((await hero.row()).gold).toBe(40 + 2 * 40 + 230)
  expect(await potionsOf(game, hero)).toHaveLength(0)
})

test('spis bogactw i encyklopedia surowców', async ({ game }) => {
  const hero = await game.play({ gold: 1234, bank: 56, mapPieces: 3, resources: { yew: 77, coal: 5 } })
  await hero.goto('/zasoby')
  await expect(hero.section('Bogactwa')).toContainText('1 234')
  await expect(hero.section('Drewno')).toContainText('77')
  await hero.page.getByRole('link', { name: 'Encyklopedia surowców' }).click()
  await hero.page.getByText('Drewno cisowe', { exact: true }).click()
  await expect(hero.page.getByText('najszlachetniejsze drzewo spośród iglaków')).toBeVisible()
})

test('odpoczynek zamienia energię na manę', async ({ game }) => {
  const hero = await game.play({ level: 2, mana: 0, energy: 3, intelligence: 20, willpower: 15 })
  await hero.goto('/odpoczynek')
  const times = hero.page.getByLabel('Ile razy chcesz odpocząć')
  await expect(times).toHaveValue('4')
  await times.fill('5')
  await hero.act('Odpoczywaj', 'Nie możesz odzyskać więcej punktów magii')
  await times.fill('3')
  await hero.act('Odpoczywaj', 'Odzyskałeś 30 punktów magii w zamian za 0,3 energii')
  expect(await hero.row()).toMatchObject({ mana: 30, energy: 2.7 })
  await expect(times).toHaveValue('1')
  await hero.act('Odpoczywaj', 'Odzyskałeś 5 punktów magii')
  await expect(times).toHaveValue('')
  await times.fill('1')
  await hero.act('Odpoczywaj', 'Nie musisz odpoczywać')
  await times.fill('50')
  await hero.act('Odpoczywaj', 'Nie masz tyle energii!')
  await hero.set({ hp: 0 })
  await hero.act('Odpoczywaj', 'jesteś martwy')
})
