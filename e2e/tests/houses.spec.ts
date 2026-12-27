import { and, desc, eq } from 'drizzle-orm'
import { expect, type Game, PASSWORD, test } from '../support/fixtures.ts'

type NewHouse = Partial<typeof import('@orodlin/server/db/schema').houses.$inferInsert>
const own = async (game: Game, owner: { id: number }, house: NewHouse = {}) => {
  const [row] = await game.db
    .insert(game.schema.houses)
    .values({ ownerId: owner.id, town: 'altara', ...house })
    .returning()
  return row!
}
const houseOf = async (game: Game, owner: { id: number }) => {
  const { houses } = game.schema
  const [row] = await game.db.select().from(houses).where(eq(houses.ownerId, owner.id)).orderBy(houses.id)
  return row
}
const change = (game: Game, owner: { id: number }, patch: NewHouse) =>
  game.db.update(game.schema.houses).set(patch).where(eq(game.schema.houses.ownerId, owner.id))
const lastLog = async (game: Game, player: { id: number }) => {
  const { logEntries } = game.schema
  const [entry] = await game.db
    .select()
    .from(logEntries)
    .where(eq(logEntries.playerId, player.id))
    .orderBy(desc(logEntries.id))
    .limit(1)
  return entry?.body
}
const itemsIn = (game: Game, owner: { id: number }, place: 'house' | 'backpack') => {
  const { items } = game.schema
  return game.db
    .select()
    .from(items)
    .where(and(eq(items.ownerId, owner.id), eq(items.place, place)))
    .orderBy(items.id)
}

// --- dzielnica ----------------------------------------------------------------------
test('dzielnica mieszkalna zmienia opis i prowadzi do domu', async ({ game }) => {
  const hero = await game.play({ logins: 1 })
  await hero.goto('/domy')
  await expect(hero.page.getByText('Zgiełk miasta powoli maleje.')).toBeVisible()
  await expect(hero.page.getByRole('link', { name: 'Kup ziemię pod dom' })).toBeVisible()
  await hero.set({ logins: 2 })
  await own(game, hero)
  await hero.goto('/domy')
  await expect(hero.page.getByText('Słońce leniwie przesuwa się ku zachodowi')).toBeVisible()
  await hero.page.getByRole('link', { name: 'Idź do swojego domu' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Twój dom', level: 1 })).toBeVisible()
  await hero.set({ location: 'ardulith' })
  await hero.goto('/domy/moj')
  await expect(hero.page.getByText('Nie masz domu w tym mieście!')).toBeVisible()
  await hero.set({ location: 'town3' })
  await hero.goto('/domy')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

// --- ziemia i budowa -----------------------------------------------------------------
test('zakup działki i kolejnych obszarów ziemi', async ({ game }) => {
  const hero = await game.play({ gold: 5000 })
  await game.db
    .update(game.schema.playerResources)
    .set({ amount: 19 })
    .where(eq(game.schema.playerResources.playerId, hero.id))
  await hero.goto('/domy/ziemia')
  const plot = hero.page.getByRole('button', { name: 'Kup ziemię za 20 mithrilu' })
  await hero.act(plot, 'Nie masz wystarczającej ilości mithrilu!')
  await hero.give('mithril', 71)
  await hero.act(plot, 'Kupiłeś ziemię pod dom. Teraz możesz udać się do warsztatu')
  expect(await houseOf(game, hero)).toMatchObject({ town: 'altara', lands: 1, rooms: 0, buildPoints: 10 })
  expect((await hero.resources()).mithril).toBe(70)

  const lands = hero.page.getByRole('textbox', { name: 'Ile obszarów ziemi' })
  await hero.act('Kup ziemię', 'Kupiłeś kolejny obszar ziemi pod Twój dom.')
  expect((await hero.row()).gold).toBe(0)
  expect((await hero.resources()).mithril).toBe(60)
  await lands.fill('2')
  await expect(hero.page.getByText('Koszt: 25 000 sztuk złota, 50 mithrilu')).toBeVisible()
  await hero.act('Kup ziemię', 'Nie masz tylu sztuk złota przy sobie!')
  await hero.set({ gold: 26_000 })
  await hero.act('Kup ziemię', 'Kupiłeś kolejne obszary ziemi pod Twój dom.')
  expect(await houseOf(game, hero)).toMatchObject({ lands: 4 })
  expect((await hero.row()).gold).toBe(1000)
  expect((await hero.resources()).mithril).toBe(10)
  await hero.set({ gold: 100_000 })
  await hero.act('Kup ziemię', 'Nie masz wystarczającej ilości mithrilu!')
})

test('działki nie kupi się dwa razy, a bez niej nie dokupi się ziemi', async ({ game }) => {
  const hero = await game.play({ gold: 50_000 })
  await hero.goto('/domy/ziemia')
  const plot = hero.page.getByRole('button', { name: /Kup ziemię za/ })
  await expect(plot).toBeVisible()
  await own(game, hero)
  await hero.act(plot, 'Masz już dom w tym mieście!')
  const buy = hero.page.getByRole('button', { name: 'Kup ziemię', exact: true })
  await expect(buy).toBeVisible()
  await game.db.delete(game.schema.houses).where(eq(game.schema.houses.ownerId, hero.id))
  await hero.act(buy, 'Nie masz jeszcze ziemi w tym mieście!')
})

test('budowa domu', async ({ game }) => {
  const hero = await game.play({ gold: 10_000, resources: { pine: 199 } })
  await hero.goto('/domy/warsztat')
  await expect(hero.page.getByText('Nie masz domu w tym mieście!')).toBeVisible()
  await own(game, hero, { buildPoints: 0 })
  await hero.goto('/domy/warsztat')
  await expect(hero.page.getByText('Koszt: 50 punktów budowlanych, 10 000 sztuk złota')).toBeVisible()
  await hero.act('Buduj', 'Podaj nazwę domu!')
  await hero.page.getByLabel('Nazwa domu').fill('Pod Dębem')
  await hero.act('Buduj', 'Nie masz punktów budowlanych, aby wykonywać jakiekolwiek czynności')
  await change(game, hero, { buildPoints: 49 })
  await hero.act('Buduj', 'Nie masz tylu punktów budowlanych!')
  await change(game, hero, { buildPoints: 55 })
  await game.db
    .update(game.schema.playerResources)
    .set({ amount: 199 })
    .where(
      and(
        eq(game.schema.playerResources.playerId, hero.id),
        eq(game.schema.playerResources.resource, 'pine'),
      ),
    )
  await hero.act('Buduj', 'Nie masz wystarczającej ilości drewna sosnowego!')
  await hero.give('pine', 1)
  await hero.act('Buduj', 'Wybudowałeś swój pierwszy dom!')
  expect(await houseOf(game, hero)).toMatchObject({ name: 'Pod Dębem', rooms: 1, buildPoints: 5, value: 1 })
  expect((await hero.row()).gold).toBe(0)
  expect(await hero.resources()).toMatchObject({ mithril: 0, pine: 0 })
  await expect(hero.section('Rozbudowa domu')).toContainText('Brak wolnego miejsca.')
})

test('stary formularz budowy nie zburzy istniejącego domu', async ({ game }) => {
  const hero = await game.play({ gold: 10_000 })
  await own(game, hero, { buildPoints: 50 })
  await hero.goto('/domy/warsztat')
  await hero.page.getByLabel('Nazwa domu').fill('Drugi dom')
  await change(game, hero, { rooms: 1 })
  await hero.act('Buduj', 'Masz już zbudowany dom!')
})

test('rozbudowa domu o pokoje', async ({ game }) => {
  const hero = await game.play({ gold: 60_000, resources: { mithril: 100, pine: 200 } })
  await own(game, hero, { lands: 4, rooms: 1, value: 2, buildPoints: 50 })
  await hero.goto('/domy/warsztat')
  const section = hero.section('Rozbudowa domu')
  const rooms = section.getByRole('textbox', { name: 'Ile pokoi' })
  await rooms.fill('4')
  await hero.act('Rozbuduj dom', 'nie masz wolnej ziemi!')
  await rooms.fill('3')
  await hero.act('Rozbuduj dom', 'Nie masz tylu punktów budowlanych!')
  await rooms.fill('2')
  await expect(section).toContainText(
    'Koszt: 40 punktów budowlanych, 30 000 sztuk złota, 30 mithrilu, 60 drewna sosnowego',
  )
  await hero.act('Rozbuduj dom', 'Rozbudowałeś nieco swój dom, ale stracił on nieco na wartości.')
  // Wartość nie spada poniżej 1.
  expect(await houseOf(game, hero)).toMatchObject({ rooms: 3, value: 1, buildPoints: 10 })
  expect((await hero.row()).gold).toBe(30_000)
  const { mithril, pine } = await hero.resources()
  expect([mithril, pine]).toEqual([70, 140])
})

test('sypialnia i szafy zajmują wolne pokoje', async ({ game }) => {
  const hero = await game.play({ gold: 24_999, resources: { mithril: 50, pine: 1000 } })
  await own(game, hero, { lands: 5, rooms: 4, buildPoints: 200 })
  await hero.goto('/domy/warsztat')
  await hero.act('Wybuduj sypialnię', 'Nie masz tylu sztuk złota przy sobie!')
  await hero.set({ gold: 100_000 })
  const wardrobes = hero.section('Szafy').getByRole('textbox', { name: 'Ile szaf' })
  await hero.act('Wybuduj sypialnię', 'Wybudowałeś sypialnię.')
  await expect(hero.section('Sypialnia')).toContainText('Masz już sypialnię.')
  expect((await hero.row()).gold).toBe(75_000)
  await wardrobes.fill('4')
  await hero.act('Kup szafy', 'nie masz w nim wolnego miejsca!')
  // 10 000 + 10 000 + 20 000 sztuk złota.
  await wardrobes.fill('3')
  await hero.act('Kup szafy', 'Dostawiłeś nieco szaf do domu.')
  expect((await hero.row()).gold).toBe(35_000)
  expect(await houseOf(game, hero)).toMatchObject({ bedroom: true, wardrobes: 3, buildPoints: 120 })
  await hero.act('Kup szafy', 'nie masz w nim wolnego miejsca!')
})

test('nie ma miejsca na sypialnię ani drugiej sypialni', async ({ game }) => {
  const hero = await game.play({ gold: 100_000 })
  await own(game, hero, { lands: 1, rooms: 1, wardrobes: 1, buildPoints: 200 })
  await hero.goto('/domy/warsztat')
  await hero.act('Wybuduj sypialnię', 'nie masz w nim wolnego miejsca!')
  await hero.goto('/domy/warsztat')
  const build = hero.page.getByRole('button', { name: 'Wybuduj sypialnię' })
  await expect(build).toBeVisible()
  await change(game, hero, { wardrobes: 0, bedroom: true })
  await hero.act(build, 'Nie możesz wybudować sypialni, ponieważ masz już jedną!')
})

test('upiększanie podnosi wartość domu', async ({ game }) => {
  const materials = { adamantium: 40, crystal: 20, meteor: 9, yew: 40, elm: 20 }
  const hero = await game.play({ gold: 10_000, resources: materials })
  await own(game, hero, { rooms: 1, buildPoints: 25 })
  await hero.goto('/domy/warsztat')
  const section = hero.section('Upiększanie domu')
  await section.getByRole('textbox', { name: 'O ile podnieść' }).fill('3')
  await hero.act('Pracuj', 'Nie masz tylu punktów budowlanych!')
  await section.getByRole('textbox', { name: 'O ile podnieść' }).fill('2')
  await hero.act('Pracuj', 'Nie masz wystarczającej ilości kawałków meteorytu!')
  await hero.give('meteor', 1)
  await hero.act('Pracuj', 'Zwiększyłeś wartość swojego domu.')
  expect(await houseOf(game, hero)).toMatchObject({ value: 3, buildPoints: 5 })
  expect((await hero.row()).gold).toBe(0)
  expect(await hero.resources()).toMatchObject({ adamantium: 0, crystal: 0, meteor: 0, yew: 0, elm: 0 })
})

test('na pustej działce nie ma czego urządzać', async ({ game }) => {
  const hero = await game.play({ gold: 100_000 })
  await own(game, hero, { rooms: 1, buildPoints: 200 })
  const click = async (name: string, message: string) => {
    await change(game, hero, { rooms: 1 })
    await hero.goto('/domy/warsztat')
    const button = hero.page.getByRole('button', { name })
    await expect(button).toBeVisible()
    await change(game, hero, { rooms: 0 })
    await hero.act(button, message)
  }
  await click('Wybuduj sypialnię', 'Nie masz domu, aby budować sypialnię!')
  await click('Kup szafy', 'Nie masz domu, aby wstawić do niego szafy!')
  await click('Pracuj', 'Nie masz domu, aby go upiększać!')
})

// --- lista domów i sprzedaż ------------------------------------------------------------
test('lista domów pokazuje rodzaj, właściciela i współlokatora', async ({ game }) => {
  const hero = await game.play()
  const lodger = await game.createPlayer()
  const types = [
    { name: 'Marmurowy', rooms: 5021, value: 100, type: 'Pałac' },
    { name: 'Jasny', rooms: 5011, value: 99, type: 'Rezydencja' },
    { name: 'Ceglany', rooms: 5010, value: 50, type: 'Kamienica' },
    { name: 'Wiklinowy', rooms: 5005, value: 20, type: 'Wiejska chata' },
    { name: 'Krzywy', rooms: 5004, value: 5, type: 'Rudera' },
  ]
  const owners = []
  for (const { name, rooms, value } of types) {
    const owner = await game.createPlayer()
    owners.push(owner)
    await own(game, owner, { name, rooms, value, lands: rooms })
  }
  await change(game, owners[0]!, { lodgerId: lodger.id })
  await own(game, hero, { name: 'Działka' })
  await hero.goto('/domy/lista')
  for (const [index, { name, rooms, type }] of types.entries()) {
    const row = hero.page.getByRole('row').filter({ hasText: owners[index]!.name })
    await expect(row).toContainText(name)
    await expect(row).toContainText(type)
    await expect(row).toContainText(String(rooms))
    await expect(row).toContainText(index ? 'Brak' : lodger.name)
  }
  await expect(hero.page.getByRole('row').filter({ hasText: hero.name })).toHaveCount(0)
})

test('sprzedaż domu: oferta, zakup i pieniądze w banku', async ({ game }) => {
  const seller = await game.play()
  const lodger = await game.createPlayer()
  await own(game, seller, { name: 'Pod Jaworem', lands: 6, rooms: 5, value: 10, lodgerId: lodger.id })
  await seller.goto('/domy/moj')
  const offer = seller.section('Sprzedaż domu')
  await seller.act('Wystaw dom na sprzedaż', 'Podaj liczbę', { confirm: true })
  await offer.getByLabel('Cena w sztukach złota').fill('5000')
  await seller.act('Wystaw dom na sprzedaż', 'Wystawiłeś swój dom na sprzedaż za 5 000 sztuk złota.', {
    confirm: true,
  })
  expect(await houseOf(game, seller)).toMatchObject({ salePrice: 5000, lodgerId: null })
  expect(await lastLog(game, lodger)).toContain('Zostałeś wyrzucony z domu przez')
  await expect(seller.page.getByText('Nie masz domu w tym mieście!')).toBeVisible()

  const buyer = await game.play({ gold: 4999, gender: 'female' })
  await buyer.goto('/domy/na-sprzedaz')
  const row = buyer.page.getByRole('row').filter({ hasText: seller.name })
  await expect(row).toContainText('Wiejska chata')
  await buyer.act('Kup', 'Nie masz tylu sztuk złota przy sobie!', { within: row, confirm: true })
  await buyer.set({ gold: 6000 })
  await buyer.act('Kup', 'Kupiłeś dom.', { within: row, confirm: true })
  expect(await houseOf(game, seller)).toBeUndefined()
  expect(await houseOf(game, buyer)).toMatchObject({ name: 'Pod Jaworem', salePrice: null, rooms: 5 })
  expect((await buyer.row()).gold).toBe(1000)
  expect((await seller.row()).bank).toBe(15_000)
  expect(await lastLog(game, seller)).toContain(
    'zaakceptowała Twoją ofertę za dom. Dostałeś [b]5 000[/b] sztuk złota do banku.',
  )
})

test('wycofanie oferty i odmowy przy kupnie', async ({ game }) => {
  const hero = await game.play({ gold: 1000 })
  const rival = await game.createPlayer()
  const mine = await own(game, hero, { name: 'Moja chata', rooms: 1, salePrice: 100 })
  const other = await own(game, rival, { name: 'Cudza chata', rooms: 1, salePrice: 100 })
  const newHome = await own(game, hero)
  await hero.goto('/domy/na-sprzedaz')
  const myRow = hero.page.getByRole('row').filter({ hasText: hero.name })
  const otherRow = hero.page.getByRole('row').filter({ hasText: rival.name })
  await expect(otherRow.getByRole('button', { name: 'Kup' })).toHaveCount(0)
  await hero.act('Wycofaj', 'Nie możesz kupić domu, ponieważ posiadasz już jeden!', { within: myRow })
  const { houses } = game.schema
  await game.db.delete(houses).where(eq(houses.id, newHome.id))
  await hero.goto('/domy/na-sprzedaz')
  const buy = otherRow.getByRole('button', { name: 'Kup' })
  await expect(buy).toBeVisible()
  await game.db.update(houses).set({ salePrice: null }).where(eq(houses.id, other.id))
  await hero.act(buy, 'Ten dom nie jest na sprzedaż!', { confirm: true })
  await game.db.update(houses).set({ salePrice: 100 }).where(eq(houses.id, other.id))
  await hero.goto('/domy/na-sprzedaz')
  await expect(buy).toBeVisible()
  await game.db.delete(houses).where(eq(houses.id, other.id))
  await hero.act(buy, 'Nie ma takiego domu!', { confirm: true })
  await hero.act('Wycofaj', 'Wycofałeś swoją ofertę.', { within: myRow })
  expect((await houseOf(game, hero))!).toMatchObject({ id: mine.id, salePrice: null })
})

// --- życie w domu ----------------------------------------------------------------------
test('zmiana nazwy domu', async ({ game }) => {
  const hero = await game.play()
  await own(game, hero, { name: 'Stara nazwa', rooms: 1 })
  await hero.goto('/domy/moj')
  await hero.act('Zmień nazwę', 'Podaj nazwę domu!')
  await hero.page.getByLabel('Nowa nazwa domu').fill('Zajazd [b]Smok[/b]')
  await hero.act('Zmień nazwę', 'Zmieniłeś nazwę domu na: Zajazd (b)Smok(/b).')
  expect((await houseOf(game, hero))?.name).toBe('Zajazd [b]Smok[/b]')
  await expect(hero.page.getByLabel('Twój dom', { exact: true })).toContainText('Zajazd [b]Smok[/b]')
})

test('współlokator: zaproszenie, odmowy i wyrzucenie', async ({ game }) => {
  const hero = await game.play()
  const lodger = await game.createPlayer()
  const landlord = await game.createPlayer()
  const tenant = await game.createPlayer()
  await own(game, landlord, { lands: 4, rooms: 4, lodgerId: tenant.id })
  await own(game, hero, { lands: 4, rooms: 4 })
  await hero.goto('/domy/moj')
  const invite = async (playerId: number, message: string) => {
    const field = hero.page.getByLabel('Współlokator', { exact: true })
    await field.fill(String(playerId))
    // Otwarta lista podpowiedzi zasłoniłaby przycisk.
    await field.blur()
    await hero.act('Dodaj współlokatora', message)
  }
  await hero.act('Dodaj współlokatora', 'Podaj gracza')
  await invite(landlord.id, 'Ten gracz nie może być współlokatorem, ponieważ posiada własny dom!')
  await invite(tenant.id, 'Ten gracz mieszka już w innym domu!')
  await invite(2_000_000_000, 'Nie ma takiego gracza!')
  await hero.goto('/domy/moj')
  await hero.pickPlayer('Współlokator', lodger)
  await change(game, hero, { rooms: 3 })
  await hero.act('Dodaj współlokatora', 'Twój dom jest zbyt mały, aby dodać współlokatora!')
  await change(game, hero, { rooms: 4 })
  await hero.goto('/domy/moj')
  await hero.pickPlayer('Współlokator', lodger)
  await hero.act('Dodaj współlokatora', 'Dodałeś współlokatora do domu.')
  expect((await houseOf(game, hero))?.lodgerId).toBe(lodger.id)
  expect(await lastLog(game, lodger)).toContain('Zostałeś zaproszony do [url=/domy/moj]domu[/url] przez')

  await hero.act('Usuń współlokatora', 'Usunąłeś współlokatora z domu.', { confirm: true })
  expect(await houseOf(game, hero)).toMatchObject({ lodgerId: null, lodgerMovedOut: true })
  expect(await lastLog(game, lodger)).toContain('Zostałeś wyrzucony z domu przez')
  await invite(lodger.id, 'Twój poprzedni współlokator jeszcze pakuje walizki')
})

test('współlokator korzysta z domu, ale nim nie rządzi', async ({ game }) => {
  const owner = await game.createPlayer()
  const hero = await game.play({ gold: 10_000, resources: { pine: 150 } })
  await own(game, owner, { lands: 4, rooms: 4, lodgerId: hero.id })
  await hero.goto('/domy/moj')
  await expect(hero.section('Sprzedaż domu')).toHaveCount(0)
  await expect(hero.section('Drugi mieszkaniec domu')).toHaveCount(0)
  await hero.goto('/domy/warsztat')
  await hero.act('Kup szafy', 'Dostawiłeś nieco szaf do domu.')
  expect(await houseOf(game, owner)).toMatchObject({ wardrobes: 1, buildPoints: 0 })
  await hero.goto('/domy/moj')
  await hero.act('Opuść dom', 'Opuszczasz dom.', { confirm: true })
  expect(await houseOf(game, owner)).toMatchObject({ lodgerId: null, lodgerMovedOut: true })
  await expect(hero.page.getByText('Nie masz domu w tym mieście!')).toBeVisible()
})

test('nieaktualna strona domu nie daje praw ani współlokatorom, ani właścicielom', async ({ game }) => {
  const other = await game.createPlayer()
  const hero = await game.play()
  const house = await own(game, hero, { lands: 4, rooms: 4, lodgerId: other.id })
  const { houses } = game.schema
  await hero.goto('/domy/moj')
  const remove = hero.page.getByRole('button', { name: 'Usuń współlokatora' })
  await expect(remove).toBeVisible()
  await game.db.update(houses).set({ ownerId: other.id, lodgerId: hero.id }).where(eq(houses.id, house.id))
  await hero.act(remove, 'Tylko właściciel domu może to zrobić!', { confirm: true })
  const leave = hero.page.getByRole('button', { name: 'Opuść dom' })
  await expect(leave).toBeVisible()
  await game.db.update(houses).set({ ownerId: hero.id, lodgerId: null }).where(eq(houses.id, house.id))
  await hero.act(leave, 'To Twój dom. Możesz go najwyżej sprzedać.', { confirm: true })
  await change(game, hero, { lodgerId: other.id })
  await hero.goto('/domy/moj')
  await expect(remove).toBeVisible()
  await change(game, hero, { lodgerId: null })
  await hero.act(remove, 'Nie masz współlokatora!', { confirm: true })
  const invite = hero.page.getByRole('button', { name: 'Dodaj współlokatora' })
  await expect(invite).toBeVisible()
  await hero.pickPlayer('Współlokator', other)
  await change(game, hero, { lodgerId: other.id })
  await hero.act(invite, 'Masz już współlokatora!')
})

test('odpoczynek w sypialni raz na dzień', async ({ game }) => {
  const hero = await game.play({ energy: 10, hp: 2, maxHp: 100, mana: 0 })
  await own(game, hero, { lands: 3, rooms: 3, value: 40 })
  await hero.goto('/domy/moj')
  await expect(hero.section('Sypialnia')).toHaveCount(0)
  await change(game, hero, { bedroom: true })
  await hero.goto('/domy/moj')
  await hero.set({ hp: 0 })
  await hero.act('Odpocznij', 'Nie możesz odpoczywać, ponieważ jesteś martwy!')
  await hero.set({ hp: 2 })
  // 25 × 7 / 25 + 3 pokoje = 10 energii; 40% ze 100 punktów życia i z 6 punktów magii (w górę).
  await hero.roll(25)
  await hero.act('Odpocznij', 'odzyskałeś 10 energii, 40 punktów życia oraz 3 punkty magii.')
  expect(await hero.row()).toMatchObject({ energy: 20, hp: 42, mana: 3, restedAtHome: true })
  await expect(hero.section('Sypialnia')).toContainText('Dzisiaj już odpoczywałeś.')
  await hero.act('Odpocznij', 'Możesz odpoczywać tylko raz na dzień!')
  // Zapas energii ma granicę: 77 dziennych przydziałów, czyli 539.
  await hero.set({ restedAtHome: false, energy: 535, hp: 100 })
  await hero.roll(40)
  await hero.act('Odpocznij', 'odzyskałeś 4 energii, 0 punktów życia')
  expect((await hero.row()).energy).toBe(539)
  await hero.goto('/domy/moj')
  await expect(hero.section('Sypialnia')).toBeVisible()
  await change(game, hero, { bedroom: false })
  await hero.act('Odpocznij', 'Nie możesz odpoczywać, ponieważ nie masz sypialni!')
})

test('sen w sypialni wylogowuje i trwa do następnego logowania', async ({ game }) => {
  const owner = await game.createPlayer()
  const hero = await game.play()
  await own(game, owner, { lands: 4, rooms: 4, bedroom: true, lodgerId: hero.id })
  await hero.goto('/domy/moj')
  const sleep = hero.page.getByRole('button', { name: 'Idź spać' })
  await expect(sleep).toBeVisible()
  await change(game, owner, { bedroom: false })
  await hero.act(sleep, 'nie masz sypialni!')
  await change(game, owner, { bedroom: true })
  await hero.goto('/domy/moj')
  await sleep.click()
  await expect(hero.page.getByRole('link', { name: 'Zaloguj się' })).toBeVisible()
  expect((await hero.row()).asleep).toBe(true)
  await hero.goto('/logowanie')
  await hero.page.getByLabel('E-mail').fill((await hero.row()).email)
  await hero.page.getByLabel('Hasło').fill(PASSWORD)
  await hero.page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(hero.page.getByTestId('gold')).toBeVisible()
  expect((await hero.row()).asleep).toBe(false)
})

// --- szafy -----------------------------------------------------------------------------
test('szafy: chowanie i wyjmowanie przedmiotów', async ({ game }) => {
  const hero = await game.play()
  const sword = {
    name: 'miecz testowy',
    type: 'weapon',
    power: 5,
    durability: 20,
    maxDurability: 20,
  } as const
  await own(game, hero, { lands: 2, rooms: 2, wardrobes: 1 })
  await hero.giveItem(sword, { amount: 120 })
  await hero.goto('/domy/moj/szafy')
  const store = hero.section('Schowaj przedmiot w szafie')
  await hero.act('Schowaj', 'Podaj, o który przedmiot chodzi!')
  const [inBackpack] = await itemsIn(game, hero, 'backpack')
  await store.getByLabel('Przedmiot').selectOption(String(inBackpack!.id))
  const amount = store.getByRole('textbox', { name: 'Ile sztuk schować' })
  await amount.fill('121')
  await hero.act('Schowaj', 'Nie masz tylu przedmiotów tego typu!')
  await amount.fill('101')
  await hero.act('Schowaj', 'Nie masz tyle miejsca w szafach!')
  await amount.fill('60')
  await hero.act('Schowaj', 'Schowałeś 60 szt. miecz testowy w domu.')
  await expect(amount).toHaveValue('1')
  await amount.fill('40')
  await hero.act('Schowaj', 'Schowałeś 40 szt.')
  expect(await itemsIn(game, hero, 'house')).toMatchObject([{ amount: 100, town: 'altara' }])
  expect(await itemsIn(game, hero, 'backpack')).toMatchObject([{ amount: 20 }])
  await expect(hero.page.getByText('Twoich przedmiotów w nich: 100 z 100')).toBeVisible()

  const row = hero.page.getByRole('row').filter({ hasText: 'miecz testowy' })
  await row.getByLabel('Ile sztuk').fill('101')
  await hero.act('Weź', 'Nie masz tylu przedmiotów w szafach!', { within: row })
  await row.getByLabel('Ile sztuk').fill('30')
  await hero.act('Weź', 'Wziąłeś z domu 30 szt. miecz testowy.', { within: row })
  expect(await itemsIn(game, hero, 'backpack')).toMatchObject([{ amount: 50 }])
  await hero.act('Weź', 'Wziąłeś z domu 70 szt.', { within: row })
  expect(await itemsIn(game, hero, 'house')).toEqual([])
  expect(await itemsIn(game, hero, 'backpack')).toMatchObject([{ amount: 120, town: null }])
  await expect(hero.page.getByText('Szafy świecą pustkami.')).toBeVisible()
})

test('strzały z szafy trafiają do napoczętego kołczanu', async ({ game }) => {
  const hero = await game.play()
  const arrows = { name: 'Strzały testowe', type: 'arrows', power: 3, maxDurability: 35 } as const
  await own(game, hero, { rooms: 1, wardrobes: 1 })
  await hero.giveItem({ ...arrows, durability: 20 }, { place: 'house', town: 'altara' })
  await hero.giveItem({ ...arrows, durability: 25 })
  await hero.goto('/domy/moj/szafy')
  await hero.act('Weź', 'Wziąłeś z domu 1 szt. Strzały testowe.')
  const quivers = await itemsIn(game, hero, 'backpack')
  expect(quivers.map((item) => item.durability).sort()).toEqual([10, 35])
})

test('domownicy nie widzą swoich rzeczy, a szafy są w każdym mieście osobne', async ({ game }) => {
  const owner = await game.createPlayer()
  const hero = await game.play()
  const helmet = {
    name: 'hełm testowy',
    type: 'helmet',
    power: 5,
    durability: 20,
    maxDurability: 20,
  } as const
  await own(game, owner, { lands: 4, rooms: 4, wardrobes: 1, lodgerId: hero.id })
  await own(game, hero, { town: 'ardulith', rooms: 1, wardrobes: 1 })
  await hero.giveItem(helmet, { place: 'house', town: 'ardulith' })
  await game.db
    .insert(game.schema.items)
    .values({ ...helmet, ownerId: owner.id, place: 'house', town: 'altara' })
  await hero.goto('/domy/moj/szafy')
  await expect(hero.page.getByText('Szafy świecą pustkami.')).toBeVisible()
  await expect(hero.section('Schowaj przedmiot w szafie')).toContainText('Nie masz w plecaku żadnych')

  await hero.set({ location: 'ardulith' })
  await hero.goto('/domy/moj/szafy')
  const take = hero.page.getByRole('button', { name: 'Weź' })
  await expect(take).toBeVisible()
  await hero.set({ location: 'altara' })
  await hero.act(take, 'Ten przedmiot leży w domu w innym mieście!')
  await change(game, owner, { wardrobes: 0 })
  await hero.set({ location: 'ardulith' })
  await hero.goto('/domy/moj/szafy')
  await expect(take).toBeVisible()
  await hero.set({ location: 'altara' })
  await hero.act(take, 'Nie możesz składować przedmiotów w domu, ponieważ nie masz szaf!')
  await expect(hero.page.getByRole('link', { name: 'Kup je w warsztacie' })).toBeVisible()
})
