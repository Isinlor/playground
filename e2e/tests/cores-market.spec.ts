import { eq } from 'drizzle-orm'
import { coreRow, coresOf, giveCore, lastLog, updateCore } from '../support/cores.ts'
import { expect, type Session, test } from '../support/fixtures.ts'

const MARKET = '/targowisko/chowance'
const rows = (hero: Session) => hero.page.getByRole('table', { name: 'Oferty' }).locator('tbody tr')
/** Rynek jest wspólny dla wszystkich testów, więc oglądamy oferty jednego sprzedawcy. */
async function browse(hero: Session, seller: { id: number }): Promise<void> {
  await hero.goto(MARKET)
  await hero.page.getByLabel('Sprzedający', { exact: true }).fill(String(seller.id))
  const filtered = hero.page.waitForResponse((response) =>
    decodeURIComponent(response.url()).includes(`"sellerId":${seller.id}`),
  )
  await hero.page.getByRole('button', { name: 'Pokaż' }).click()
  await filtered
}

test('wystawienie, zmiana ceny i wycofanie oferty', async ({ game }) => {
  const hero = await game.play({ location: 'town3' })
  const wolf = await giveCore(game, hero, { name: 'Burek' })
  await browse(hero, hero)
  await expect(hero.page.getByText('Nie ma takich ofert.')).toBeVisible()
  const form = hero.section('Twoje oferty')
  await form.getByLabel('Chowaniec').selectOption(String(wolf.id))
  await hero.act('Dodaj ofertę', /cen|liczb/i)
  await form.getByLabel('Cena').fill('5k')
  await hero.act('Dodaj ofertę', 'Wystawiłeś chowańca na sprzedaż.')
  expect(await coreRow(game, wolf.id)).toMatchObject({ status: 'market', price: 5000 })
  await expect(rows(hero)).toHaveCount(1)
  await expect(rows(hero)).toContainText('Twoja oferta')

  await hero.page.getByRole('button', { name: 'Zmień cenę' }).click()
  const price = hero.page.getByLabel('Nowa cena: Burek (Wilk)')
  await hero.page.getByRole('button', { name: 'Anuluj' }).click()
  await expect(price).toHaveCount(0)
  await hero.page.getByRole('button', { name: 'Zmień cenę' }).click()
  await hero.act('Zapisz cenę', 'oferta już tyle kosztuje')
  await price.fill('700')
  await hero.act('Zapisz cenę', 'Zmieniłeś cenę.')
  await expect(rows(hero)).toContainText('700')

  await hero.act('Wycofaj', 'Wycofałeś ofertę sprzedaży chowańca.')
  expect(await coreRow(game, wolf.id)).toMatchObject({ status: 'idle', price: null })
  await expect(form.getByLabel('Chowaniec').getByRole('option')).toHaveCount(2)
})

test('oferta z karty chowańca', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const wolf = await giveCore(game, hero)
  await hero.goto(`/chowance/moje/${wolf.id}`)
  await hero.page.getByLabel('Cena').fill('1234')
  await hero.act('Sprzedaj', 'Wystawiłeś chowańca na sprzedaż.')
  await expect(hero.page.getByLabel('Cechy chowańca')).toContainText(
    'Wystawiony na sprzedaż (1 234 sztuk złota)',
  )
  await expect(hero.section('Przekazanie')).toHaveCount(0)
  await hero.act('Wycofaj ofertę', 'Wycofałeś ofertę sprzedaży chowańca.')
  await expect(hero.page.getByRole('button', { name: 'Sprzedaj' })).toBeVisible()

  const refusals = [
    [{ hp: 0 }, 'Nie możesz sprzedać martwego chowańca.'],
    [{ status: 'arena' }, 'Najpierw zabierz go z areny.'],
    [{ status: 'market', price: 1 }, 'Ten chowaniec jest już wystawiony na sprzedaż.'],
    [{ status: 'outpost' }, 'który znajduje się w Strażnicy'],
    [{ ownerId: (await game.createPlayer()).id }, 'To nie Twój chowaniec!'],
  ] as const
  for (const [change, message] of refusals) {
    await updateCore(game, wolf.id, { hp: 180, status: 'idle', price: null, ownerId: hero.id })
    await hero.page.reload()
    await hero.page.getByLabel('Cena').fill('10')
    await updateCore(game, wolf.id, change)
    await hero.act('Sprzedaj', message)
  }
  await updateCore(game, wolf.id, { hp: 180, status: 'idle', price: null, ownerId: hero.id })
  await hero.page.reload()
  await hero.page.getByLabel('Cena').fill('10')
  const { cores } = game.schema
  await game.db.delete(cores).where(eq(cores.id, wolf.id))
  await hero.act('Sprzedaj', 'Nie ma takiego chowańca!')
})

test('zakup', async ({ game }) => {
  const seller = await game.createPlayer({ bank: 0 })
  const hero = await game.play({ gold: 999, gender: 'female' })
  const wolf = await giveCore(game, seller, { status: 'market', price: 1000, separatePen: true })
  await browse(hero, seller)
  await hero.act('Kup', 'Nie stać Cię na zakup tego chowańca.', { confirm: true })
  await hero.set({ gold: 5000 })
  await browse(hero, seller)
  await expect(rows(hero)).toContainText('1 000')
  await updateCore(game, wolf.id, { price: 1500 })
  await hero.act('Kup', 'Sprzedający właśnie zmienił cenę.', { confirm: true })
  await expect(rows(hero)).toContainText('1 500')
  await hero.act('Kup', 'Kupiłeś chowańca. Został on przetransportowany na Twoją polanę.', { confirm: true })
  expect(await coreRow(game, wolf.id)).toMatchObject({
    ownerId: hero.id,
    status: 'idle',
    price: null,
    separatePen: false,
  })
  expect((await hero.row()).gold).toBe(3500)
  const { players } = game.schema
  const [paid] = await game.db.select().from(players).where(eq(players.id, seller.id))
  expect(paid!.bank).toBe(1500)
  expect(await lastLog(game, seller)).toMatch(
    /kupiła chowańca \[b\]Wilk\[\/b\]\. Dostałeś 1.500 sztuk złota do banku\./,
  )
})

test('oferta zniknęła albo okazała się własna', async ({ game }) => {
  const seller = await game.createPlayer()
  const hero = await game.play({ gold: 5000 })
  const wolf = await giveCore(game, seller, { status: 'market', price: 10 })
  await browse(hero, seller)
  await expect(rows(hero)).toHaveCount(1)
  await updateCore(game, wolf.id, { ownerId: hero.id })
  await hero.act('Kup', 'Kupiłeś chowańca od samego siebie.', { confirm: true })
  await updateCore(game, wolf.id, { ownerId: seller.id })
  await browse(hero, seller)
  await expect(rows(hero)).toHaveCount(1)
  await updateCore(game, wolf.id, { status: 'idle', price: null })
  await hero.act('Kup', 'Nie ma takiej oferty.', { confirm: true })
  expect((await hero.row()).gold).toBe(5000)
})

test('cudzej oferty nie da się wycofać', async ({ game }) => {
  const hero = await game.play()
  const other = await game.createPlayer()
  const wolf = await giveCore(game, hero, { status: 'market', price: 10 })
  await browse(hero, hero)
  await expect(rows(hero)).toHaveCount(1)
  await updateCore(game, wolf.id, { ownerId: other.id })
  await hero.act('Wycofaj', 'Nie ma takiej oferty.')
  expect((await coreRow(game, wolf.id))!.status).toBe('market')
})

test('wycofanie wszystkich własnych ofert', async ({ game }) => {
  const hero = await game.play()
  await giveCore(game, hero, { status: 'market', price: 10 })
  await giveCore(game, hero, { status: 'market', price: 20 })
  const fighter = await giveCore(game, hero, { status: 'arena' })
  await hero.goto(MARKET)
  await hero.act('Wycofaj wszystkie swoje oferty', 'Wycofałeś wszystkie swoje oferty.', { confirm: true })
  expect((await coresOf(game, hero)).map((core) => core.status)).toEqual(['idle', 'idle', 'arena'])
  await hero.act('Wycofaj wszystkie swoje oferty', 'Nie masz na rynku żadnych ofert.', { confirm: true })
  expect((await coreRow(game, fighter.id))!.status).toBe('arena')
})

test('filtry i sortowanie', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  const offer = { status: 'market' } as const
  await giveCore(game, seller, { ...offer, speciesId: 2, name: 'Pierwszy', price: 30 })
  await giveCore(game, seller, { ...offer, name: 'Drugi', price: 10, gender: 'female' })
  await giveCore(game, seller, { ...offer, speciesId: 30, name: 'Trzeci', price: 20 })
  await browse(hero, seller)
  const names = (...expected: string[]) =>
    expect(rows(hero).getByRole('link', { name: /Pierwszy|Drugi|Trzeci/ })).toHaveText(
      expected.map((name) => new RegExp(name)),
    )
  await names('Pierwszy', 'Drugi', 'Trzeci')
  await hero.page.getByRole('button', { name: 'Cena' }).click()
  await names('Drugi', 'Trzeci', 'Pierwszy')
  await hero.page.getByRole('button', { name: 'Cena' }).click()
  await names('Pierwszy', 'Trzeci', 'Drugi')
  await expect(hero.page.getByRole('columnheader', { name: 'Cena' })).toHaveAttribute(
    'aria-sort',
    'descending',
  )

  const filters = hero.section('Szukaj ofert')
  const show = () => filters.getByRole('button', { name: 'Pokaż' }).click()
  await filters.getByLabel('Gatunek').selectOption('Wilk')
  await show()
  await names('Drugi')
  await filters.getByLabel('Gatunek').selectOption('Wszystkie')
  await filters.getByLabel('Płeć').selectOption('Samiec')
  await show()
  await names('Pierwszy', 'Trzeci')
  for (const label of ['Min. atak', 'Min. obrona', 'Min. szybkość', 'Min. punkty życia']) {
    // Czarny smok przewyższa Sokoła w każdej z cech.
    await filters.getByLabel(label).fill('175')
    await show()
    await names('Trzeci')
    await filters.getByLabel(label).fill('')
    await show()
    await names('Pierwszy', 'Trzeci')
  }
  await filters.getByRole('button', { name: 'Resetuj' }).click()
  await expect(filters.getByLabel('Płeć')).toHaveValue('Dowolna')
  await expect(hero.page.getByText(/^Znalezione oferty: \d/)).toBeVisible()
})

test('strony ofert', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  for (let price = 1; price <= 31; price++) await giveCore(game, seller, { status: 'market', price })
  await browse(hero, seller)
  await expect(hero.page.getByText('Znalezione oferty: 31')).toBeVisible()
  await expect(rows(hero)).toHaveCount(30)
  await hero.page.getByRole('button', { name: 'Cena' }).click()
  await expect(rows(hero).first()).toContainText(seller.name)
  await hero.page.getByRole('button', { name: 'Strona 2' }).click()
  await expect(rows(hero)).toHaveCount(1)
  await expect(rows(hero).getByRole('cell').nth(7)).toHaveText('31')
  // Po zakupie ostatniej oferty strona 2 znika, więc lista wraca na pierwszą.
  await hero.set({ gold: 100 })
  await hero.act('Kup', 'Kupiłeś chowańca.', { confirm: true })
  await expect(rows(hero)).toHaveCount(30)
})

test('skrytobójstwo na rynku', async ({ game }) => {
  const rogue = await game.play({
    class: 'rogue',
    intelligence: 200,
    agility: 9000,
    speed: 200,
    energy: 100,
    level: 20,
  })
  const seller = await game.createPlayer()
  const deer = await giveCore(game, seller, { speciesId: 4, status: 'market', price: 10 })
  const other = await giveCore(game, seller, { speciesId: 1, status: 'market', price: 10 })
  await browse(rogue, seller)
  await rogue.roll(1)
  await rogue.act(rows(rogue).nth(1).getByRole('button', { name: 'Zabij' }), 'po rynku chowańców', {
    confirm: true,
  })
  expect(await coreRow(game, deer.id)).toMatchObject({ hp: 0, maxHp: 78, status: 'idle', price: null })
  expect(await lastLog(game, seller)).toContain('Z rynku chowańców doszły Cię niepokojące wieści.')
  await expect(rows(rogue)).toHaveCount(1)
  await rogue.roll(100)
  await rogue.act('Zabij', 'znalazłeś się w lochach!', { confirm: true })
  expect((await coreRow(game, other.id))!.status).toBe('market')
  expect(await lastLog(game, seller)).toContain('na rynku chowańców')
})
