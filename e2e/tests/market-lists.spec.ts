import type { Locator } from '@playwright/test'
import { expect, type Session, test, uniqueName } from '../support/fixtures.ts'
import {
  browseOffers,
  MARKETS,
  offerAstral,
  offerItem,
  offerPotion,
  offerResource,
  offerRows,
  POTION,
  RING,
  SWORD,
} from '../support/market.ts'

const names = (hero: Session, expected: string[]) =>
  expect(offerRows(hero).locator('td:first-child')).toHaveText(expected.map((name) => new RegExp(name)))

const columnOf = (hero: Session, name: string) =>
  hero.page.getByRole('table', { name: 'Oferty', exact: true }).getByRole('columnheader', { name })

/** Klika nagłówki po dwa razy i sprawdza kolejność rosnącą, a potem malejącą. */
async function checkSorting(hero: Session, orders: Record<string, string[]>): Promise<void> {
  for (const [column, ascending] of Object.entries(orders)) {
    const header = columnOf(hero, column)
    await header.getByRole('button').click()
    await expect(header).toHaveAttribute('aria-sort', 'ascending')
    await names(hero, ascending)
    await header.getByRole('button').click()
    await expect(header).toHaveAttribute('aria-sort', 'descending')
    await names(hero, ascending.toReversed())
  }
}

/** Oferty jednego sprzedawcy są pod tym względem równe, więc idą od najnowszej. */
async function checkSellerSorting(hero: Session, newestFirst: string[]): Promise<void> {
  const header = columnOf(hero, 'Sprzedający')
  await header.getByRole('button').click()
  await expect(header).toHaveAttribute('aria-sort', 'ascending')
  await names(hero, newestFirst)
}

type Filter = [label: string, value: string, expected: string[]]
/** Ustawia po jednym filtrze i czyści go, zanim przejdzie do następnego. */
async function checkFilters(hero: Session, all: string[], filters: Filter[]): Promise<void> {
  const form = hero.section('Szukaj ofert')
  const show = () => form.getByRole('button', { name: 'Pokaż' }).click()
  const isSelect = (field: Locator) => field.evaluate((element) => element.tagName === 'SELECT')
  for (const [label, value, expected] of filters) {
    const field = form.getByLabel(label, { exact: true })
    const select = await isSelect(field)
    const before = await field.inputValue()
    if (select) await field.selectOption(value)
    else await field.fill(value)
    await show()
    if (expected.length) await names(hero, expected)
    else await expect(hero.page.getByText('Nie ma takich ofert.')).toBeVisible()
    if (select) await field.selectOption({ label: before })
    else await field.fill('')
    await show()
    await names(hero, all)
  }
}

test('przedmioty: sortowanie i filtry', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  await offerItem(
    game,
    seller,
    {
      name: 'Łuk_długi',
      type: 'bow',
      power: 5,
      minLevel: 10,
      durability: 30,
      maxDurability: 60,
      speedBonus: 2,
      agilityPenalty: -3,
    },
    { amount: 1, price: 30 },
  )
  await offerItem(
    game,
    seller,
    { ...SWORD, power: 20, agilityPenalty: 5, poison: 7 },
    { amount: 3, price: 10 },
  )
  await offerItem(
    game,
    seller,
    {
      name: 'Zbroja',
      type: 'armor',
      power: 40,
      minLevel: 20,
      durability: 50,
      maxDurability: 60,
      speedBonus: 1,
      agilityPenalty: 10,
    },
    { amount: 2, price: 20 },
  )
  await browseOffers(hero, '/targowisko/przedmioty', seller)
  const [bow, sword, armor] = ['Łuk', 'Miecz', 'Zbroja'] as const
  await names(hero, [armor, sword, bow])
  await expect(offerRows(hero).nth(1)).toContainText('(broń, zatrucie 7)')
  await expect(offerRows(hero).nth(2)).toContainText('30/60')
  await checkFilters(
    hero,
    [armor, sword, bow],
    [
      ['Rodzaj', 'Zbroja', [armor]],
      ['Nazwa', 'IEC', [sword]],
      ['Nazwa', '*uk*', [bow]],
      ['Nazwa', 'uk*', []],
      ['Nazwa', '_', [bow]],
      ['Min. poziom', '10', [armor, bow]],
      ['Maks. poziom', '10', [sword, bow]],
      ['Maks. cena', '20', [armor, sword]],
      ['Min. moc', '20', [armor, sword]],
      ['Min. premia do szybkości', '2', [bow]],
      ['Min. premia do zręczności', '3', [bow]],
      ['Min. wytrzymałość', '60', [armor, bow]],
    ],
  )
  await checkSorting(hero, {
    Nazwa: [bow, sword, armor],
    Poziom: [sword, bow, armor],
    Moc: [bow, sword, armor],
    'Wytrz.': [sword, bow, armor],
    'Szyb.': [sword, armor, bow],
    'Zręcz.': [armor, sword, bow],
    Ilość: [bow, armor, sword],
    Cena: [sword, armor, bow],
  })

  await hero.page.getByRole('button', { name: 'Resetuj' }).click()
  await expect(hero.page.getByLabel('Sprzedający', { exact: true })).toHaveValue('')
})

test('przedmioty: sortowanie po sprzedawcy i filtr z podpowiedzi', async ({ game }) => {
  const hero = await game.play()
  const goods = uniqueName('Topór')
  const [zenon, adam] = [uniqueName('Zenon'), uniqueName('Adam')]
  const first = await game.createPlayer({ name: zenon })
  await offerItem(game, first, { ...SWORD, name: goods })
  await offerItem(game, await game.createPlayer({ name: adam }), { ...SWORD, name: goods })
  await hero.goto('/targowisko/przedmioty')
  await hero.page.getByLabel('Nazwa', { exact: true }).fill(goods)
  await hero.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(offerRows(hero)).toHaveCount(2)
  await hero.page.getByRole('button', { name: 'Sprzedający' }).click()
  await expect(offerRows(hero).first()).toContainText(adam)
  await hero.page.getByRole('button', { name: 'Sprzedający' }).click()
  await expect(offerRows(hero).first()).toContainText(zenon)
  await hero.pickPlayer('Sprzedający', first)
  await hero.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(offerRows(hero)).toHaveCount(1)
  await expect(offerRows(hero)).toContainText(zenon)
})

test('pierścienie: sortowanie, wyszukiwanie i spis', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  const [strong, weak] = [uniqueName('Sygnet'), uniqueName('Obrączka')]
  await offerItem(game, seller, { ...RING, name: strong, power: 9, minLevel: 1 }, { amount: 2, price: 5 })
  await offerItem(game, seller, { ...RING, name: weak, power: 2, minLevel: 8 }, { amount: 5, price: 3 })
  await offerItem(game, seller, { ...RING, name: weak, power: 3, minLevel: 9 }, { amount: 7, price: 4 })
  await offerItem(game, seller, SWORD)
  await browseOffers(hero, '/targowisko/pierscienie', seller)
  await names(hero, [weak, weak, strong])
  await checkFilters(hero, [weak, weak, strong], [['Nazwa', 'Sygnet*', [strong]]])
  await checkSorting(hero, {
    Nazwa: [weak, weak, strong],
    Premia: [weak, weak, strong],
    Poziom: [strong, weak, weak],
    Ilość: [strong, weak, weak],
    Cena: [weak, weak, strong],
  })

  const summary = hero.section('Spis wszystkich ofert')
  const row = summary.getByRole('row', { name: new RegExp(weak) })
  await expect(row.getByRole('cell')).toHaveText([weak, '2', '12', 'Pokaż'])
  await row.getByRole('button', { name: `Pokaż oferty: ${weak}` }).click()
  await names(hero, [weak, weak])
  await expect(hero.page.getByLabel('Nazwa', { exact: true })).toHaveValue(weak)
  await expect(hero.page.getByLabel('Sprzedający', { exact: true })).toHaveValue('')
})

test('minerały: sortowanie i filtry', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  await offerResource(game, seller, 'steel', { amount: 1500, price: 30 })
  await offerResource(game, seller, 'elm', { amount: 3, price: 10 })
  await offerResource(game, seller, 'coal', { amount: 20, price: 20 })
  await offerResource(game, seller, 'illani', { amount: 20, price: 20 })
  await browseOffers(hero, '/targowisko/mineraly', seller)
  const [steel, elm, coal] = ['Sztabki stali', 'Drewno z wiązu', 'Bryły węgla'] as const
  await names(hero, [coal, elm, steel])
  await expect(offerRows(hero).nth(2)).toContainText('1 500')
  await checkFilters(
    hero,
    [coal, elm, steel],
    [
      ['Nazwa', 'Drewno z wiązu', [elm]],
      ['Nazwa', 'Mithril', []],
    ],
  )
  await checkSorting(hero, {
    Nazwa: [coal, elm, steel],
    Ilość: [elm, coal, steel],
    Cena: [elm, coal, steel],
  })
  await checkSellerSorting(hero, [coal, elm, steel])
})

test('zioła: sortowanie i filtry', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  await offerResource(game, seller, 'nutari', { amount: 5, price: 7 })
  await offerResource(game, seller, 'dynallca', { amount: 9, price: 3 })
  await offerResource(game, seller, 'illani_seeds', { amount: 7, price: 5 })
  await offerResource(game, seller, 'coal')
  await browseOffers(hero, '/targowisko/ziola', seller)
  const [nutari, dynallca, seeds] = ['Nutari', 'Dynallca', 'Nasiona Illani'] as const
  await names(hero, [seeds, dynallca, nutari])
  await checkFilters(hero, [seeds, dynallca, nutari], [['Nazwa', 'Nasiona Illani', [seeds]]])
  await checkSorting(hero, {
    Nazwa: [dynallca, seeds, nutari],
    Ilość: [nutari, seeds, dynallca],
    Cena: [dynallca, seeds, nutari],
  })
  await checkSellerSorting(hero, [seeds, dynallca, nutari])
})

test('mikstury: sortowanie i filtry', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  const effects = { life: 'Leczy', mana: 'Odnawia manę', venom: 'Zatruwa broń' }
  await offerPotion(game, seller, { ...POTION, effect: effects.life }, { amount: 4, price: 9 })
  await offerPotion(
    game,
    seller,
    { name: 'Mikstura many', type: 'mana', effect: effects.mana, power: 10 },
    { amount: 2, price: 6 },
  )
  await offerPotion(
    game,
    seller,
    { name: 'Jad', type: 'poison', effect: effects.venom, power: 20 },
    { amount: 3, price: 8 },
  )
  await browseOffers(hero, '/targowisko/mikstury', seller)
  const [life, mana, venom] = ['Mikstura życia', 'Mikstura many', 'Jad'] as const
  await names(hero, [venom, mana, life])
  await checkFilters(
    hero,
    [venom, mana, life],
    [
      ['Rodzaj', 'Trucizny', [venom]],
      ['Nazwa', 'mikstura', [mana, life]],
      ['Maks. cena', '8', [venom, mana]],
      ['Min. moc', '20', [venom, life]],
    ],
  )
  await checkSorting(hero, {
    Nazwa: [venom, mana, life],
    Efekt: [life, mana, venom],
    Moc: [mana, venom, life],
    Ilość: [mana, venom, life],
    Cena: [mana, venom, life],
  })
  await checkSellerSorting(hero, [venom, mana, life])
})

test('elementy astralne: sortowanie i filtry', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  await offerAstral(game, seller, { kind: 'P', tier: 1, piece: 11 }, { amount: 1, price: 30 })
  await offerAstral(game, seller, { kind: 'M', tier: 6, piece: 0 }, { amount: 3, price: 10 })
  await offerAstral(game, seller, { kind: 'C', tier: 3, piece: 0 }, { amount: 2, price: 20 })
  await browseOffers(hero, '/targowisko/astralne', seller)
  const [portal, map, scale] = ['Gwiezdny portal', 'Plan śmiertelny', 'Łuska Skorpendry'] as const
  await names(hero, [scale, map, portal])
  await expect(offerRows(hero).nth(0)).toContainText('komponent')
  await expect(offerRows(hero).nth(2).getByRole('cell').nth(1)).toHaveText('12')
  await checkFilters(
    hero,
    [scale, map, portal],
    [
      ['Rodzaj', 'Mapy', [map]],
      ['Nazwa', 'M6', [map]],
      ['Nazwa', 'P0', []],
    ],
  )
  await checkSorting(hero, {
    Nazwa: [portal, scale, map],
    Ilość: [portal, scale, map],
    Cena: [map, scale, portal],
  })
  await hero.page.getByRole('button', { name: 'Fragment' }).click()
  await names(hero, [scale, map, portal])
  await checkSellerSorting(hero, [scale, map, portal])

  // Rodzaj zawęża listę nazw i zdejmuje wybraną wcześniej.
  const form = hero.section('Szukaj ofert')
  await form.getByLabel('Nazwa', { exact: true }).selectOption('P1')
  await form.getByLabel('Rodzaj', { exact: true }).selectOption('Mapy')
  await expect(form.getByLabel('Nazwa', { exact: true })).toHaveValue('Dowolna')
  await expect(form.getByLabel('Nazwa', { exact: true }).getByRole('option')).toHaveCount(8)
})

for (const market of MARKETS) {
  test(`${market.title}: strony ofert`, async ({ game }) => {
    const hero = await game.play({ gold: 100 })
    const seller = await game.createPlayer()
    for (let price = 1; price <= 31; price++) await market.offer(game, seller, { price })
    await browseOffers(hero, market.path, seller)
    await expect(hero.page.getByText('Znalezione oferty: 31')).toBeVisible()
    await expect(offerRows(hero)).toHaveCount(30)
    await columnOf(hero, 'Cena').getByRole('button').click()
    await expect(offerRows(hero).first().locator('td:nth-last-child(3)')).toHaveText('1')
    await hero.page.getByRole('button', { name: 'Strona 2' }).click()
    await expect(offerRows(hero)).toHaveCount(1)
    await expect(offerRows(hero).locator('td:nth-last-child(3)')).toHaveText('31')
    // Po zakupie ostatniej oferty strona 2 znika, więc lista wraca na pierwszą.
    await hero.page.getByRole('button', { name: 'Kup', exact: true }).click()
    await hero.act('Zapłać', 'Kupiłeś 1 sztukę')
    await expect(offerRows(hero)).toHaveCount(30)
    await expect(hero.page.getByRole('navigation', { name: 'Strony ofert' })).toHaveCount(0)
  })
}
