import { eq } from 'drizzle-orm'
import { coreRow, giveCore, lastLog } from '../support/cores.ts'
import { expect, test } from '../support/fixtures.ts'
import { goldOf, MARKETS, offerItem, offerRows, SWORD } from '../support/market.ts'

test('plac targowy prowadzi na każdy rynek', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/targowisko')
  // Opis placu w Meredith jest losowany spośród czterech.
  await expect(
    hero.page.getByText(/Czas się potargować|Tani mithril|Centrum handlowe świata|Mgła rozjarzyła/),
  ).toBeVisible()
  await hero.set({ location: 'ardulith' })
  await hero.page.reload()
  await expect(hero.page.getByText('Gdy tylko wszedłeś do groty')).toBeVisible()
  await hero.set({ location: 'town3' })
  await hero.page.reload()
  await expect(hero.page.getByText('Targowisko w Przystani nie było tak obszerne')).toBeVisible()
  for (const { title } of [...MARKETS, { title: 'Rynek Chowańców' }, { title: 'Moje oferty' }]) {
    await hero.page.getByRole('link', { name: title }).click()
    await expect(hero.page.getByRole('heading', { level: 1 })).toHaveText(title)
    await hero.page.goBack()
    await expect(hero.page.getByRole('heading', { level: 1 })).toHaveText('Targowisko')
  }
})

test('oferty wybranego gracza na wszystkich rynkach', async ({ game }) => {
  const hero = await game.play()
  const seller = await game.createPlayer()
  await hero.goto('/targowisko')
  await hero.page.getByRole('button', { name: 'Szukaj ofert' }).click()
  await expect(hero.page).toHaveURL(/\/targowisko$/)
  await hero.pickPlayer('Sprzedający', seller)
  await hero.page.getByRole('button', { name: 'Szukaj ofert' }).click()
  await expect(hero.page).toHaveURL(new RegExp(`/targowisko/gracz/${seller.id}$`))
  await expect(hero.page.getByText('Ten gracz niczego teraz nie sprzedaje.')).toBeVisible()

  for (const market of MARKETS) await market.offer(game, seller)
  await offerItem(game, seller, { ...SWORD, name: 'Sztylet' })
  await giveCore(game, seller, { status: 'market', price: 10 })
  await hero.page.reload()
  await expect(hero.page.getByRole('link', { name: seller.name })).toBeVisible()
  for (const { title, key } of [...MARKETS, { title: 'Rynek Chowańców', key: 'cores' }]) {
    const count = key === 'items' ? 2 : 1
    await expect(hero.page.getByRole('listitem').filter({ hasText: title })).toContainText(`Oferty: ${count}`)
    await hero.page.getByRole('link', { name: title }).click()
    await expect(hero.page.getByLabel('Sprzedający', { exact: true })).toHaveValue(String(seller.id))
    // Pierścienie leżą też wśród przedmiotów, dlatego tam wierszy jest o jeden więcej.
    await expect(offerRows(hero)).toHaveCount(key === 'items' ? 3 : 1)
    await expect(offerRows(hero).first()).toContainText(seller.name)
    await hero.page.goBack()
    await expect(hero.page.getByRole('heading', { level: 1 })).toHaveText('Oferty gracza')
  }
  await hero.page.getByRole('link', { name: 'Rynek ziół' }).click()
  await hero.page.getByRole('link', { name: 'inne oferty' }).click()
  await expect(hero.page.getByRole('heading', { level: 1 })).toHaveText('Oferty gracza')
  await hero.page.getByRole('link', { name: 'Wróć na targowisko' }).click()
  await expect(hero.page.getByRole('heading', { level: 1 })).toHaveText('Targowisko')

  await hero.goto('/targowisko/gracz/999999999')
  await expect(hero.page.getByRole('alert')).toContainText('Nie ma takiego gracza.')
})

for (const market of MARKETS) {
  test(`moje oferty: ${market.title}`, async ({ game }) => {
    const hero = await game.play()
    await market.give(game, hero, 5)
    await market.offer(game, hero, { amount: 2, price: 1500 })
    await hero.goto('/targowisko/moje-oferty')
    await expect(hero.page.getByRole('list', { name: 'Liczba ofert' })).toContainText(`${market.title}: 1`)
    const section = hero.section(market.title)
    const cells = section.getByRole('table').locator('tbody tr td')
    await expect(cells.nth(0)).toHaveText(market.option)
    await expect(cells.nth(1)).toHaveText('2')
    await expect(cells.nth(2)).toHaveText('1 500')

    await section.getByRole('button', { name: 'Dodaj', exact: true }).click()
    const amount = section.getByLabel('Ile dodać:')
    await section.getByRole('button', { name: 'Anuluj' }).click()
    await expect(amount).toHaveCount(0)
    await section.getByRole('button', { name: 'Dodaj', exact: true }).click()
    await amount.fill('6')
    await hero.act('Dołóż do oferty', 'Nie masz tyle sztuk.')
    await amount.fill('3')
    await hero.act('Dołóż do oferty', 'Dodałeś rzeczy do wybranej oferty.')
    expect(await market.offers(game, hero)).toEqual([[5, 1500]])
    expect(await market.owned(game, hero)).toBe(2)
    await expect(cells.nth(1)).toHaveText('5')

    await section.getByRole('button', { name: 'Zmień cenę' }).click()
    await expect(section.getByLabel('Nowa cena:')).toHaveValue('1500')
    await section.getByLabel('Nowa cena:').fill('2k')
    await hero.act('Zapisz cenę', 'Zmieniłeś cenę.')
    await expect(cells.nth(2)).toHaveText('2 000')

    await section.getByRole('button', { name: 'Wycofaj' }).click()
    await expect(hero.page.getByRole('dialog')).toContainText(`Czy chcesz wycofać ofertę: ${market.option}?`)
    await hero.act('Potwierdź', 'Wycofałeś swoją ofertę.')
    expect(await market.offers(game, hero)).toEqual([])
    expect(await market.owned(game, hero)).toBe(7)
    await expect(hero.page.getByText('Niczego teraz nie sprzedajesz.')).toBeVisible()
  })
}

test('moje oferty: brak towaru do dołożenia', async ({ game }) => {
  const hero = await game.play()
  for (const market of MARKETS) await market.offer(game, hero)
  const { playerResources } = game.schema
  await game.db.delete(playerResources).where(eq(playerResources.playerId, hero.id))
  await hero.goto('/targowisko/moje-oferty')
  for (const market of MARKETS) {
    const section = hero.section(market.title)
    await section.getByRole('button', { name: 'Dodaj', exact: true }).click()
    await hero.act('Dołóż do oferty', 'Nie masz tyle sztuk.', { within: section })
  }
})

test('moje oferty: chowańce', async ({ game }) => {
  const hero = await game.play()
  const wolf = await giveCore(game, hero, { name: 'Burek', status: 'market', price: 300 })
  await hero.goto('/targowisko/moje-oferty')
  const section = hero.section('Rynek Chowańców')
  await expect(section.getByRole('table')).toContainText('Burek (Wilk)')
  // Chowańce sprzedaje się pojedynczo, więc nie da się nic dołożyć.
  await expect(section.getByRole('button', { name: 'Dodaj', exact: true })).toHaveCount(0)
  await section.getByRole('button', { name: 'Zmień cenę' }).click()
  await section.getByLabel('Nowa cena: Burek (Wilk)').fill('450')
  await hero.act('Zapisz cenę', 'Zmieniłeś cenę.')
  expect(await coreRow(game, wolf.id)).toMatchObject({ status: 'market', price: 450 })
  await hero.act('Wycofaj', 'Wycofałeś ofertę sprzedaży chowańca.', { confirm: true, within: section })
  expect(await coreRow(game, wolf.id)).toMatchObject({ status: 'idle', price: null })
})

test('wycofanie wszystkich ofert z wszystkich rynków', async ({ game }) => {
  const hero = await game.play()
  const other = await game.createPlayer()
  const owned = new Map<string, number>()
  for (const market of MARKETS) {
    owned.set(market.key, await market.owned(game, hero))
    await market.offer(game, hero, { amount: 2, price: 5 })
    await market.offer(game, hero, { amount: 1, price: 6 })
    await market.offer(game, other)
  }
  const wolf = await giveCore(game, hero, { status: 'market', price: 300 })
  await hero.goto('/targowisko/moje-oferty')
  const everything = 'Wycofaj wszystkie oferty z wszystkich rynków'
  await hero.page.getByRole('button', { name: everything }).click()
  await expect(hero.page.getByRole('dialog')).toContainText('Na pewno chcesz wycofać wszystkie oferty?')
  await hero.act('Potwierdź', 'Wycofałeś wszystkie swoje oferty z wszystkich rynków.')
  for (const market of MARKETS) {
    expect(await market.offers(game, hero)).toEqual([])
    expect(await market.owned(game, hero)).toBe(owned.get(market.key)! + 3)
    expect(await market.offers(game, other)).toEqual([[1, 100]])
  }
  expect(await coreRow(game, wolf.id)).toMatchObject({ status: 'idle', price: null })
})

test('nie ma czego wycofywać, gdy oferty właśnie zniknęły', async ({ game }) => {
  const hero = await game.play({ gold: 1000 })
  const market = MARKETS.find(({ key }) => key === 'potions')!
  const buyer = await game.createPlayer()
  const offerId = await market.offer(game, hero)
  await hero.goto('/targowisko/moje-oferty')
  await expect(hero.section(market.title)).toBeVisible()
  await market.change(game, offerId, { ownerId: buyer.id })
  await hero.act('Wycofaj wszystkie oferty z wszystkich rynków', 'Nie masz na rynkach żadnych ofert.', {
    confirm: true,
  })
  expect(await goldOf(game, hero)).toMatchObject({ gold: 1000 })
  expect(await lastLog(game, buyer)).toBe('')
})
