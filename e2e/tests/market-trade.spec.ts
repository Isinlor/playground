import { eq } from 'drizzle-orm'
import { lastLog } from '../support/cores.ts'
import { expect, test } from '../support/fixtures.ts'
import { browseOffers, goldOf, MARKETS, offerRows, QUIVER, SWORD } from '../support/market.ts'

for (const market of MARKETS) {
  test.describe(market.title, () => {
    test('wystawienie, zmiana ceny i wycofanie', async ({ game }) => {
      const hero = await game.play({ location: 'ardulith' })
      await market.give(game, hero, 10)
      await browseOffers(hero, market.path, hero)
      await expect(hero.page.getByRole('heading', { level: 1 })).toHaveText(market.title)
      await expect(hero.page.getByText('Nie ma takich ofert.')).toBeVisible()

      const form = hero.section('Twoje oferty')
      const goods = form.getByLabel('Towar')
      const option = `${market.option}, sztuk: 10`
      await goods.selectOption(option)
      await hero.act('Dodaj ofertę', 'Podaj liczbę')
      await form.getByLabel('Cena za sztukę').fill('50')
      await form.getByLabel('Ilość', { exact: true }).fill('11')
      await hero.act('Dodaj ofertę', 'Nie masz tyle sztuk.')
      await form.getByLabel('Ilość', { exact: true }).fill('4')
      await hero.act('Dodaj ofertę', 'Dodałeś swoją ofertę.')
      expect(await market.offers(game, hero)).toEqual([[4, 50]])
      expect(await market.owned(game, hero)).toBe(6)
      await expect(offerRows(hero)).toHaveCount(1)
      await expect(offerRows(hero)).toContainText(market.goods)
      await expect(offerRows(hero)).toContainText('Twoja oferta')

      // Ten sam towar w tej samej cenie dołącza do oferty, a w innej tworzy nową.
      for (const price of ['50', '70']) {
        await goods.selectOption(`${market.option}, sztuk: ${price === '50' ? 6 : 3}`)
        await form.getByLabel('Ilość', { exact: true }).fill('3')
        await form.getByLabel('Cena za sztukę').fill(price)
        await hero.act('Dodaj ofertę', 'Dodałeś swoją ofertę.')
      }
      expect(await market.offers(game, hero)).toEqual([
        [7, 50],
        [3, 70],
      ])
      await expect(goods.getByRole('option', { name: market.option })).toHaveCount(0)

      const cheap = offerRows(hero).filter({ hasText: '50' })
      await cheap.getByRole('button', { name: 'Zmień cenę' }).click()
      const price = hero.page.getByLabel('Nowa cena:')
      await hero.page.getByRole('button', { name: 'Anuluj' }).click()
      await expect(price).toHaveCount(0)
      await cheap.getByRole('button', { name: 'Zmień cenę' }).click()
      await hero.act('Zapisz cenę', 'oferta już tyle kosztuje')
      await price.fill('60')
      await hero.act('Zapisz cenę', 'Zmieniłeś cenę.')
      expect(await market.offers(game, hero)).toEqual([
        [7, 60],
        [3, 70],
      ])
      await offerRows(hero).filter({ hasText: '60' }).getByRole('button', { name: 'Zmień cenę' }).click()
      await price.fill('70')
      await hero.act('Zapisz cenę', 'Zmieniłeś cenę.')
      expect(await market.offers(game, hero)).toEqual([[10, 70]])
      await expect(offerRows(hero)).toHaveCount(1)

      await hero.act('Wycofaj', 'Wycofałeś swoją ofertę.')
      expect(await market.offers(game, hero)).toEqual([])
      expect(await market.owned(game, hero)).toBe(10)
    })

    test('wycofanie wszystkich ofert', async ({ game }) => {
      const hero = await game.play({ gender: 'female' })
      await market.offer(game, hero, { amount: 2, price: 10 })
      await market.offer(game, hero, { amount: 3, price: 20 })
      await hero.goto(market.path)
      const all = 'Wycofaj wszystkie swoje oferty'
      await hero.act(all, 'Wycofałaś wszystkie swoje oferty.', { confirm: true })
      expect(await market.offers(game, hero)).toEqual([])
      expect(await market.owned(game, hero)).toBe(5)
      await hero.act(all, 'Nie masz na tym rynku żadnych ofert.', { confirm: true })
    })

    test('zakup części, a potem reszty oferty', async ({ game }) => {
      const seller = await game.createPlayer({ bank: 0 })
      const hero = await game.play({ gold: 500, gender: 'female' })
      const offerId = await market.offer(game, seller, { amount: 5, price: 100 })
      await browseOffers(hero, market.path, seller)
      await hero.page.getByRole('button', { name: 'Kup', exact: true }).click()
      const amount = hero.page.getByLabel(/^Ile kupić/).and(hero.page.getByRole('textbox'))
      const gold = hero.page.getByLabel('Albo za ile złota')
      await expect(gold).toHaveValue('100')
      await gold.fill('250')
      await expect(amount).toHaveValue('2')
      await expect(hero.page.getByText('Do zapłaty: 200 sztuk złota')).toBeVisible()
      await gold.fill('')
      await hero.page.getByRole('button', { name: 'Anuluj' }).click()
      await hero.page.getByRole('button', { name: 'Kup', exact: true }).click()
      await amount.fill('')
      await expect(gold).toHaveValue('')
      await amount.fill('3')
      await expect(gold).toHaveValue('300')

      // Podwyżka w ostatniej chwili nie obciąży kupującego, dopóki jej nie zobaczy.
      await market.change(game, offerId, { price: 120 })
      await hero.act('Zapłać', 'Sprzedający właśnie zmienił cenę.')
      await expect(gold).toHaveValue('360')
      await amount.fill('6')
      await hero.act('Zapłać', 'Nie ma tyle sztuk w ofercie.')
      await amount.fill('3')
      await hero.act(
        'Zapłać',
        new RegExp(`Kupiłaś 3 sztuki: ${market.goods}.* i zapłaciłaś za to 360 sztuk złota`),
      )
      expect(await market.owned(game, hero)).toBe(3)
      expect(await market.offers(game, seller)).toEqual([[2, 120]])
      expect(await goldOf(game, hero)).toMatchObject({ gold: 140 })
      expect(await goldOf(game, seller)).toMatchObject({ bank: 360 })
      expect(await lastLog(game, seller)).toMatch(
        /zaakceptowała Twoją ofertę za 3 sztuki: \[b\].*\[\/b\]\. Dostałeś 360 sztuk złota do banku\./,
      )

      await hero.page.getByRole('button', { name: 'Kup', exact: true }).click()
      await hero.page
        .getByRole('button', { name: /wszystko/ })
        .first()
        .click()
      await hero.act('Zapłać', 'Nie stać Cię na to.')
      await hero.set({ gold: 240 })
      await hero.act('Zapłać', 'Kupiłaś 2 sztuki')
      expect(await market.owned(game, hero)).toBe(5)
      expect(await market.offers(game, seller)).toEqual([])
      await expect(hero.page.getByText('Nie ma takich ofert.')).toBeVisible()
      await expect(amount).toHaveCount(0)
    })

    test('oferta zniknęła albo zmieniła właściciela', async ({ game }) => {
      const seller = await game.createPlayer()
      const hero = await game.play({ gold: 1000 })
      const offerId = await market.offer(game, seller)
      await browseOffers(hero, market.path, seller)
      await hero.page.getByRole('button', { name: 'Kup', exact: true }).click()
      await market.change(game, offerId, { ownerId: hero.id })
      await hero.act('Zapłać', 'Nie możesz kupić swoich przedmiotów!')

      await browseOffers(hero, market.path, hero)
      await expect(offerRows(hero)).toHaveCount(1)
      await market.change(game, offerId, { ownerId: seller.id })
      await hero.act('Wycofaj', 'Nie ma takiej oferty.')
      expect(await market.offers(game, seller)).toEqual([[1, 100]])

      await browseOffers(hero, market.path, seller)
      await hero.page.getByRole('button', { name: 'Kup', exact: true }).click()
      const { players } = game.schema
      await game.db.delete(players).where(eq(players.id, seller.id))
      await hero.act('Zapłać', 'Nie ma takiej oferty.')
      expect(await goldOf(game, hero)).toMatchObject({ gold: 1000 })
    })
  })
}

test('przedmioty: tylko sprzęt z plecaka i pełne kołczany', async ({ game }) => {
  const hero = await game.play()
  const sword = await hero.giveItem(SWORD)
  await hero.giveItem(QUIVER, { amount: 2 })
  await hero.giveItem({ ...QUIVER, durability: 20 })
  await hero.giveItem({ ...SWORD, name: 'Noszony miecz' }, { place: 'equipped' })
  await browseOffers(hero, '/targowisko/przedmioty', hero)
  const form = hero.section('Twoje oferty')
  await expect(form.getByLabel('Towar').getByRole('option')).toHaveText([
    'Wybierz…',
    /^Miecz .*sztuk: 1$/,
    /^Strzały .*sztuk: 2$/,
  ])
  const { items } = game.schema
  const offer = async (goods: RegExp, message: string) => {
    const label = await form.getByLabel('Towar').getByRole('option', { name: goods }).textContent()
    await form.getByLabel('Towar').selectOption(label!.trim())
    await form.getByLabel('Cena za sztukę').fill('5')
    await hero.act('Dodaj ofertę', message)
  }
  await form.getByLabel('Towar').selectOption({ index: 1 })
  await form.getByLabel('Cena za sztukę').fill('5')
  await game.db.update(items).set({ place: 'house' }).where(eq(items.id, sword.id))
  await hero.act('Dodaj ofertę', 'Sprzedawać można jedynie sprzęt z plecaka!')
  await game.db.delete(items).where(eq(items.id, sword.id))
  await hero.page.reload()

  await form.getByLabel('Ilość', { exact: true }).fill('2')
  await offer(/^Strzały/, 'Dodałeś swoją ofertę.')
  await expect(offerRows(hero)).toContainText('35 szt.')
  const arrows = () =>
    game.db
      .select()
      .from(items)
      .where(eq(items.type, 'arrows'))
      .then((rows) =>
        rows
          .filter((row) => row.ownerId === hero.id)
          .map(({ place, amount, durability }) => [place, amount, durability]),
      )
  expect(await arrows()).toEqual(
    expect.arrayContaining([
      ['market', 2, 35],
      ['backpack', 1, 20],
    ]),
  )
  // Wycofane strzały wracają do napoczętego kołczana.
  await hero.act('Wycofaj', 'Wycofałeś swoją ofertę.')
  expect(await arrows()).toEqual(
    expect.arrayContaining([
      ['backpack', 2, 35],
      ['backpack', 1, 20],
    ]),
  )
  await form.getByLabel('Towar').selectOption({ index: 1 })
  await form.getByLabel('Cena za sztukę').fill('5')
  await game.db.update(items).set({ durability: 34 }).where(eq(items.ownerId, hero.id))
  await hero.act('Dodaj ofertę', 'Strzały sprzedaje się tylko pełnymi kołczanami')
})

test('targowisko działa tylko w mieście', async ({ game }) => {
  const hero = await game.play({ location: 'forest' })
  await hero.goto('/targowisko/mineraly')
  await expect(hero.page.getByRole('alert')).toContainText('Nie znajdujesz się w mieście.')
})
