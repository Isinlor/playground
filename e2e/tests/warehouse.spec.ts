import type { Resource } from '@orodlin/shared'
import { desc, eq } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'

/** Magazyn jest wspólny, więc każdy test handluje innym towarem. */
async function stock(game: Game, resource: Resource, today: { price: number; stock: number }) {
  const { warehouseDays } = game.schema
  // W jednej transakcji, bo inne testy oglądają w tym czasie cały cennik.
  await game.db.transaction(async (tx) => {
    await tx.delete(warehouseDays).where(eq(warehouseDays.resource, resource))
    await tx.insert(warehouseDays).values({ day: 1, resource, ...today })
  })
}
const goodOf = async (game: Game, resource: Resource) => {
  const { warehouseDays } = game.schema
  const [row] = await game.db
    .select()
    .from(warehouseDays)
    .where(eq(warehouseDays.resource, resource))
    .orderBy(desc(warehouseDays.day))
  return row!
}

test('cennik magazynu w obu miastach', async ({ game }) => {
  const hero = await game.play({ resources: { hazel: 1234 } })
  await stock(game, 'hazel', { price: 12.4, stock: 45_678 })
  await hero.goto('/krolewski-sklad')
  await expect(hero.page.getByText('To jakiś krasnolud kłóci się z magazynierem')).toBeVisible()
  const minerals = hero.section('Minerały')
  await expect(minerals.getByRole('row')).toHaveCount(19)
  await expect(hero.section('Zioła').getByRole('row')).toHaveCount(9)
  // Skup po 12, sprzedaż po 25 sztuk złota.
  await expect(minerals.getByRole('row', { name: /Drewno z leszczyny/ })).toContainText('1225')
  await expect(minerals.getByRole('row', { name: /Drewno z leszczyny/ })).toContainText('45 6781 234')
  await hero.set({ location: 'ardulith' })
  await hero.goto('/krolewski-sklad')
  await expect(hero.page.getByText('Schodzisz krętymi schodami w dół.')).toBeVisible()
  await hero.page.getByRole('link', { name: 'Handel i historia: Drewno z leszczyny' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Drewno z leszczyny' })).toBeVisible()
  await hero.page.getByRole('main').getByRole('link', { name: 'Encyklopedia surowców' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Encyklopedia surowców' })).toBeVisible()
  await hero.set({ location: 'town3' })
  await hero.goto('/krolewski-sklad')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

test('sprzedaż surowca magazynowi', async ({ game }) => {
  const hero = await game.play({ resources: { yew: 100 } })
  await stock(game, 'yew', { price: 20.4, stock: 10 })
  await hero.goto('/krolewski-sklad/yew')
  const offer = hero.section('Co możesz nam zaoferować?')
  await expect(offer).toContainText('Masz przy sobie 100 sztuk drewna cisowego. Cena skupu za sztukę: 20.')
  await hero.act('Sprzedaj', 'Podaj liczbę')
  await offer.getByRole('textbox', { name: 'Ile sprzedać' }).fill('30')
  await hero.act('Sprzedaj', 'Sprzedałeś 30 sztuk drewna cisowego za 600 sztuk złota.')
  expect((await hero.row()).gold).toBe(600)
  expect((await hero.resources()).yew).toBe(70)
  // Pierwszego dnia ery pierwsza dostawa zastępuje zapas początkowy.
  expect(await goodOf(game, 'yew')).toMatchObject({ sold: 30, bought: 0, stock: 30 })

  // Za duża liczba oznacza wszystko, co gracz ma.
  await offer.getByRole('textbox', { name: 'Ile sprzedać' }).fill('1000')
  await hero.act('Sprzedaj', 'Sprzedałeś 70 sztuk drewna cisowego za 1 400 sztuk złota.')
  expect((await hero.resources()).yew).toBe(0)
  await expect(offer).toContainText('Masz przy sobie 0 sztuk')
  await offer.getByRole('textbox', { name: 'Ile sprzedać' }).fill('1')
  await hero.act('Sprzedaj', 'Nie masz ani jednej sztuki drewna cisowego!')
  expect(await goodOf(game, 'yew')).toMatchObject({ sold: 100, stock: 100 })
})

test('kupno surowca z magazynu', async ({ game }) => {
  const hero = await game.play({ gold: 1000 })
  await stock(game, 'meteor', { price: 50, stock: 7 })
  await hero.goto('/krolewski-sklad/meteor')
  const order = hero.section('Co chcesz kupić?')
  const amount = order.getByRole('textbox', { name: 'Ile kupić' })
  await expect(order).toContainText(
    'W magazynie znajduje się 7 sztuk kawałków meteorytu. Cena za sztukę: 100.',
  )
  await amount.fill('1')
  await hero.act('Kup', 'Kupiłeś 1 sztukę kawałków meteorytu za 100 sztuk złota.')
  await expect(amount).toHaveValue('')
  await amount.fill('50')
  await hero.act('Kup', 'Kupiłeś 6 sztuk kawałków meteorytu za 600 sztuk złota.')
  expect((await hero.row()).gold).toBe(300)
  expect((await hero.resources()).meteor).toBe(7)
  expect(await goodOf(game, 'meteor')).toMatchObject({ sold: 0, bought: 7, stock: 0 })
  await expect(amount).toHaveValue('')
  await amount.fill('1')
  await hero.act('Kup', 'W magazynie nie ma ani jednej sztuki kawałków meteorytu!')
})

test('kupno ogranicza zawartość sakiewki', async ({ game }) => {
  const hero = await game.play({ gold: 90 })
  await stock(game, 'steel', { price: 20, stock: 100 })
  await hero.goto('/krolewski-sklad/steel')
  const order = hero.section('Co chcesz kupić?')
  await order.getByRole('textbox', { name: 'Ile kupić' }).fill('10')
  await hero.act('Kup', 'Kupiłeś 2 sztuki sztabek stali za 80 sztuk złota.')
  expect((await hero.row()).gold).toBe(10)
  await order.getByRole('textbox', { name: 'Ile kupić' }).fill('10')
  await hero.act('Kup', 'Nie masz tylu sztuk złota przy sobie!')
  expect(await goodOf(game, 'steel')).toMatchObject({ bought: 2, stock: 98 })
})

test('historia towaru: brak handlu, wykres i tabela', async ({ game }) => {
  const hero = await game.play()
  await stock(game, 'elm', { price: 40, stock: 5 })
  await hero.goto('/krolewski-sklad/elm')
  const history = hero.section('Historia')
  await expect(history).toContainText('Brak danych! Wróć za parę dni.')
  await expect(history.getByRole('row')).toHaveCount(2)
  await game.db.insert(game.schema.warehouseDays).values([
    { day: 2, resource: 'elm', price: 41.234, sold: 1500, bought: 400, stock: 1105 },
    { day: 3, resource: 'elm', price: 39, sold: 0, bought: 1000, stock: 105 },
  ])
  await hero.goto('/krolewski-sklad/elm')
  const days = history.getByRole('figure').getByRole('listitem')
  await expect(days.filter({ hasText: '-2' })).toHaveAccessibleName('-2: skup 0, sprzedaż 0')
  await expect(days.filter({ hasText: '-1' })).toHaveAccessibleName('-1: skup 1 500, sprzedaż 400')
  const today = days.filter({ hasText: 'Dziś' })
  await expect(today).toHaveAccessibleName('Dziś: skup 0, sprzedaż 1 000')
  await today.hover()
  await expect(today.getByText('1 000')).toBeVisible()
  await expect(history.getByRole('row').nth(2)).toHaveText(/-1\s*1 500\s*400\s*1 105\s*41,234/)
  await expect(history.getByRole('row').nth(3)).toHaveText(/Dziś\s*0\s*1 000\s*105\s*39/)
})

test('magazyn nie zna innych towarów', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/krolewski-sklad/kapusta')
  await expect(hero.page.getByRole('alert')).toContainText('Magazyn nie handluje tym towarem.')
})
