import { addAstral } from '@orodlin/server/core/inventory'
import { ASTRAL } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

const SWORD = { name: 'Miecz próbny', type: 'weapon', power: 12, durability: 40, maxDurability: 40 } as const

test('wpłata i wypłata złota', async ({ game }) => {
  const hero = await game.play({ gold: 5000, bank: 1000 })
  await hero.goto('/skarbiec')
  await hero.page.getByLabel('Ile złota zdeponować', { exact: true }).fill('3k')
  await hero.act('Zdeponuj', 'Zdeponowałeś 3 000 sztuk złota')
  await expect(hero.page.getByTestId('gold')).toHaveText('2 000')
  await expect(hero.page.getByTestId('bank')).toHaveText('4 000')

  await hero
    .section('Wypłata')
    .getByRole('button', { name: /wszystko/ })
    .click()
  await hero.act('Wycofaj', 'Wycofałeś 4 000 sztuk złota')
  expect(await hero.row()).toMatchObject({ gold: 6000, bank: 0 })

  await hero.page.getByLabel('Ile złota wycofać', { exact: true }).fill('1')
  await hero.act('Wycofaj', 'Nie masz')
})

test('szybki skarbiec w menu bocznym', async ({ game }) => {
  const hero = await game.play({ gold: 700, bank: 0 })
  await hero.goto('/miasto')
  const quick = hero.section('Szybki skarbiec').last()
  await hero.act('Wpłać', 'Zdeponowałeś 700', { within: quick })
  await quick.getByLabel('Kwota').fill('200')
  await hero.act('Wypłać', 'Wycofałeś 200', { within: quick })
  expect(await hero.row()).toMatchObject({ gold: 200, bank: 500 })
})

test('darowizna złota z dopiskiem trafia do dziennika odbiorcy', async ({ game }) => {
  const giver = await game.play({ bank: 900 })
  const friend = await game.play({ bank: 0 })
  await giver.goto('/skarbiec')
  const form = giver.section('Przekaż złoto')
  await form.getByLabel('Ilość', { exact: true }).fill('400')
  await form.getByLabel('Dopisek').fill('Za pomoc')
  await giver.pickPlayer('Odbiorca', friend, form)
  await giver.act('Przekaż', `Przekazałeś graczowi ${friend.name}: 400 sztuk złota`, { within: form })
  expect((await friend.row()).bank).toBe(400)
  expect((await giver.row()).bank).toBe(500)
  const { logEntries } = game.schema
  const [entry] = await game.db.select().from(logEntries).where(eq(logEntries.playerId, friend.id))
  expect(entry!.body).toContain('Za pomoc')

  await form.getByLabel('Ilość', { exact: true }).fill('1')
  await form.getByLabel('Odbiorca').fill(String(giver.id))
  await giver.act('Przekaż', 'Nie możesz dotować sam siebie!', { within: form })
})

test('darowizna surowców, przedmiotów i mikstur', async ({ game }) => {
  const giver = await game.play({ resources: { crystal: 30 } })
  const friend = await game.play()
  await giver.giveItem(SWORD, { amount: 3 })
  await giver.givePotion({ name: 'Mikstura lecznicza', type: 'healing', effect: 'leczy rany', power: 20 }, 5)
  await giver.goto('/skarbiec')

  const send = async (title: string, field: string, option: RegExp, amount: string, message: string) => {
    const form = giver.section(title)
    const select = form.getByLabel(field)
    const label = await select.locator('option').filter({ hasText: option }).innerText()
    await select.selectOption({ label })
    await form.getByLabel('Ilość', { exact: true }).fill(amount)
    await giver.pickPlayer('Odbiorca', friend, form)
    await giver.act('Przekaż', message, { within: form })
  }
  await send('Przekaż surowce', 'Surowiec', /kryszt/i, '10', '10 szt.')
  await send('Przekaż przedmioty', 'Przedmiot', /Miecz próbny/, '2', '2 szt. Miecz próbny')
  await send('Przekaż mikstury', 'Mikstura', /Mikstura lecznicza/, '4', '4 szt. Mikstura lecznicza')

  expect((await friend.resources()).crystal).toBe(10)
  expect((await giver.resources()).crystal).toBe(20)
  const { items, potions } = game.schema
  const [sword] = await game.db.select().from(items).where(eq(items.ownerId, friend.id))
  expect(sword).toMatchObject({ name: 'Miecz próbny', amount: 2 })
  const [potion] = await game.db.select().from(potions).where(eq(potions.ownerId, friend.id))
  expect(potion).toMatchObject({ amount: 4 })
})

test('rozbudowa zabezpieczeń skrytki', async ({ game }) => {
  const hero = await game.play({
    gold: 100_000,
    resources: { mithril: 1500, adamantium: 1000, crystal: 500 },
  })
  await hero.goto('/skarbiec')
  await hero.act('Zwiększ zabezpieczenia', 'do poziomu 1')
  expect((await hero.row()).gold).toBe(0)
  expect(await hero.resources()).toMatchObject({ mithril: 0, adamantium: 0, crystal: 0 })
  await hero.act('Zwiększ zabezpieczenia', 'Nie masz')
})

test('łączenie i przekazywanie elementów astralnych', async ({ game }) => {
  const hero = await game.play()
  const friend = await game.play()
  for (let piece = 0; piece < ASTRAL.M.pieces; piece++) {
    await addAstral(game.db, { ownerId: hero.id }, { kind: 'M', tier: 0, piece })
  }
  await addAstral(game.db, { ownerId: hero.id }, { kind: 'C', tier: 2, piece: 0 }, 5)
  await hero.goto('/skarbiec/astralny')
  await hero.act('Połącz', 'Skompletowałeś')
  const { astralPieces, astralPlans } = game.schema
  const plans = await game.db.select().from(astralPlans).where(eq(astralPlans.ownerId, hero.id))
  expect(plans).toMatchObject([{ kind: 'M', tier: 0, amount: 1 }])

  await expect(hero.page.getByRole('button', { name: 'Połącz' })).toBeHidden()
  const form = hero.section('Przekaż element')
  await form.getByLabel('Element').selectOption({ index: 1 })
  await form.getByLabel('Ilość', { exact: true }).fill('2')
  await hero.pickPlayer('Odbiorca', friend, form)
  await hero.act('Przekaż', 'Przekazałeś', { within: form })
  const received = await game.db
    .select()
    .from(astralPieces)
    .where(and(eq(astralPieces.ownerId, friend.id), eq(astralPieces.kind, 'C')))
  expect(received).toMatchObject([{ tier: 2, amount: 2 }])
})

test('lokaty w Krasnoludzkim Banku', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith', gold: 10_000 })
  await hero.goto('/krasnoludzki-bank')
  await hero.page.getByLabel('Złota w każdej', { exact: true }).fill('500')
  await hero.act('Załóż lokatę', 'Minimalna kwota')
  await hero.page.getByLabel('Złota w każdej', { exact: true }).fill('2000')
  await hero.page.getByLabel('Liczba lokat').fill('2')
  await hero.page.getByLabel('Czas trwania').selectOption({ label: 'tydzień (zysk 10%)' })
  await hero.act('Załóż lokatę', 'Utworzono lokaty: 2')
  const rows = hero.page.getByRole('table', { name: 'Lokaty' }).getByRole('row')
  await expect(rows).toHaveCount(3)
  await hero.act(rows.nth(1).getByRole('button', { name: 'Wycofaj' }), 'Wycofałeś 1 900', { confirm: true })
  await expect(rows).toHaveCount(2)
  expect((await hero.row()).gold).toBe(7900)
})

test('skarbiec działa tylko w mieście', async ({ game }) => {
  const hero = await game.play({ location: 'forest' })
  await hero.goto('/skarbiec')
  await expect(hero.page.getByRole('main').getByRole('alert')).toBeVisible()
})
