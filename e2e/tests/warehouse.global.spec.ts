import { forceRolls, withRngScope } from '@orodlin/server/core/rng'
import { hooks } from '@orodlin/server/modules/warehouse/hooks'
import type { Resource } from '@orodlin/shared'
import { desc, eq } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'

const DAYS = 10
/** Zaczyna erę od nowa: ceny i zapasy z cennika, a potem `days - 1` dni bez żadnego handlu. */
async function openWarehouse(game: Game, days: number) {
  const { warehouseDays } = game.schema
  await game.db.delete(warehouseDays)
  await game.db.transaction((tx) => hooks.seed!(tx))
  const start = await game.db.select().from(warehouseDays)
  for (let day = 2; day <= days; day++) {
    await game.db.insert(warehouseDays).values(start.map((good) => ({ ...good, day })))
  }
}
const historyOf = (game: Game, resource: Resource) => {
  const { warehouseDays } = game.schema
  return game.db
    .select()
    .from(warehouseDays)
    .where(eq(warehouseDays.resource, resource))
    .orderBy(desc(warehouseDays.day))
}
/** Zamyka dzień handlu; `rolls` to rzuty karawany. */
const nextDay = (game: Game, ...rolls: number[]) => {
  forceRolls('test', rolls)
  return withRngScope('test', () => game.db.transaction((tx) => hooks.daily!(tx)))
}

test('przez pierwsze dni ery ceny stoją w miejscu, a zapas przechodzi na następny dzień', async ({
  game,
}) => {
  await openWarehouse(game, 1)
  const hero = await game.play({ gold: 1000 })
  await hero.goto('/krolewski-sklad/copper')
  await hero.section('Co chcesz kupić?').getByRole('textbox', { name: 'Ile kupić' }).fill('10')
  await hero.act('Kup', 'Kupiłeś 10 sztuk sztabek miedzi za 140 sztuk złota.')
  await game.reset('small')
  expect(await historyOf(game, 'copper')).toHaveLength(1)
  await game.reset('main')
  expect(await historyOf(game, 'copper')).toMatchObject([
    { day: 2, price: 7, stock: 9990, bought: 0 },
    { day: 1, price: 7, stock: 9990, bought: 10 },
  ])
  await hero.goto('/krolewski-sklad/copper')
  await expect(
    hero.section('Historia').getByRole('listitem', { name: /^-1: skup 0, sprzedaż 10$/ }),
  ).toBeVisible()
})

test('po dziesięciu dniach cena zależy od popytu i podaży', async ({ game }) => {
  const { warehouseDays } = game.schema
  await openWarehouse(game, DAYS)
  await game.setSetting('day', 6)
  await nextDay(game)
  // Leżący zapas tanieje do 10/11 ceny, a towar, którego brakuje, drożeje o 10%.
  const [adamantium] = await historyOf(game, 'adamantium')
  expect(adamantium).toMatchObject({ day: 11, price: 13.636, stock: 2000, sold: 0, bought: 0 })
  expect((await historyOf(game, 'steel'))[0]).toMatchObject({ price: 55, stock: 0 })
  // Pamiętane jest tylko dziesięć ostatnich dni.
  expect((await historyOf(game, 'steel')).map(({ day }) => day)).toEqual([11, 10, 9, 8, 7, 6, 5, 4, 3, 2])
  expect(await game.db.$count(warehouseDays)).toBe(26 * DAYS)
  expect(await game.getSetting('caravan')).toBe(false)
})

test('karawana wykupuje część zapasów co dziesiąty dzień', async ({ game }) => {
  const hero = await game.play()
  await openWarehouse(game, DAYS)
  // Reset zaczyna dzień 11, więc karawana mogła przyjechać dziesiątego. Rzut 9 to za mało.
  await game.setSetting('day', 11)
  await nextDay(game, 9)
  expect(await game.getSetting('caravan')).toBe(false)
  await hero.goto('/krolewski-sklad')
  await expect(hero.section('Minerały')).toBeVisible()
  await expect(hero.page.getByText('odwiedziła magazyn karawana')).toHaveCount(0)

  await openWarehouse(game, DAYS)
  await nextDay(game, 10, 25, ...Array<number>(25).fill(100))
  expect(await game.getSetting('caravan')).toBe(true)
  const [today, yesterday] = await historyOf(game, 'copper_ore')
  expect(yesterday).toMatchObject({ bought: 12_500, stock: 37_500 })
  // 0,14 × 2 × 2 za wczorajsze zakupy i 0,86 × 2 / 1,1 za dni bez handlu.
  expect(today).toMatchObject({ stock: 37_500, price: 2.124 })
  expect((await historyOf(game, 'coal'))[0]).toMatchObject({ stock: 0 })
  await hero.goto('/krolewski-sklad')
  await expect(hero.page.getByText('Dzisiaj odwiedziła magazyn karawana z dalekich krain')).toBeVisible()

  await game.setSetting('day', 12)
  await nextDay(game)
  expect(await game.getSetting('caravan')).toBe(false)
  await openWarehouse(game, 1)
})
