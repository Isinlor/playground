import { forceRolls, withRngScope } from '@orodlin/server/core/rng'
import { hooks } from '@orodlin/server/modules/gathering/hooks'
import {
  flood,
  harvestDay,
  playersWithDeposits,
  playersWithFields,
  richVein,
  shaftCollapse,
} from '@orodlin/server/modules/gathering/service'
import { desc, eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

type Tx = Parameters<typeof flood>[0]
const inTx = <T>(game: Game, run: (tx: Tx) => Promise<T>) => game.db.transaction(run)
/** Wykonuje kod serwera poza akcją gracza, ale z ustalonymi rzutami kością. */
const rolled = <T>(game: Game, rolls: number[], run: (tx: Tx) => Promise<T>) => {
  forceRolls('test', rolls)
  return withRngScope('test', () => inTx(game, run))
}
const plant = async (game: Game, hero: Session, fields: { age: number; amount?: number }[]) => {
  await game.db.insert(game.schema.farms).values({ playerId: hero.id, town: 'altara', lands: 100 })
  await game.db.insert(game.schema.farmFields).values(
    fields.map((field) => ({
      playerId: hero.id,
      town: 'altara' as const,
      herb: 'illani' as const,
      amount: 20,
      ...field,
    })),
  )
}
const fieldsOf = (game: Game, hero: Session) => {
  const { farmFields } = game.schema
  return game.db.select().from(farmFields).where(eq(farmFields.playerId, hero.id)).orderBy(farmFields.id)
}
const depositsOf = async (game: Game, hero: Session) => {
  const { mineDeposits } = game.schema
  const rows = await game.db.select().from(mineDeposits).where(eq(mineDeposits.playerId, hero.id))
  return Object.fromEntries(rows.map((row) => [row.deposit, row.amount]))
}
const lastLog = async (game: Game, hero: Session) => {
  const { logEntries } = game.schema
  const [entry] = await game.db
    .select()
    .from(logEntries)
    .where(eq(logEntries.playerId, hero.id))
    .orderBy(desc(logEntries.id))
    .limit(1)
  return entry
}

test('zioła rosną co reset, a przejrzałe więdną', async ({ game }) => {
  const hero = await game.play()
  await plant(game, hero, [{ age: 0 }, { age: 25 }, { age: 26 }])
  await game.reset('small')
  expect((await fieldsOf(game, hero)).map((field) => field.age)).toEqual([1, 26])
  await hero.goto('/farma')
  await expect(hero.section('Zbieranie ziół').getByRole('row', { name: /^Illani 20 26/ })).toBeVisible()
})

test('geolog przysyła raporty po głównych resetach', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith' })
  const { mineSearches } = game.schema
  await game.db
    .insert(mineSearches)
    .values({ playerId: hero.id, deposit: 'tin', interval: 2, daysLeft: 2, reportsLeft: 2 })
  await game.reset('small')
  await game.reset('main')
  expect(await depositsOf(game, hero)).toEqual({})
  await game.reset('main')
  const first = (await depositsOf(game, hero)).tin!
  // (k10 × 2000 + umiejętność / 2) / 2, w górę.
  expect(first).toBeGreaterThanOrEqual(1001)
  expect(first).toBeLessThanOrEqual(10_001)
  await hero.goto('/kopalnia')
  await expect(hero.section('Poszukiwanie złóż')).toContainText('1 raport. Najbliższy za 2 dni')
  expect((await lastLog(game, hero))?.body).toContain('jeszcze przez [b]2[/b] dni')
  await game.reset('main')
  await game.reset('main')
  expect((await depositsOf(game, hero)).tin).toBeGreaterThan(first)
  expect((await lastLog(game, hero))?.body).toContain('jest to ostatni raport')
  await hero.goto('/kopalnia')
  await expect(hero.page.getByRole('button', { name: 'Zapłać' })).toBeVisible()
  expect(await game.db.select().from(mineSearches).where(eq(mineSearches.playerId, hero.id))).toEqual([])
})

test('pożar zamyka las, a pogorzelisko i wiatrołomy zmieniają urobek', async ({ game }) => {
  const { worldEvents, lumberLicences } = game.schema
  const hero = await game.play({ location: 'forest' })
  await game.db.insert(lumberLicences).values({ playerId: hero.id, level: 1 })
  const energy = hero.page.getByRole('textbox', { name: 'Ile energii' })
  const chop = async (message: string) => {
    await energy.fill('1')
    await hero.roll(5, 0, 15)
    await hero.act('Rąb drewno', message)
    await hero.roll()
  }
  await hero.goto('/wyrab')
  // ceil(15 / 0,75 × 1,0005 - 0,75) = 20 kłód.
  await chop('20 sztuk drewna sosnowego')
  // Pożar ma wybuchnąć, gdy strona jest już wczytana, bo potem formularz znika.
  await hero.goto('/wyrab')
  await expect(energy).toBeVisible()
  await game.db
    .insert(worldEvents)
    .values({ name: 'fire_in_forest', good: false, mainResets: 1, afterResets: 1 })
  await chop('Las płonie. Nie możesz teraz rąbać drzew.')
  await hero.goto('/wyrab')
  await expect(hero.page.getByText('Las płonie.')).toBeVisible()
  await game.db.update(worldEvents).set({ mainResets: 0 })
  await hero.goto('/wyrab')
  await chop('16 sztuk drewna sosnowego')
  await game.db.delete(worldEvents)
  await game.db
    .insert(worldEvents)
    .values({ name: 'trees_on_ground', good: true, mainResets: 0, afterResets: 5 })
  await chop('30 sztuk drewna sosnowego')
  await game.db.delete(worldEvents)
})

test('zawał zamyka szyb, a bogata żyła zwiększa wydobycie rud', async ({ game }) => {
  const { worldEvents, mineDeposits } = game.schema
  const hero = await game.play({ location: 'ardulith' })
  await game.db.insert(mineDeposits).values([
    { playerId: hero.id, deposit: 'copper', amount: 500 },
    { playerId: hero.id, deposit: 'zinc', amount: 500 },
    { playerId: hero.id, deposit: 'coal', amount: 500 },
  ])
  const digging = hero.section('Wydobywanie złóż')
  const dig = async (kind: string, message: string) => {
    await digging.getByLabel('Kopalnia').selectOption(kind)
    await digging.getByRole('textbox', { name: 'Ile energii' }).fill('1')
    await hero.roll(20)
    await hero.act('Wydobywaj', message)
    await hero.roll()
  }
  await hero.goto('/kopalnia')
  await expect(digging).toBeVisible()
  await game.db.insert(worldEvents).values([
    { name: 'cave_in', good: false, mainResets: 1, afterResets: 1, detail: 'copper' },
    { name: 'rich_mine', good: true, mainResets: 0, afterResets: 1, detail: 'zinc' },
  ])
  await dig('copper', 'natrafiasz na blokadę ze skał - przejście jest zablokowane')
  const mines = hero.section('Złoża')
  await expect(mines.getByRole('row', { name: /miedzi/ })).toContainText('kopalnia zablokowana')
  await expect(mines.getByRole('row', { name: /cynku/ })).toContainText('zwiększone wydobycie')
  await expect(digging.getByRole('option', { name: 'Kopalnia miedzi' })).toHaveCount(0)
  // ceil(20 / 2 × 1,0005 - 2) = 9 sztuk, z bogatej żyły o połowę więcej.
  await dig('zinc', 'Zdobyłeś w zamian 13 sztuk rudy cynku')
  await game.db.update(worldEvents).set({ mainResets: 0 })
  await game.db.update(worldEvents).set({ detail: 'coal' }).where(eq(worldEvents.name, 'rich_mine'))
  await hero.goto('/kopalnia')
  // Zawalony szyb jest zamknięty, dopóki trwa zdarzenie, a bogata żyła węgla nic nie daje.
  await expect(mines.getByRole('row', { name: /miedzi/ })).toContainText('zmniejszone wydobycie')
  await expect(digging.getByRole('option', { name: 'Kopalnia miedzi' })).toHaveCount(0)
  await expect(mines.getByRole('row', { name: /węgla/ })).toContainText('zwiększone wydobycie')
  await dig('coal', 'Zdobyłeś w zamian 20 sztuk brył węgla')
  expect(await depositsOf(game, hero)).toEqual({ copper: 500, zinc: 491, coal: 480 })
  await game.db.delete(worldEvents)
})

test('losowe zdarzenia na farmie: urodzaj i powódź', async ({ game }) => {
  const hero = await game.play()
  const idle = await game.play()
  await plant(game, hero, [{ age: 5 }, { age: 6, amount: 3 }])
  // Każde pole to osobny los.
  expect((await inTx(game, playersWithFields)).filter((id) => id === hero.id)).toHaveLength(2)
  expect(await inTx(game, playersWithFields)).not.toContain(idle.id)
  expect(await inTx(game, (tx) => harvestDay(tx, idle.id))).toBe(false)
  expect(await inTx(game, (tx) => flood(tx, idle.id))).toBe(false)

  expect(await rolled(game, [7], (tx) => harvestDay(tx, hero.id))).toBe(true)
  expect((await fieldsOf(game, hero)).map((field) => field.richFields)).toEqual([7, 0])
  expect((await lastLog(game, hero))?.body).toContain('niezwykle rozrośnięte rośliny')
  expect(await rolled(game, [4], (tx) => flood(tx, hero.id))).toBe(true)
  expect((await fieldsOf(game, hero)).map((field) => field.amount)).toEqual([16, 3])
  expect((await lastLog(game, hero))?.body).toContain(
    'straciłeś 4 ziem uprawnych na swojej plantacji illani.',
  )
  await game.db.delete(game.schema.farmFields).where(eq(game.schema.farmFields.amount, 16))
  await rolled(game, [3], (tx) => flood(tx, hero.id))
  expect(await fieldsOf(game, hero)).toEqual([])
  expect((await lastLog(game, hero))?.body).toContain('jedna z plantacji została całkowicie zniszczona.')
})

test('losowe zdarzenia w kopalni: bogata żyła i zawał szybu', async ({ game }) => {
  const hero = await game.play()
  await game.db.insert(game.schema.mineDeposits).values({ playerId: hero.id, deposit: 'zinc', amount: 200 })
  expect(await inTx(game, playersWithDeposits)).toContain(hero.id)
  // Drugi rodzaj złoża to cynk; pozostałych gracz nie ma, więc dostaje tylko wiadomość.
  await rolled(game, [0, 10], (tx) => richVein(tx, hero.id))
  expect(await depositsOf(game, hero)).toEqual({ zinc: 200 })
  expect((await lastLog(game, hero))?.body).toContain('na bogatą żyłę miedzi')
  await rolled(game, [1, 10], (tx) => richVein(tx, hero.id))
  expect(await depositsOf(game, hero)).toEqual({ zinc: 220 })
  expect((await lastLog(game, hero))?.body).toBe(
    'Natrafiłeś w kopalni na bogatą żyłę cynku. Złoża owego surowca zwiększyły się o 10%.',
  )
  await rolled(game, [1, 25], (tx) => shaftCollapse(tx, hero.id))
  expect(await depositsOf(game, hero)).toEqual({ zinc: 165 })
  expect((await lastLog(game, hero))?.body).toContain('Straciłeś 25% zasobów cynku.')
})

test('restart postaci zabiera farmy i kopalnie', async ({ game }) => {
  const hero = await game.play()
  await plant(game, hero, [{ age: 5 }])
  const { mineDeposits, mineSearches, farms } = game.schema
  await game.db.insert(mineDeposits).values({ playerId: hero.id, deposit: 'zinc', amount: 200 })
  await game.db
    .insert(mineSearches)
    .values({ playerId: hero.id, deposit: 'tin', interval: 2, daysLeft: 2, reportsLeft: 2 })
  await inTx(game, (tx) => hooks.resetPlayer!(tx, hero.id, false))
  for (const table of [farms, mineDeposits, mineSearches]) {
    expect(await game.db.select().from(table).where(eq(table.playerId, hero.id))).toEqual([])
  }
  expect(await fieldsOf(game, hero)).toEqual([])
})
