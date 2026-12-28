import { resetCharacter } from '@orodlin/server/modules/account/service'
import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('reset uzupełnia aptekę i sklep jubilera', async ({ game }) => {
  const { potionCatalog, ringStock } = game.schema
  const ring = 'pierścień nowicjusza siły'
  await game.db.update(ringStock).set({ amount: 26 }).where(eq(ringStock.name, ring))
  await game.db
    .update(ringStock)
    .set({ amount: 0 })
    .where(eq(ringStock.name, 'pierścień nowicjusza szybkości'))
  const before = await game.db.select().from(potionCatalog).orderBy(potionCatalog.id)
  await game.reset('small')
  const after = await game.db.select().from(potionCatalog).orderBy(potionCatalog.id)
  const delivered = after
    .map((potion, i) => ({ sold: potion.sold, by: potion.stock - before[i]!.stock }))
    .filter((delivery) => delivery.sold)
  expect(delivered).toHaveLength(6)
  expect(new Set(delivered.map((delivery) => delivery.by)).size).toBe(1)
  expect(delivered[0]!.by).toBeGreaterThanOrEqual(1)
  expect(delivered[0]!.by).toBeLessThanOrEqual(50)
  const unsold = after.findIndex((potion) => !potion.sold)
  expect(after[unsold]!.stock).toBe(before[unsold]!.stock)

  const hero = await game.play()
  await hero.goto('/sklep-jubilera')
  const stock = await game.db.select().from(ringStock)
  const amount = (name: string) => stock.find((entry) => entry.name === name)!.amount
  expect(amount(ring)).toBeGreaterThanOrEqual(27)
  expect(amount(ring)).toBeLessThanOrEqual(28)
  expect(amount('pierścień nowicjusza szybkości')).toBeLessThanOrEqual(4)
  await expect(hero.page.getByRole('row', { name: /nowicjusza siły \+/ })).toContainText(String(amount(ring)))
})

test('zdarzenia świata zmieniają szanse złodzieja', async ({ game }) => {
  const { worldEvents } = game.schema
  const thief = await game.play({ class: 'rogue', level: 1, robbery: 60 })
  const chance = async () => {
    await thief.goto('/zbrojmistrz')
    return thief.page.getByRole('row', { name: /Rapier z miedzi/ }).innerText()
  }
  // (10 + 3 × 27^¼ + 60) / 6 ≈ 13%.
  expect(await chance()).toContain('nikła szansa')
  await game.db.insert(worldEvents).values({ name: 'eclipse', good: true, mainResets: 2, afterResets: 0 })
  expect(await chance()).toContain('nie będzie łatwo')
  await game.db.delete(worldEvents)
  await game.db
    .insert(worldEvents)
    .values({ name: 'high_crime', good: false, mainResets: 2, afterResets: 0, location: 'altara' })
  await thief.set({ robbery: 8 })
  expect(await chance()).toContain('wręcz niemożliwa')
  await game.db.delete(worldEvents)
})

test('restart postaci: zwykły opróżnia miejsca na ekwipunek, pełny zabiera wszystko', async ({ game }) => {
  const hero = await game.play({ resources: { coal: 500, mithril: 900 } })
  const sword = { name: 'Miecz próbny', type: 'weapon', power: 3, durability: 40, maxDurability: 40 } as const
  const arrows = {
    name: 'Strzały próbne',
    type: 'arrows',
    power: 3,
    durability: 12,
    maxDurability: 35,
  } as const
  await hero.giveItem(sword, { place: 'equipped' })
  await hero.giveItem(arrows, { place: 'equipped' })
  await hero.givePotion({ name: 'mikstura z Illani', type: 'healing', effect: 'leczy', power: 5 })
  const { items, potions } = game.schema
  const mine = () => game.db.select().from(items).where(eq(items.ownerId, hero.id))

  await game.db.transaction((tx) => resetCharacter(tx, hero.id, { hard: false }))
  expect((await mine()).map((item) => [item.place, item.durability]).sort()).toEqual([
    ['backpack', 12],
    ['backpack', 40],
  ])
  expect((await hero.resources()).coal).toBe(500)

  await game.db.transaction((tx) => resetCharacter(tx, hero.id, { hard: true }))
  expect(await mine()).toHaveLength(0)
  expect(await game.db.select().from(potions).where(eq(potions.ownerId, hero.id))).toHaveLength(0)
  expect(await hero.resources()).toMatchObject({ coal: 0, mithril: 50, pine: 50 })
})
