import { addAstralPlan } from '@orodlin/server/core/inventory'
import { eq } from 'drizzle-orm'
import { behindBack, choose, fill, givePlans, losePlans } from '../support/crafting.ts'
import { expect, type Game, test } from '../support/fixtures.ts'

const HEALING = 'słaba mikstura z Illani'
const POISON = 'bardzo słaba trucizna z Dynallca'

const potionsOf = async (game: Game, playerId: number) => {
  const { potions } = game.schema
  const rows = await game.db.select().from(potions).where(eq(potions.ownerId, playerId))
  return rows.map(({ name, power, amount }) => ({ name, power, amount })).sort((a, b) => a.power - b.power)
}

test('alchemik kupuje przepis i warzy mikstury', async ({ game }) => {
  // Szansa: 5 × (15 − 5) + 30/3 + 100/10 = 70.
  const hero = await game.play({
    level: 15,
    alchemy: 30,
    intelligence: 100,
    gold: 4000,
    energy: 9,
    resources: { illani: 7 },
  })
  await hero.goto('/alchemia')
  await hero.page.getByRole('link', { name: 'Kup pierwszy przepis' }).click()
  const row = hero.page.getByRole('row').filter({ has: hero.page.getByText(HEALING, { exact: true }) })
  await hero.act('Kup', `Zapłaciłeś 4 000 sztuk złota i kupiłeś za to nowy przepis na: ${HEALING}.`, {
    within: row,
  })
  await hero.page.getByRole('link', { name: 'Pracownia', exact: true }).click()
  await choose(hero, 'Mikstura', HEALING)
  await fill(hero, 'Liczba prób', 3)
  // Dwie mikstury z jednej porcji, jedna zwykła i jedna słabsza.
  await hero.roll(19, 20, 70)
  await hero.act('Wykonuj', `Wykonałeś: ${HEALING} (+20) × 3, ${HEALING} (K) (+20) × 1.`)
  await expect(hero.flash).toContainText('12 PD oraz 0,06 poziomu')
  expect(await potionsOf(game, hero.id)).toEqual(
    expect.arrayContaining([
      { name: HEALING, power: 20, amount: 3 },
      { name: `${HEALING} (K)`, power: 20, amount: 1 },
    ]),
  )
  expect(await hero.row()).toMatchObject({ energy: 3, alchemy: 30.06 })
  expect((await hero.resources()).illani).toBe(1)

  await fill(hero, 'Liczba prób', 1)
  await hero.act('Wykonuj', 'Nie masz tylu ziół!')
  await fill(hero, 'Liczba prób', 2)
  await hero.act('Wykonuj', 'Nie masz tyle energii!')
  await hero.page.reload()
  await choose(hero, 'Mikstura', HEALING)
  await fill(hero, 'Liczba prób', 1)
  await losePlans(game, hero.id)
  await hero.act('Wykonuj', 'Nie masz takiego przepisu.')
  await hero.set({ hp: 0 })
  await hero.goto('/alchemia/przepisy')
  await behindBack(hero, row, () => givePlans(game, hero.id, 'alchemy', HEALING))
  await hero.act('Kup', 'Masz już taki przepis!', { within: row })
})

test('rzemieślnik warzy mocniejsze trucizny', async ({ game }) => {
  const hero = await game.play({
    class: 'artisan',
    level: 20,
    alchemy: 60,
    energy: 20,
    resources: { dynallca: 10 },
  })
  await givePlans(game, hero.id, 'alchemy', POISON)
  await hero.goto('/alchemia')
  await choose(hero, 'Mikstura', POISON)
  await hero.page.getByRole('button', { name: /Liczba prób: wszystko \(2\)/ }).click()
  await hero.roll(50, 90, 50, 89)
  await hero.act('Wykonuj', `${POISON} (S) (+20) × 1`)
  // Doświadczenie: (10 × 5 + 5) × 2 dla rzemieślnika.
  await expect(hero.flash).toContainText('110 PD')
  expect(await potionsOf(game, hero.id)).toEqual([
    { name: POISON, power: 10, amount: 1 },
    { name: `${POISON} (S)`, power: 20, amount: 1 },
  ])
  await hero.set({ hp: 0 })
  await fill(hero, 'Liczba prób', 1)
  await hero.act('Wykonuj', 'jesteś martwy')
})

test('astralna mikstura', async ({ game }) => {
  const hero = await game.play({
    level: 50,
    alchemy: 200,
    energy: 60,
    resources: { illani: 3000, nutari: 1000, illanias: 2000, dynallca: 1000 },
  })
  await addAstralPlan(game.db, { ownerId: hero.id }, { kind: 'R', tier: 0 })
  await hero.goto('/alchemia/astral')
  await expect(hero.page.getByText('Szansa: 50%. Energia: 50.')).toBeVisible()
  await hero.roll(50, 20, 1)
  await hero.act('Wykonaj', 'Zdobywasz 3 002 punktów doświadczenia oraz 1')
  expect(await hero.resources()).toMatchObject({ illani: 0, nutari: 0, illanias: 0, dynallca: 0 })
  expect((await hero.row()).alchemy).toBe(201)
})
