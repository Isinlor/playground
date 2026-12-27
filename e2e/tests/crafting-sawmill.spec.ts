import { addAstralPlan } from '@orodlin/server/core/inventory'
import { lumberLicence } from '@orodlin/server/modules/crafting/service'
import { eq } from 'drizzle-orm'
import { behindBack, choose, fill, givePlans, itemsOf } from '../support/crafting.ts'
import { expect, test } from '../support/fixtures.ts'

const FLETCHER = { location: 'altara', level: 50, fletching: 100, strength: 100, agility: 100 } as const

test('licencje na wyrąb kupuje się po kolei', async ({ game }) => {
  const hero = await game.play({ ...FLETCHER, gold: 63_000, resources: { mithril: 309 } })
  await hero.goto('/tartak')
  await hero.page.getByRole('link', { name: 'Licencje na wyrąb' }).click()
  await expect(hero.page.getByText('Najpierw kup poprzednią')).toHaveCount(3)
  expect(await lumberLicence(game.db, hero.id)).toBe(0)
  await hero.act('Kup', 'Kupiłeś licencję ucznia drwalskiego za 1 000 sztuk złota.')
  await hero.act('Kup', 'Kupiłeś licencję starszego ucznia za 2 000 sztuk złota.')
  await hero.act('Kup', 'Kupiłeś licencję eksperta za 10 000 sztuk złota.')
  await expect(hero.page.getByText('Masz już tę licencję')).toHaveCount(3)
  await hero.act('Kup', 'Nie masz tyle mithrilu.')
  expect((await hero.row()).gold).toBe(50_000)
  await hero.give('mithril', 1)
  await hero.set({ gold: 49_999 })
  await hero.act('Kup', 'Nie stać cię!')
  await hero.set({ gold: 100_000 })
  await hero.act('Kup', 'Kupiłeś licencję mistrza za 50 000 sztuk złota.')
  expect(await lumberLicence(game.db, hero.id)).toBe(4)
  expect((await hero.resources()).mithril).toBe(0)
  await expect(hero.page.getByRole('button', { name: 'Kup', exact: true })).toHaveCount(0)
})

test('ostatniej licencji nie da się kupić dwa razy', async ({ game }) => {
  const hero = await game.play({ ...FLETCHER, gold: 100_000 })
  await hero.goto('/tartak/licencje')
  const { lumberLicences } = game.schema
  await behindBack(hero, hero.page.getByRole('button', { name: 'Kup', exact: true }), () =>
    game.db.insert(lumberLicences).values({ playerId: hero.id, level: 4 }),
  )
  await hero.act('Kup', 'Nie możesz zakupić kolejnych licencji.')
  expect((await hero.row()).gold).toBe(100_000)
})

test('łucznik kupuje plan i robi łuk kompozytowy', async ({ game }) => {
  // Każda postać zaczyna z 50 sztukami drewna sosnowego.
  const woods = { hazel: 4, yew: 2, elm: 2 }
  const hero = await game.play({ ...FLETCHER, gold: 500, energy: 5, resources: woods })
  await hero.goto('/tartak')
  await hero.page.getByRole('link', { name: 'Kup pierwszy plan' }).click()
  const row = hero.page.getByRole('row').filter({ hasText: 'Łuk ćwiczebny' })
  await hero.act('Kup', 'kupiłeś za to nowy plan przedmiotu: Łuk ćwiczebny', { within: row })
  await hero.page.getByRole('link', { name: 'Tartak' }).last().click()

  await choose(hero, 'Przedmiot', 'Łuk ćwiczebny')
  await choose(hero, 'Rodzaj łuku', 'kompozytowy')
  await fill(hero, 'Energia do zużycia', 1)
  // Rzut 67 oznaczałby krasnoludzki łuk, ale takie robi tylko rzemieślnik.
  await hero.roll(1, 1, 67, 60)
  await hero.act('Wykonuj', 'Wykonałeś Łuk ćwiczebny kompozytowy 1 raz.')
  expect(await hero.resources()).toMatchObject({ pine: 48, hazel: 2, yew: 0, elm: 0 })
  expect(await itemsOf(game, hero.id)).toMatchObject([
    { name: 'Łuk ćwiczebny kompozytowy', type: 'bow', speedBonus: 1, maxDurability: 640, twoHanded: true },
  ])
  await fill(hero, 'Energia do zużycia', 1)
  await hero.act('Wykonuj', 'Nie masz tylu materiałów!')
  await choose(hero, 'Rodzaj łuku', 'z leszczyny')
  await fill(hero, 'Energia do zużycia', 1)
  await hero.roll(100)
  await hero.act('Wykonuj', 'Próbowałeś wykonać Łuk ćwiczebny z leszczyny, niestety nie udało się.')
})

test('rzemieślnik robi elfie i krasnoludzkie łuki', async ({ game }) => {
  const hero = await game.play({ ...FLETCHER, class: 'artisan', energy: 5, resources: { yew: 4 } })
  await givePlans(game, hero.id, 'sawmill', 'Łuk ćwiczebny')
  await hero.goto('/tartak')
  await choose(hero, 'Przedmiot', 'Łuk ćwiczebny')
  await choose(hero, 'Rodzaj łuku', 'z cisu')
  await fill(hero, 'Energia do zużycia', 2)
  await hero.roll(1, 1, 34, 60, 1, 1, 67, 60)
  await hero.act('Wykonuj', 'Elfi Łuk ćwiczebny z cisu, Krasnoludzki Łuk ćwiczebny z cisu')
  const bows = await itemsOf(game, hero.id)
  expect(bows.map((bow) => bow.name)).toEqual([
    'Elfi Łuk ćwiczebny z cisu',
    'Krasnoludzki Łuk ćwiczebny z cisu',
  ])
  expect(bows[0]!.speedBonus).toBeGreaterThan(1)
  expect(bows[1]!.maxDurability).toBeGreaterThan(80)
})

test('strzały trafiają do pełnych kołczanów i jednego napoczętego', async ({ game }) => {
  const hero = await game.play({ ...FLETCHER, energy: 5, resources: { hazel: 3 } })
  await givePlans(game, hero.id, 'sawmill', 'Strzały ćwiczebne')
  await hero.goto('/tartak')
  await choose(hero, 'Przedmiot', 'Strzały ćwiczebne')
  await expect(hero.page.getByLabel('Rodzaj łuku')).toHaveCount(0)
  await fill(hero, 'Energia do zużycia', 1)
  await hero.roll(1, 100)
  await hero.act('Wykonuj', 'Wykonałeś Strzały ćwiczebne 1 raz.')
  const quivers = async (name: string) =>
    (await itemsOf(game, hero.id))
      .filter((item) => item.name === name)
      .map(({ amount, durability }) => [amount, durability])
      .sort((a, b) => b[1]! - a[1]!)
  expect(await quivers('Strzały ćwiczebne')).toEqual([
    [2, 35],
    [1, 30],
  ])
  await fill(hero, 'Energia do zużycia', 2)
  await hero.roll(1, 100, 1, 1, 33, 60)
  await hero.act('Wykonuj', 'Smocze Strzały ćwiczebne')
  expect(await quivers('Strzały ćwiczebne')).toEqual([
    [5, 35],
    [1, 25],
  ])
  expect(await quivers('Smocze Strzały ćwiczebne')).toEqual([
    [2, 35],
    [1, 30],
  ])
})

test('łuk robiony na raty', async ({ game }) => {
  const hero = await game.play({ ...FLETCHER, energy: 10, resources: { elm: 8 } })
  await givePlans(game, hero.id, 'sawmill', 'Łuk giermka')
  await hero.goto('/tartak')
  await choose(hero, 'Przedmiot', 'Łuk giermka')
  await choose(hero, 'Rodzaj łuku', 'z wiązu')
  await fill(hero, 'Energia do zużycia', 1)
  await hero.act('Wykonuj', 'wykonałeś go w 33 procentach')
  await hero.set({ energy: 0 })
  await fill(hero, 'Energia', 1)
  await hero.act('Pracuj dalej', 'Nie masz tyle energii.')
  await hero.set({ energy: 2 })
  await fill(hero, 'Energia', 2)
  await hero.roll(1, 100)
  await hero.act('Pracuj dalej', 'Wykonałeś Łuk giermka z wiązu 1 raz.')
  expect((await hero.resources()).elm).toBe(0)
})

test('martwy nie pracuje w tartaku, ale może się rozejrzeć', async ({ game }) => {
  const hero = await game.play({ ...FLETCHER, hp: 0, energy: 5, resources: { hazel: 5 } })
  await givePlans(game, hero.id, 'sawmill', 'Strzały ćwiczebne')
  await hero.goto('/tartak')
  await choose(hero, 'Przedmiot', 'Strzały ćwiczebne')
  await fill(hero, 'Energia do zużycia', 1)
  await hero.act('Wykonuj', 'jesteś martwy')
  await hero.page.reload()
  await choose(hero, 'Przedmiot', 'Strzały ćwiczebne')
  await fill(hero, 'Energia do zużycia', 1)
  await hero.set({ hp: 1, location: 'ardulith' })
  await hero.act('Wykonuj', 'Nie możesz tego zrobić w tym miejscu.')
})

test('astralna konstrukcja z tartaku rozwija stolarstwo', async ({ game }) => {
  const rich = ['adamantium', 'crystal', 'meteor', 'pine', 'hazel', 'yew', 'elm', 'copper', 'bronze']
  const metals = ['brass', 'iron', 'steel', 'coal', 'mithril']
  const resources = Object.fromEntries([...rich, ...metals].map((key) => [key, 50_000]))
  const hero = await game.play({
    ...FLETCHER,
    fletching: 400,
    smithing: 100,
    energy: 200,
    resources,
  })
  await addAstralPlan(game.db, { ownerId: hero.id }, { kind: 'P', tier: 4 })
  await hero.goto('/tartak/astral')
  // Najtrudniejszy komponent: (400 + 100) × 1/20 = 25%.
  await expect(hero.page.getByText('Szansa: 25%. Energia: 150.')).toBeVisible()
  await hero.roll(25, 20, 1)
  await hero.act('Wykonaj', 'oraz 3 do odpowiedniej umiejętności')
  expect(await hero.row()).toMatchObject({ fletching: 403, smithing: 100 })
  expect(await hero.resources()).toMatchObject({ pine: 30_000, mithril: 42_000 })

  // Plan zużyty w innym oknie.
  const { astralPlans } = game.schema
  await behindBack(hero, hero.page.getByRole('button', { name: 'Wykonaj' }), () =>
    game.db.delete(astralPlans).where(eq(astralPlans.ownerId, hero.id)),
  )
  await hero.act('Wykonaj', 'Nie posiadasz żadnych kompletnych planów')
})
