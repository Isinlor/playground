import { addAstralPlan } from '@orodlin/server/core/inventory'
import { eq } from 'drizzle-orm'
import { behindBack, choose, fill, givePlans, itemsOf, losePlans } from '../support/crafting.ts'
import { expect, test } from '../support/fixtures.ts'

const SMITH = { location: 'ardulith', level: 50, smithing: 100, strength: 100, agility: 100 } as const

test('kowal kupuje plany', async ({ game }) => {
  const hero = await game.play({ ...SMITH, gold: 2500 })
  await hero.goto('/kuznia')
  await hero.page.getByRole('link', { name: 'Kup pierwszy plan' }).click()
  await expect(hero.page).toHaveURL('/kuznia/plany')
  for (const group of ['Broń', 'Zbroje', 'Tarcze', 'Hełmy', 'Nagolenniki']) {
    // 15 planów i nagłówek; testy panelu administratora mogą w tym czasie dodać własne.
    await expect.poll(() => hero.section(group).getByRole('row').count()).toBeGreaterThanOrEqual(16)
  }
  const row = (name: string) => hero.page.getByRole('row').filter({ hasText: name })
  await hero.act('Kup', 'Zapłaciłeś 500 sztuk złota i kupiłeś za to nowy plan przedmiotu: Krótki miecz', {
    within: row('Krótki miecz'),
  })
  await expect(row('Krótki miecz')).toContainText('Masz już ten plan')
  expect((await hero.row()).gold).toBe(2000)
  await hero.act('Kup', 'Nie stać cię!', { within: row('Bajdana') })

  // Plan kupiony w innym oknie: przycisk na starej stronie już nie działa.
  await behindBack(hero, row('Anima'), () => givePlans(game, hero.id, 'smithy', 'Anima'))
  await hero.act('Kup', 'Masz już taki plan!', { within: row('Anima') })
  expect((await hero.row()).gold).toBe(2000)
})

test('kowal wykuwa zwykłe i smocze miecze', async ({ game }) => {
  const hero = await game.play({ ...SMITH, energy: 10, resources: { copper: 5 } })
  await givePlans(game, hero.id, 'smithy', 'Krótki miecz')
  await hero.goto('/kuznia')
  await choose(hero, 'Przedmiot', 'Krótki miecz')
  await expect(hero.page.getByText('Jedna próba: 1 energii')).toBeVisible()
  await fill(hero, 'Energia do zużycia', 3)
  // Udany zwykły, nieudany, udany smoczy (rodzaj 50, premia 60 ograniczona jakością miedzi).
  await hero.roll(1, 100, 100, 1, 1, 50, 60)
  await hero.act('Wykonuj', 'Wykonałeś Krótki miecz z miedzi 2 razy.')
  await expect(hero.flash).toContainText('Wśród Twoich dzieł są wyjątkowe: Smoczy Krótki miecz z miedzi')
  await expect(hero.flash).toContainText('102 PD')
  expect(await itemsOf(game, hero.id)).toMatchObject([
    { name: 'Krótki miecz z miedzi', power: 1, maxDurability: 40, amount: 1 },
    { name: 'Smoczy Krótki miecz z miedzi', power: 7, amount: 1 },
  ])
  expect(await hero.row()).toMatchObject({ energy: 7, smithing: 100.03, exp: 102 })
  expect((await hero.resources()).copper).toBe(2)

  await fill(hero, 'Energia do zużycia', 1)
  await hero.roll(96)
  await hero.act('Wykonuj', 'niestety nie udało się. Zdobywasz 0,01 poziomu')
  await fill(hero, 'Energia do zużycia', 2)
  await hero.act('Wykonuj', 'Nie masz tylu materiałów!')
  await fill(hero, 'Energia do zużycia', 7)
  await hero.act('Wykonuj', 'Nie masz tyle energii.')
  expect(await hero.row()).toMatchObject({ energy: 6 })

  await hero.page.reload()
  await choose(hero, 'Przedmiot', 'Krótki miecz')
  await fill(hero, 'Energia do zużycia', 1)
  await losePlans(game, hero.id)
  await hero.act('Wykonuj', 'Nie masz takiego planu!')
})

test('rzemieślnik wykuwa elfią zbroję ze stali', async ({ game }) => {
  const hero = await game.play({ ...SMITH, class: 'artisan', energy: 20, resources: { steel: 30 } })
  await givePlans(game, hero.id, 'smithy', 'Koszulka kolcza', 'Krótki miecz')
  await hero.goto('/kuznia')
  await choose(hero, 'Przedmiot', 'Koszulka kolcza')
  await choose(hero, 'Metal', 'Sztabki stali')
  await hero.page.getByRole('button', { name: /Energia do zużycia: wszystko/ }).click()
  await hero.roll(1, 1, 69, 60)
  await hero.act('Wykonuj', 'Elfia Koszulka kolcza ze stali')
  const [armor] = await itemsOf(game, hero.id)
  // Kara 5 zmienia się w premię: rzut 60 + 1/50 zręczności, a ponad to 1/20 zręczności rzemieślnika.
  expect(armor).toMatchObject({ power: 30, agilityPenalty: 5 - 62 - 5, maxDurability: 260 })
  expect((await hero.row()).energy).toBe(0)
})

test('praca na raty zostaje na warsztacie', async ({ game }) => {
  const hero = await game.play({ ...SMITH, energy: 30, resources: { bronze: 15 } })
  await givePlans(game, hero.id, 'smithy', 'Szabla')
  await hero.goto('/kuznia')
  await choose(hero, 'Przedmiot', 'Szabla')
  await choose(hero, 'Metal', 'Sztabki brązu')
  await fill(hero, 'Energia do zużycia', 4)
  await hero.act('Wykonuj', 'wykonałeś go w 40 procentach')
  expect((await hero.resources()).bronze).toBe(0)

  const work = hero.section('Zaczęta praca')
  await expect(work).toContainText('Obecnie wykonujesz Szabla z brązu')
  await expect(work).toContainText('Potrzeba jeszcze 6 energii')
  await fill(hero, 'Energia', 7)
  await hero.act('Pracuj dalej', 'więcej energii niż trzeba')
  await fill(hero, 'Energia', 3)
  await hero.act('Pracuj dalej', 'Teraz jest on wykonany w 70 procentach')
  await work.getByRole('button', { name: /wszystko/ }).click()
  await hero.roll(1, 100)
  await hero.act('Pracuj dalej', 'Wykonałeś Szabla z brązu 1 raz.')
  await expect(work).toBeHidden()
  expect((await hero.row()).energy).toBe(20)
  expect(await itemsOf(game, hero.id)).toMatchObject([{ name: 'Szabla z brązu', power: 10 }])

  // Przedmiot zaczęty w innym oknie blokuje następny.
  const { craftPlans, unfinishedWorks } = game.schema
  const [plan] = await game.db.select().from(craftPlans).where(eq(craftPlans.name, 'Szabla'))
  await hero.page.reload()
  await choose(hero, 'Przedmiot', 'Szabla')
  await fill(hero, 'Energia do zużycia', 10)
  await game.db.insert(unfinishedWorks).values({
    playerId: hero.id,
    craft: 'smithy',
    planId: plan!.id,
    variant: 'copper',
    energyUsed: 1,
    energyNeeded: 10,
  })
  await hero.act('Wykonuj', 'pracujesz już nad jednym')
  await fill(hero, 'Energia', 1)
  await game.db.delete(unfinishedWorks).where(eq(unfinishedWorks.playerId, hero.id))
  await hero.act('Pracuj dalej', 'Nie wykonujesz takiego przedmiotu!')
})

test('do kuźni wchodzi tylko żywy mieszkaniec Agarakaru', async ({ game }) => {
  const ghost = await game.play({ ...SMITH, hp: 0 })
  await ghost.goto('/kuznia')
  await expect(ghost.page.getByRole('alert')).toContainText('jesteś martwy')
  const stranger = await game.play({ ...SMITH, location: 'altara' })
  await stranger.goto('/kuznia')
  await expect(stranger.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

const ASTRAL_COSTS = {
  adamantium: 2500,
  crystal: 1250,
  meteor: 250,
  pine: 6000,
  hazel: 4000,
  yew: 1500,
  elm: 1000,
  copper: 3000,
  bronze: 2000,
  brass: 1000,
  iron: 750,
  steel: 500,
  coal: 10_000,
  mithril: 4000,
}

test('astralna konstrukcja: porażka, sukces i brak surowców', async ({ game }) => {
  const stock = Object.fromEntries(Object.entries(ASTRAL_COSTS).map(([key, amount]) => [key, amount * 2]))
  const hero = await game.play({ ...SMITH, smithing: 200, fletching: 200, energy: 200, resources: stock })
  await hero.goto('/kuznia/astral')
  await expect(hero.page.getByText('Nie posiadasz żadnych kompletnych planów')).toBeVisible()

  await addAstralPlan(game.db, { ownerId: hero.id }, { kind: 'P', tier: 0 }, 2)
  await hero.page.reload()
  await expect(hero.page.getByText('Planów: 2. Szansa: 95%. Energia: 50.')).toBeVisible()
  // Porażka: rzut 5 zabiera piątą część surowców, a rzut 1 niszczy plan.
  await hero.roll(96, 5, 1)
  await hero.act('Wykonaj', 'niestety nie udało się')
  await expect(hero.flash).toContainText('plan uległ zniszczeniu')
  expect(await hero.resources()).toMatchObject({ adamantium: 4500, coal: 18_000, mithril: 7200 })
  await expect(hero.page.getByText('Planów: 1.')).toBeVisible()

  await hero.roll(95, 20, 500)
  await hero.act('Wykonaj', 'Zdobywasz 3 750 punktów doświadczenia oraz 1 do odpowiedniej umiejętności')
  expect(await hero.row()).toMatchObject({ energy: 100, smithing: 201 })
  expect(await hero.resources()).toMatchObject({ adamantium: 2000, coal: 8000, mithril: 3200 })
  const { astralPieces, playerStatistics } = game.schema
  const pieces = await game.db.select().from(astralPieces).where(eq(astralPieces.ownerId, hero.id))
  expect(pieces).toMatchObject([{ kind: 'O', tier: 0, piece: 0, amount: 1 }])
  const statistics = await game.db
    .select()
    .from(playerStatistics)
    .where(eq(playerStatistics.playerId, hero.id))
  expect(statistics).toMatchObject([{ key: 'astralComponentsCreated', value: 1 }])

  await hero.act('Wykonaj', 'Nie masz tyle surowca')
  await hero.set({ energy: 49 })
  for (const [key, amount] of Object.entries(ASTRAL_COSTS)) await hero.give(key as 'coal', amount)
  await hero.act('Wykonaj', 'Nie masz takiej ilości energii.')
})
