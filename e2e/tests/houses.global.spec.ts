import { hooks } from '@orodlin/server/modules/houses/hooks'
import { sleepingPlayers } from '@orodlin/server/modules/houses/service'
import { eq } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'

const housesOf = (game: Game, ownerId: number) => {
  const { houses } = game.schema
  return game.db.select().from(houses).where(eq(houses.ownerId, ownerId)).orderBy(houses.id)
}

test('punkty budowlane przychodzą co reset, a nowy dzień wyprowadza współlokatora', async ({ game }) => {
  const hero = await game.play({ restedAtHome: true })
  await game.db
    .insert(game.schema.houses)
    .values({ ownerId: hero.id, town: 'altara', rooms: 4, lands: 4, lodgerMovedOut: true, bedroom: true })
  await game.reset('small')
  expect(await housesOf(game, hero.id)).toMatchObject([{ buildPoints: 12, lodgerMovedOut: true }])
  await game.reset('main')
  expect(await housesOf(game, hero.id)).toMatchObject([{ buildPoints: 14, lodgerMovedOut: false }])
  const lodger = await game.createPlayer()
  await hero.goto('/domy/moj')
  await expect(hero.section('Sypialnia')).not.toContainText('Dzisiaj już odpoczywałeś.')
  await hero.pickPlayer('Współlokator', lodger)
  await hero.act('Dodaj współlokatora', 'Dodałeś współlokatora do domu.')
})

test('śpiący gracze', async ({ game }) => {
  const awake = await game.createPlayer()
  const asleep = await game.createPlayer({ asleep: true })
  expect(await sleepingPlayers(game.db, [awake.id, asleep.id])).toEqual(new Set([asleep.id]))
  expect(await sleepingPlayers(game.db, [])).toEqual(new Set())
})

test('restart postaci: domy przejmuje współlokator, dom na sprzedaż czeka, a gościna trwa', async ({
  game,
}) => {
  const hero = await game.play()
  const lodger = await game.createPlayer()
  const landlord = await game.createPlayer()
  await game.db.insert(game.schema.houses).values([
    { ownerId: hero.id, town: 'altara', name: 'Wspólny', lands: 4, rooms: 4, lodgerId: lodger.id },
    { ownerId: hero.id, town: 'ardulith', name: 'Ustronie' },
    { ownerId: hero.id, town: 'ardulith', salePrice: 100 },
    { ownerId: landlord.id, town: 'ardulith', lands: 4, rooms: 4, lodgerId: hero.id },
  ])
  await game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, false))
  expect(await housesOf(game, hero.id)).toMatchObject([{ town: 'ardulith', salePrice: 100 }])
  const inherited = await housesOf(game, lodger.id)
  expect(inherited.map(({ name, lodgerId }) => [name, lodgerId]).sort()).toEqual([
    ['Ustronie', null],
    ['Wspólny', null],
  ])
  expect(await housesOf(game, landlord.id)).toMatchObject([{ lodgerId: hero.id }])

  // Bez współlokatora domy przepadają.
  await game.db.transaction((tx) => hooks.resetPlayer!(tx, lodger.id, false))
  expect(await housesOf(game, lodger.id)).toEqual([])
})
