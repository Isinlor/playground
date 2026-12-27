import { bumpStatistic } from '@orodlin/server/core/statistics'
import { hooks } from '@orodlin/server/modules/crafting/hooks'
import { awardPremiumPoints, premiumPointsOf } from '@orodlin/server/modules/crafting/service'
import { eq } from 'drizzle-orm'
import { givePlans } from '../support/crafting.ts'
import { expect, test } from '../support/fixtures.ts'

test('restart postaci odbiera plany, hutę i licencje, ale nie Valary', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith' })
  const { craftPlans, lumberLicences, playerStatistics, smelters, unfinishedWorks } = game.schema
  await givePlans(game, hero.id, 'smithy', 'Szabla')
  const [plan] = await game.db.select().from(craftPlans).where(eq(craftPlans.name, 'Szabla'))
  await game.db.insert(unfinishedWorks).values({
    playerId: hero.id,
    craft: 'smithy',
    planId: plan!.id,
    variant: 'copper',
    energyUsed: 1,
    energyNeeded: 10,
  })
  await game.db.insert(smelters).values({ playerId: hero.id, level: 3 })
  await game.db.insert(lumberLicences).values({ playerId: hero.id, level: 2 })
  await awardPremiumPoints(game.db, hero.id, 7)
  await bumpStatistic(game.db, hero.id, 'astralComponentsCreated', 2)
  await bumpStatistic(game.db, hero.id, 'astralComponentsCreated')

  await game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, false))

  await hero.goto('/kuznia')
  await expect(hero.page.getByText('Nie masz jeszcze żadnych planów.')).toBeVisible()
  await hero.goto('/huta')
  await expect(hero.page.getByText('Poziom Twojej huty: 0')).toBeVisible()
  await hero.set({ location: 'altara' })
  await hero.goto('/tartak/licencje')
  await expect(hero.page.getByText('Najpierw kup poprzednią')).toHaveCount(3)
  expect(await premiumPointsOf(game.db, hero.id)).toEqual({ balance: 7, era: 7, total: 7 })
  const statistics = await game.db
    .select()
    .from(playerStatistics)
    .where(eq(playerStatistics.playerId, hero.id))
  expect(statistics).toMatchObject([{ key: 'astralComponentsCreated', value: 3 }])
})
