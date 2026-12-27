import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'
import { buildOutpost, giveCore, outpostOf } from '../support/outposts.ts'
import { journalOf } from '../support/tribes.ts'

test('każdy reset daje Punkty Akcji i odpoczynek', async ({ game }) => {
  const small = await game.createPlayer()
  const large = await game.createPlayer()
  await buildOutpost(game, small.id, { turns: 1.5, fatigue: 130, attacks: 3, warriors: 10, gold: 1000 })
  await buildOutpost(game, large.id, { turns: 0, fatigue: 40, size: 60, warriors: 1000 })
  await game.reset('small')
  expect(await outpostOf(game, small.id)).toMatchObject({ turns: 3.5, fatigue: 30, attacks: 0, gold: 1000 })
  const rested = (await outpostOf(game, large.id))!
  expect(rested.fatigue).toBe(0)
  // Tysiąc żołnierzy daje losowo do dwóch dodatkowych punktów.
  expect(rested.turns).toBeGreaterThanOrEqual(2)
  expect(rested.turns).toBeLessThanOrEqual(4)
})

test('żołd wypłacany raz dziennie', async ({ game }) => {
  const rich = await game.createPlayer()
  const poor = await game.createPlayer()
  await buildOutpost(game, rich.id, { warriors: 10, catapults: 2, gold: 1000, upkeepBonus: 50, size: 5 })
  // Należność: 100 × 9 + 10 × 9 = 990; braki pokrywają odchodzący piechurzy.
  await buildOutpost(game, poor.id, { warriors: 100, archers: 10, gold: 90, size: 6 })
  await game.reset('main')
  expect(await outpostOf(game, rich.id)).toMatchObject({ gold: 1000 - 48, warriors: 10, size: 5 })
  expect(await outpostOf(game, poor.id)).toMatchObject({ gold: 0, warriors: 0, archers: 10, size: 6 })
  expect(await journalOf(game, poor.id)).toContain('nieopłaceni żołnierze opuszczają cię!')
})

test('pusta strażnica niszczeje, a bestie wracają na polanę', async ({ game }) => {
  const hero = await game.play()
  await buildOutpost(game, hero.id, { size: 2, gold: 1000, lairs: 1 })
  const coreId = await giveCore(game, hero.id, { place: 'outpost' })
  const { outpostBeasts, playerCores } = game.schema
  await game.db
    .insert(outpostBeasts)
    .values({ playerId: hero.id, coreId, name: 'Wilk Burek', attack: 1, defence: 1, morale: 1 })
  await game.reset('main')
  expect(await outpostOf(game, hero.id)).toMatchObject({ size: 1, gold: 950 })
  expect(await journalOf(game, hero.id)).toContain('Jej rozmiar zmalał do 1.')
  await game.reset('main')
  expect(await outpostOf(game, hero.id)).toBeNull()
  expect(await journalOf(game, hero.id)).toContain('popadła w ruinę')
  const [core] = await game.db.select().from(playerCores).where(eq(playerCores.id, coreId))
  expect(core!.place).toBe('glade')
  await hero.goto('/straznica')
  await expect(hero.page.getByRole('button', { name: 'Kupuję' })).toBeVisible()
})

test('restart postaci zabiera strażnicę', async ({ game }) => {
  const { hooks } = await import('@orodlin/server/modules/outposts/hooks')
  const hero = await game.play()
  await buildOutpost(game, hero.id, { warriors: 5 })
  await game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, false))
  await hero.goto('/straznica')
  await expect(hero.page.getByText('Nie masz dostępu do strażnicy!')).toBeVisible()
})
