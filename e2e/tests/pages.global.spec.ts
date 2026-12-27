import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('od północy znów można głosować na toplisty', async ({ game }) => {
  const { unvisited } = game.schema
  const hero = await game.play()
  const kinds = async () =>
    (await game.db.select().from(unvisited).where(eq(unvisited.playerId, hero.id))).map((row) => row.kind)
  await game.reset('small')
  expect(await kinds()).not.toContain('voteOne')
  await game.reset('main')
  expect(await kinds()).toEqual(expect.arrayContaining(['voteOne', 'voteTwo', 'voteThree']))
  await hero.goto('/glosuj')
  await expect(hero.page.getByRole('button', { name: /^Głosuj:/ })).toHaveCount(3)
})
