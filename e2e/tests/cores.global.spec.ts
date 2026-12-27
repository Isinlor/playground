import { hooks } from '@orodlin/server/modules/cores/hooks'
import { coreRow, coresOf, giveCore } from '../support/cores.ts'
import { expect, test } from '../support/fixtures.ts'

test('mały reset odnawia walki', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const wolf = await giveCore(game, hero, { fights: 3, age: 5, rest: 2, hp: 0, status: 'arena' })
  await game.reset('small')
  expect(await coreRow(game, wolf.id)).toMatchObject({ fights: 0, age: 5, rest: 2, hp: 0, status: 'arena' })
})

test('główny reset: wiek, odpoczynek i wskrzeszenie', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const tired = await giveCore(game, hero, { age: 1, rest: 2 })
  const rested = await giveCore(game, hero, { age: 3, rest: 0, hp: 5, status: 'arena' })
  const dead = await giveCore(game, hero, { hp: 0, status: 'arena' })
  const guard = await giveCore(game, hero, { hp: 0, status: 'outpost' })
  await game.reset('main')
  expect(await coreRow(game, tired.id)).toMatchObject({ age: 2, rest: 1 })
  expect(await coreRow(game, rested.id)).toMatchObject({ age: 4, rest: 0, hp: 5, status: 'arena' })
  expect(await coreRow(game, dead.id)).toMatchObject({ hp: 180, status: 'idle' })
  expect(await coreRow(game, guard.id)).toMatchObject({ hp: 180, status: 'outpost' })
  await hero.goto('/chowance/moje')
  await expect(hero.page.getByRole('cell', { name: 'młody' })).toHaveCount(0)
})

test('restart postaci zabiera chowańce i licencję', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const other = await game.createPlayer({ corePass: true })
  await giveCore(game, hero)
  await giveCore(game, hero, { status: 'market', price: 5 })
  const foreign = await giveCore(game, other)
  await game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, false))
  expect(await coresOf(game, hero)).toEqual([])
  expect((await hero.row()).corePass).toBe(false)
  expect(await coreRow(game, foreign.id)).toBeDefined()
  await hero.goto('/chowance')
  await expect(hero.page.getByText('Jeżeli kupisz Licencję na Chowańca')).toBeVisible()
})
