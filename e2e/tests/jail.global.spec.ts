import { expect, test } from '../support/fixtures.ts'
import { lockUp, sentenceOf } from '../support/rogue.ts'

test('pusty loch', async ({ game }) => {
  const hero = await game.play()
  const { jailSentences } = game.schema
  await game.db.delete(jailSentences)
  await hero.goto('/lochy')
  await expect(hero.section('Skazańcy')).toContainText('Nie ma więźniów w lochach!')
})

test('reset skraca wyrok, leczy ćwierć zdrowia, a łotrzykowi dodaje trochę energii', async ({ game }) => {
  const rogue = await game.play({ class: 'rogue', hp: 0, maxHp: 102, energy: 1, maxEnergy: 10 })
  await lockUp(game, rogue, { duration: 2 })
  const debtor = await game.play({
    hp: 90,
    maxHp: 100,
    energy: 1,
    maxEnergy: 10,
    blessing: 'hp',
    blessingValue: 4,
  })
  await lockUp(game, debtor, { duration: 1, canEscape: false, arrestedAt: 'ardulith' })
  const greedy = await game.play({ class: 'rogue', energy: 770, maxEnergy: 10 })
  await lockUp(game, greedy, { duration: 5 })
  await rogue.goto('/lochy')
  await expect(rogue.section('Twój wyrok')).toContainText('1 dzień (2 resety)')

  await game.reset('small')
  expect(await rogue.row()).toMatchObject({ hp: 26, energy: 3, location: 'jail' })
  expect(await sentenceOf(game, rogue)).toMatchObject({ duration: 1, baseDuration: 4 })
  expect((await greedy.row()).energy).toBe(770)
  // Odsiedział swoje: wraca do miasta ze zdrowiem nie większym niż pełne razem z błogosławieństwem.
  expect(await debtor.row()).toMatchObject({ hp: 104, energy: 1, location: 'ardulith' })
  expect(await sentenceOf(game, debtor)).toBeUndefined()
  await rogue.page.reload()
  await expect(rogue.section('Twój wyrok')).toContainText('1 dzień (1 reset)')
})

test('główny reset w pełni leczy więźniów', async ({ game }) => {
  const hero = await game.play({ hp: 1, maxHp: 100 })
  await lockUp(game, hero, { duration: 12, canEscape: false })
  await game.reset('main')
  expect(await hero.row()).toMatchObject({ hp: 100, location: 'jail' })
  expect(await sentenceOf(game, hero)).toMatchObject({ duration: 11 })
})
