import { expect, test } from '../support/fixtures.ts'

test('dojrzała lokata wraca do banku z odsetkami', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith', bank: 0 })
  const { bankDeposits } = game.schema
  await game.db.insert(bankDeposits).values([
    { playerId: hero.id, amount: 1000, interest: 10, resetsLeft: 1 },
    { playerId: hero.id, amount: 1000, interest: 10, resetsLeft: 5 },
  ])
  await game.reset('small')
  // Wynik inwestycji jest losowy: 500, 1000 albo 1100 sztuk złota.
  expect([500, 1000, 1100]).toContain((await hero.row()).bank)
  await hero.goto('/krasnoludzki-bank')
  const row = hero.page.getByRole('table', { name: 'Lokaty' }).getByRole('row').nth(1)
  await expect(row.getByRole('cell').nth(1)).toHaveText('4')
  await expect(hero.page.getByTestId('unread-log')).toHaveText('1')
})
