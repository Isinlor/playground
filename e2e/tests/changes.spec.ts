import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('budowniczy ogłasza, poprawia i usuwa wpis o zmianach', async ({ game }) => {
  const reader = await game.play()
  const builder = await game.play({ roles: [11] })
  const { changes, unvisited } = game.schema
  const place = `Kuźnia ${builder.id}`
  await builder.goto('/zmiany')
  await builder.page.getByLabel('Lokacja').fill(place)
  await builder.act('Dodaj wpis', /Zmiana/)

  await builder.page.getByRole('textbox', { name: 'Zmiana' }).fill('Miechy dmą teraz [i]ciszej[/i].')
  await builder.act('Dodaj wpis', 'Dodano informację o zmianach')
  const markers = () => game.db.select().from(unvisited).where(eq(unvisited.playerId, reader.id))
  expect((await markers()).map((marker) => marker.kind)).toContain('changes')

  await reader.goto('/zmiany')
  const card = reader.page.getByRole('listitem').filter({ hasText: place })
  await expect(card).toContainText('Miechy dmą teraz ciszej.')
  await expect(reader.page.getByRole('button', { name: 'Dodaj wpis' })).toHaveCount(0)
  await expect(async () => {
    expect((await markers()).map((marker) => marker.kind)).not.toContain('changes')
  }).toPass()

  const own = builder.page.getByRole('listitem').filter({ hasText: place })
  await own.getByRole('button', { name: 'Edytuj' }).click()
  await builder.page.getByRole('textbox', { name: 'Opis zmiany' }).fill('Miechy zamilkły.')
  await builder.act('Zapisz', 'został zmieniony pomyślnie')
  const [row] = await game.db.select().from(changes).where(eq(changes.place, place))
  expect(row!.body).toBe('Miechy zamilkły.')

  await builder.act('Usuń', 'został usunięty pomyślnie', { confirm: true, within: own })
  expect(await game.db.select().from(changes).where(eq(changes.place, place))).toHaveLength(0)
})
