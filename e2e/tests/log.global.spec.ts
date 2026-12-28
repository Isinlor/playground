import { eq, sql } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

const { addLog } = await import('@orodlin/server/core/log')

test('dzienny reset usuwa stare wpisy, a wywiadowcze już po trzech dniach', async ({ game }) => {
  const { logEntries } = game.schema
  const hero = await game.createPlayer()
  const age = { Świeży: 1, Stary: 22, Zapisany: 22, Wywiad: 4, 'Nowy wywiad': 2 }
  for (const body of Object.keys(age)) {
    await addLog(game.db, hero.id, body, body.toLowerCase().includes('wywiad') ? 'espionage' : 'other')
  }
  for (const [body, days] of Object.entries(age)) {
    await game.db
      .update(logEntries)
      .set({ createdAt: sql`now() - make_interval(days => ${days})`, saved: body === 'Zapisany' })
      .where(sql`${logEntries.playerId} = ${hero.id} and ${logEntries.body} = ${body}`)
  }
  await game.reset('main')
  const left = await game.db.select().from(logEntries).where(eq(logEntries.playerId, hero.id))
  expect(left.map((entry) => entry.body).sort()).toEqual(['Nowy wywiad', 'Zapisany', 'Świeży'].sort())
})
