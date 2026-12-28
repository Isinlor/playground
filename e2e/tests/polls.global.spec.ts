import { eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

/** Ankieta jest wspólna dla całego świata, dlatego te testy idą po kolei. */
async function openPoll(game: Game, options = ['Tak', 'Nie'], daysLeft = 3) {
  const { polls, pollOptions } = game.schema
  const question = `Czy budować most? ${crypto.randomUUID()}`
  const [poll] = await game.db.insert(polls).values({ question, daysLeft }).returning()
  await game.db
    .insert(pollOptions)
    .values(options.map((label, position) => ({ pollId: poll!.id, label, position })))
  return poll!
}
const unseen = async (game: Game, hero: Session) => {
  const { unvisited } = game.schema
  const rows = await game.db.select().from(unvisited).where(eq(unvisited.playerId, hero.id))
  return rows.map((row) => row.kind)
}
const pollRow = async (game: Game, id: number) => {
  const [row] = await game.db.select().from(game.schema.polls).where(eq(game.schema.polls.id, id))
  return row!
}

test('władca ogłasza ankietę, a gracze głosują', async ({ game }) => {
  const previous = await openPoll(game)
  const hero = await game.play()
  const ruler = await game.play({ roles: [1] })
  await ruler.goto('/ankiety')
  await ruler.page.getByRole('link', { name: 'Dodaj nową ankietę' }).click()
  const question = `Kto lepszy? ${ruler.id}`
  await ruler.page.getByLabel('Pytanie').fill(question)
  await ruler.page.getByLabel('Odpowiedzi').fill('Elfy')
  await ruler.act('Ogłoś ankietę', 'Podaj co najmniej dwie odpowiedzi')
  await ruler.page.getByLabel('Odpowiedzi').fill('Elfy\n\n Krasnoludy \nHobbici')
  await ruler.act('Ogłoś ankietę', 'Ankieta dodana')
  const residents = await game.db.$count(game.schema.players)
  expect(await pollRow(game, previous.id)).toMatchObject({ daysLeft: 3, members: residents })
  expect(await unseen(game, hero)).toContain('poll')

  const { logEntries, pollVotes } = game.schema
  const [summons] = await game.db.select().from(logEntries).where(eq(logEntries.playerId, hero.id))
  expect(summons!.body).toContain('Hala Zgromadzeń')

  await hero.goto('/ankiety')
  await expect(hero.page.getByText('Ankieta potrwa jeszcze 7 dni')).toBeVisible()
  await hero.act('Oddaj głos', /./)
  expect(await game.db.select().from(pollVotes).where(eq(pollVotes.playerId, hero.id))).toHaveLength(0)
  await hero.page.getByRole('radio', { name: 'Krasnoludy' }).check()
  await hero.act('Oddaj głos', 'Dziękujemy za oddanie głosu')
  const results = hero.page.getByRole('list', { name: `Wyniki: ${question}` })
  await expect(results.getByRole('listitem').filter({ hasText: 'Krasnoludy' })).toContainText(
    '(Twój głos)1 głos (100%)',
  )
  await expect(hero.page.getByRole('button', { name: 'Oddaj głos' })).toHaveCount(0)
  expect(await unseen(game, hero)).not.toContain('poll')
})

test('nie da się zagłosować dwa razy ani po zakończeniu', async ({ game }) => {
  const poll = await openPoll(game)
  const { pollOptions, polls, pollVotes } = game.schema
  const [yes] = await game.db.select().from(pollOptions).where(eq(pollOptions.pollId, poll.id))
  const hero = await game.play({ gender: 'female' })
  await hero.goto('/ankiety')
  await hero.page.getByRole('radio', { name: 'Tak' }).check()
  // Drugie okno przeglądarki oddało już głos.
  await game.db.insert(pollVotes).values({ pollId: poll.id, optionId: yes!.id, playerId: hero.id })
  await hero.act('Oddaj głos', 'Już głosowałaś w tej ankiecie')

  const late = await game.play()
  await late.goto('/ankiety')
  await late.page.getByRole('radio', { name: 'Nie' }).check()
  await game.db.update(polls).set({ daysLeft: 0 }).where(eq(polls.id, poll.id))
  await late.act('Oddaj głos', 'Głosowanie już się zakończyło')
  await expect(late.page.getByText('Ankieta zakończona')).toBeVisible()
})

test('władca poprawia ankietę i wznawia zakończone głosowanie', async ({ game }) => {
  const poll = await openPoll(game, ['Tak', 'Nei'], 0)
  const ruler = await game.play({ roles: [1] })
  const hero = await game.play()
  await ruler.goto('/ankiety')
  await ruler.page.getByRole('link', { name: 'Edytuj ankietę' }).click()
  await ruler.page.getByLabel('Odpowiedź 2').fill('Nie')
  await ruler.page.getByLabel('Ile dni jeszcze potrwa').fill('0')
  await ruler.act('Zapisz', 'Ankieta musi potrwać co najmniej dzień')
  await ruler.page.getByLabel('Ile dni jeszcze potrwa').fill('5')
  await ruler.act('Zapisz', 'Ankieta została zmieniona!')
  expect(await pollRow(game, poll.id)).toMatchObject({ daysLeft: 5, members: null })
  expect(await unseen(game, hero)).toContain('poll')

  await ruler.goto('/ankiety/edycja')
  await expect(ruler.page.getByLabel('Odpowiedź 2')).toHaveValue('Nie')
  await openPoll(game)
  await ruler.act('Zapisz', 'Można zmieniać tylko najnowszą ankietę')

  await hero.goto('/ankiety/edycja')
  await expect(hero.page.getByLabel('Pytanie')).toBeVisible()
  await hero.act('Zapisz', 'Nie masz uprawnień')
})

test('ostatnie ankiety i komentarze', async ({ game }) => {
  const poll = await openPoll(game)
  const hero = await game.play()
  await hero.goto('/ankiety/ostatnie')
  const card = hero.page.getByRole('listitem').filter({ hasText: poll.question }).first()
  await card.getByRole('link', { name: 'Komentarze (0)' }).click()
  await hero.page.getByRole('textbox', { name: 'Twój komentarz' }).fill('Most to podstawa.')
  await hero.act('Dodaj komentarz', 'Komentarz dodany!')
  await hero.goto('/ankiety')
  await expect(hero.page.getByRole('link', { name: 'Komentarze (1)' })).toBeVisible()
  await hero.goto('/ankiety/999999')
  await expect(hero.page.getByRole('alert')).toContainText('Nie ma takiej ankiety')
})

test('ankieta kończy się po ostatnim dniu i zapisuje rekord frekwencji', async ({ game }) => {
  const poll = await openPoll(game, ['Tak', 'Nie'], 2)
  const { pollOptions, players, pollVotes } = game.schema
  await game.setSetting('pollTurnoutRecord', { percent: 0, at: null as unknown as string })
  const hero = await game.play()
  const [yes] = await game.db.select().from(pollOptions).where(eq(pollOptions.pollId, poll.id))
  await game.db.insert(pollVotes).values({ pollId: poll.id, optionId: yes!.id, playerId: hero.id })

  await game.reset('main')
  expect(await pollRow(game, poll.id)).toMatchObject({ daysLeft: 1, members: null })
  await game.reset('main')
  const closed = await pollRow(game, poll.id)
  expect(closed.daysLeft).toBe(0)
  expect(closed.members).toBe((await game.db.select().from(players)).length)
  const record = await game.getSetting('pollTurnoutRecord')
  expect(record.percent).toBeCloseTo(100 / closed.members!, 1)
  expect(await unseen(game, hero)).not.toContain('poll')

  await hero.goto('/ankiety')
  await expect(hero.page.getByText('Ankieta zakończona')).toBeVisible()
  await expect(hero.page.getByText('Najwyższa frekwencja')).toContainText('% dnia')
})
