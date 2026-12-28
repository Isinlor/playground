import { and, eq } from 'drizzle-orm'
import { expect, type Session, test } from '../support/fixtures.ts'
import { foundClan, freezeQuery } from '../support/tribes.ts'

test('karczma klanowa: rozmowa i porządki rangi z uprawnieniem', async ({ game }) => {
  const clan = await foundClan(game)
  const { leader } = clan
  const keeper = await clan.join({}, { chatManage: 'use' })
  await leader.goto('/moj-klan/karczma')
  await expect(leader.page.getByText('Twój klan nie wybudował jeszcze karczmy.')).toBeVisible()
  await clan.build('tribechat')
  await leader.page.reload()
  await keeper.goto('/moj-klan')
  await keeper.page.getByRole('link', { name: 'Karczma klanowa' }).click()
  const talk = (hero: Session) => hero.page.getByRole('log', { name: 'Rozmowa' }).getByRole('listitem')
  const say = async (hero: Session, text: string) => {
    const field = hero.page.getByRole('textbox', { name: 'Wiadomość', exact: true })
    await field.fill(text)
    await field.press('Enter')
  }
  await expect(leader.page.getByRole('list', { name: 'Obecni' })).toContainText(keeper.name)
  await say(leader, 'Piwa dla wszystkich!')
  await expect(talk(keeper)).toContainText('Piwa dla wszystkich!')
  await say(keeper, '!clear')
  await expect(talk(leader)).toContainText('Karczma wymieciona')

  const member = await clan.join()
  await member.goto('/moj-klan/karczma')
  await expect(talk(member)).toHaveCount(1)
  await say(member, '!clear')
  await expect(member.flash).toContainText('Nie masz uprawnień do używania tej komendy')
})

test('forum: temat, odpowiedzi, cytowanie i nowe wpisy', async ({ game }) => {
  const clan = await foundClan(game)
  const author = await clan.join()
  const reader = await clan.join({ location: 'forest' })
  await author.goto('/moj-klan/forum')
  await expect(author.page.getByText('Nikt jeszcze nie założył żadnego tematu.')).toBeVisible()
  await expect(author.page.getByLabel('Przyklejony')).toHaveCount(0)
  await author.page.getByLabel('Temat', { exact: true }).fill('Plan wyprawy')
  await author.act('Dodaj temat', 'Treść')
  await author.page.getByLabel('Treść', { exact: true }).fill('Ruszamy [b]jutro[/b].')
  await author.act('Dodaj temat', 'Temat dodany.')
  await expect(author.page).toHaveURL(/\/moj-klan\/forum\/\d+$/)
  await expect(author.page.getByRole('article', { name: 'Temat' })).toContainText('Ruszamy jutro.')

  // Na forum można pisać z dowolnego miejsca.
  await reader.goto('/moj-klan/forum')
  const row = reader.page.getByRole('row').filter({ hasText: 'Plan wyprawy' })
  await expect(row.getByText('nowe')).toBeVisible()
  await row.getByRole('link', { name: 'Plan wyprawy' }).click()
  await reader.page.getByRole('button', { name: 'Cytuj' }).click()
  const body = reader.page.getByLabel('Treść', { exact: true })
  await expect(body).toHaveValue('[quote]Ruszamy [b]jutro[/b].[/quote]\n')
  await body.pressSequentially('Idę z wami')
  await reader.act('Odpowiedz', 'Odpowiedź dodana.')
  await expect(reader.page.getByRole('article', { name: 'Odpowiedź 1' })).toContainText('Idę z wami')
  await body.fill('')
  await reader.act('Odpowiedz', 'Treść')
  const { tribeTopicReads } = game.schema
  await expect
    .poll(
      async () =>
        (await game.db.select().from(tribeTopicReads).where(eq(tribeTopicReads.playerId, reader.id))).length,
    )
    .toBe(1)
  await reader.page.getByRole('link', { name: 'Wróć' }).click()
  await expect(row).toBeVisible()
  await expect(row.getByText('nowe')).toHaveCount(0)

  await author.goto('/moj-klan/forum')
  const unread = author.page.getByRole('row').filter({ hasText: 'Plan wyprawy' })
  await expect(unread.getByText('nowe')).toBeVisible()
  const search = async (word: string) => {
    await author.page.getByLabel('Szukane słowo').fill(word)
    await author.page.getByRole('button', { name: 'Szukaj' }).click()
  }
  await search('smok')
  await expect(author.page.getByText('Nie ma takiego słowa na tym forum!')).toBeVisible()
  await search('IDĘ Z')
  await expect(author.page.getByText('Oto lista tematów, w których znajduje się szukane słowo')).toBeVisible()
  await expect(unread).toBeVisible()
})

test('forum: moderowanie', async ({ game }) => {
  const clan = await foundClan(game)
  const { leader } = clan
  const { tribeTopics, tribeReplies } = game.schema
  await leader.goto('/moj-klan/forum')
  await leader.page.getByLabel('Temat', { exact: true }).fill('Regulamin')
  await leader.page.getByLabel('Treść', { exact: true }).fill('Nie śpimy na warcie.')
  await leader.page.getByLabel('Przyklejony').check()
  await leader.act('Dodaj temat', 'Temat dodany.')
  const topics = () => game.db.select().from(tribeTopics).where(eq(tribeTopics.tribeId, clan.id))
  const [topic] = await topics()
  expect(topic).toMatchObject({ sticky: true, authorId: leader.id })
  await leader.act('Odklej', 'Odkleiłeś temat.')
  expect((await topics())[0]!.sticky).toBe(false)
  await leader.act('Przyklej', 'Przykleiłeś temat.')
  await game.db.insert(tribeReplies).values([
    { topicId: topic!.id, authorId: leader.id, body: 'Zbędny wpis' },
    { topicId: topic!.id, authorId: null, body: 'Wpis po zmarłym' },
  ])

  // Zwykły klanowicz niczego nie skasuje.
  const member = await clan.join()
  await member.goto(`/moj-klan/forum/${topic!.id}`)
  await expect(member.page.getByRole('article', { name: 'Odpowiedź 2' })).toBeVisible()
  await expect(member.page.getByRole('button', { name: /Skasuj/ })).toHaveCount(0)

  await leader.page.reload()
  const reply = leader.page.getByRole('article', { name: 'Odpowiedź 1' })
  await expect(reply).toContainText('Zbędny wpis')
  await leader.act('Skasuj', 'Post wykasowany.', { within: reply, confirm: true })
  const unfreeze = await freezeQuery(leader, 'tribes.forum.topic')
  await expect(reply).toContainText('Wpis po zmarłym')
  await game.db
    .delete(tribeReplies)
    .where(and(eq(tribeReplies.topicId, topic!.id), eq(tribeReplies.body, 'Wpis po zmarłym')))
  await leader.act('Skasuj', 'Nie ma takiego wpisu.', { within: reply, confirm: true })
  await unfreeze()
  await leader.act('Skasuj temat', 'Temat wykasowany.', { confirm: true })
  await expect(leader.page).toHaveURL('/moj-klan/forum')
  expect(await topics()).toHaveLength(0)

  await member.page.reload()
  await expect(member.page.getByRole('main').getByRole('alert')).toContainText('Nie ma takiego tematu')
})
