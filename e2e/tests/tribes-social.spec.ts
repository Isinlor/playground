import { and, eq } from 'drizzle-orm'
import { expect, type Session, test } from '../support/fixtures.ts'
import { foundClan, journalOf } from '../support/tribes.ts'

const messages = (session: Session) => session.page.getByRole('list', { name: 'Rozmowy' })
async function say(session: Session, text: string) {
  await session.page.getByLabel('Wiadomość', { exact: true }).fill(text)
  await session.page.getByRole('button', { name: 'Wyślij', exact: true }).click()
}

test('karczma: rozmowa na żywo', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['tribechat'] })
  const { leader } = clan
  const friend = await clan.join()
  await leader.goto('/moj-klan/karczma')
  await expect(messages(leader)).toContainText('W karczmie panuje cisza.')
  await friend.goto('/moj-klan/karczma')
  // Obie strony widzą się nawzajem i dostają wiadomości bez odświeżania.
  await expect(leader.page.getByText(/W karczmie siedzą \(2\)/)).toContainText(friend.name)
  await say(friend, 'Piwa dla [b]wszystkich[/b]!')
  await expect(messages(leader).getByRole('listitem')).toContainText('Piwa dla wszystkich!')
  await expect(messages(leader).getByRole('listitem')).toContainText(friend.name)
  await expect(friend.page.getByLabel('Wiadomość', { exact: true })).toHaveValue('')
  await say(leader, 'Na zdrowie')
  await expect(messages(friend).getByRole('listitem')).toHaveCount(2)
  await expect(friend.section('Dla karczmarza')).toBeHidden()
  await friend.act('Wyślij', 'Wiadomość: to pole nie może być puste')
})

test('karczma: obsługa, wyrzucanie i sprzątanie', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['tribechat'] })
  const { leader } = clan
  const rowdy = await clan.join()
  const keeper = await clan.enlist({}, { chatManage: 'use' })
  const outsider = await game.createPlayer()
  await rowdy.goto('/moj-klan/karczma')
  await leader.goto('/moj-klan/karczma')
  const announcement = leader.section('Powiedz jako obsługa')
  await announcement.getByLabel('Kto mówi').fill('Kucharka')
  await announcement.getByLabel('Co mówi').fill('Zupa gotowa')
  await announcement.getByRole('button', { name: 'Powiedz' }).click()
  await expect(messages(rowdy)).toContainText('Kucharka: Zupa gotowa')

  const form = leader.section('Wyrzuć z karczmy')
  await form.getByLabel('Na ile resetów').fill('3')
  await leader.pickPlayer('Kogo', outsider, form)
  await leader.act('Wyrzuć', 'Powód: to pole nie może być puste', { within: form })
  await form.getByLabel('Powód').fill('Rozbijanie kufli')
  await leader.act('Wyrzuć', 'Ten gracz nie jest w twoim klanie!', { within: form })
  await leader.pickPlayer('Kogo', keeper, form)
  await leader.act('Wyrzuć', 'Nie możesz wyrzucić z karczmy kogoś, kto jej pilnuje.', { within: form })
  await leader.pickPlayer('Kogo', rowdy, form)
  await leader.act('Wyrzuć', 'na 3 resety', { within: form })
  expect(await journalOf(game, rowdy.id)).toContain('Masz zakaz wchodzenia do karczmy klanowej na 3 resety')

  // Otwarte okno wyrzuconego: dopóki się nie odświeży, serwer i tak nie przyjmie wiadomości.
  await expect(rowdy.page.getByRole('main').getByRole('alert')).toContainText('Rozbijanie kufli')
  await expect(rowdy.page.getByLabel('Wiadomość', { exact: true })).toHaveCount(0)

  const bans = leader.page.getByRole('table', { name: 'Wyrzuceni z karczmy' })
  await expect(bans.getByRole('row').nth(1)).toContainText(rowdy.name)
  await leader.act('Odblokuj', 'Gracz może znów wchodzić do karczmy.', { within: bans })
  expect(await journalOf(game, rowdy.id)).toContain('odblokował ci możliwość wchodzenia')
  await rowdy.page.reload()
  await expect(rowdy.page.getByLabel('Wiadomość', { exact: true })).toBeVisible()
  const { tribeChatBans, tribeChatMessages } = game.schema
  // Zatrzymane odpowiedzi serwera zostawiają na ekranie stan sprzed wyroku.
  await rowdy.page.route(/tavern\.room/, () => {})
  await game.db
    .insert(tribeChatBans)
    .values({ tribeId: clan.id, playerId: rowdy.id, resetsLeft: 1, reason: 'Hałas' })
  await say(rowdy, 'Mam prawo mówić!')
  await expect(rowdy.flash).toContainText('zostałeś z niej wyrzucony na 1 reset.')

  await leader.page.reload()
  await expect(bans).toBeVisible()
  await leader.page.route(/tavern\.room/, () => {})
  await game.db.delete(tribeChatBans).where(eq(tribeChatBans.playerId, rowdy.id))
  await leader.act('Odblokuj', 'Ten gracz może swobodnie wchodzić do karczmy.', { within: bans })
  await leader.page.unroute(/tavern\.room/)
  await leader.page.reload()

  await leader.act('Posprzątaj karczmę', 'Karczma została posprzątana.', { confirm: true })
  await expect(messages(leader).getByRole('listitem')).toHaveCount(1)
  expect(
    await game.db.select().from(tribeChatMessages).where(eq(tribeChatMessages.tribeId, clan.id)),
  ).toHaveLength(1)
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
  await expect(reply).toContainText('Wpis po zmarłym')
  await game.db
    .delete(tribeReplies)
    .where(and(eq(tribeReplies.topicId, topic!.id), eq(tribeReplies.body, 'Wpis po zmarłym')))
  await leader.act('Skasuj', 'Nie ma takiego wpisu.', { within: reply, confirm: true })
  await leader.act('Skasuj temat', 'Temat wykasowany.', { confirm: true })
  await expect(leader.page).toHaveURL('/moj-klan/forum')
  expect(await topics()).toHaveLength(0)

  await member.page.reload()
  await expect(member.page.getByRole('main').getByRole('alert')).toContainText('Nie ma takiego tematu')
})
