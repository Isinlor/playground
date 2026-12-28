import { expect, type Session, test } from '../support/fixtures.ts'

const { activeChatBan, banFromChat, clearChat } = await import('@orodlin/server/modules/chat/service')
const KEEPER = 4
const JUDGE = 8

/** Pisze w izbie i czeka na ostatnią odpowiedź. */
async function ask(hero: Session, text: string, answer: string) {
  const field = hero.page.getByRole('textbox', { name: 'Wiadomość', exact: true })
  await field.fill(text)
  await field.press('Enter')
  await expect(hero.page.getByRole('log', { name: 'Rozmowa' }).getByRole('listitem').last()).toContainText(
    answer,
  )
}

test('zakaz wypowiadania się wygasa z kolejnymi resetami', async ({ game }) => {
  const [hero, boss] = [await game.createPlayer(), await game.createPlayer({ roles: [KEEPER] })]
  await banFromChat(game.db, { playerId: hero.id, room: 'izba', resets: 2, reason: 'hałas', byId: boss.id })
  await game.reset('small')
  expect(await activeChatBan(game.db, hero.id, 'izba')).toMatchObject({ resets: 1 })
  expect(await activeChatBan(game.db, hero.id, 'piwnica')).toBeNull()
  await game.reset('small')
  expect(await activeChatBan(game.db, hero.id, 'izba')).toBeNull()
})

test('karczmarz przyjmuje zamówienia w izbie', async ({ game }) => {
  const [hero, friend] = [await game.play(), await game.createPlayer()]
  await clearChat(game.db, 'izba')
  await hero.goto('/tawerna')
  await hero.page.getByText('Komendy').click()
  await expect(hero.page.getByText('Karczmarzu piwo dla ID')).toBeVisible()
  await ask(
    hero,
    `Karczmarzu piwo dla ${friend.id}`,
    `Karczmarz: Proszę, ${friend.name}, oto piwo od: ${hero.name}.`,
  )
  await ask(hero, 'Karczmarzu miód dla 999999999', `Proszę, ${hero.name}, oto miód od: ${hero.name}.`)
  await ask(hero, 'Karczmarzu piwo dla wszystkich!', `Uwaga! ${hero.name} stawia wszystkim piwo!`)
  await ask(hero, 'Karczmarzu o której jest reset nr 1', 'Resety są codziennie o godzinach: 0, 8, 10')
  await ask(hero, 'Karczmarzu jakieś wieści z 1', 'Nic ciekawego się nie wydarzyło ostatnio')
  await hero.roll(0)
  await ask(hero, 'Karczmarzu potrzebuję piw 3', 'Dlaczego potrzebujesz piw 3?')
  await hero.roll(1)
  await ask(hero, 'Karczmarzu, piwo dla 1', 'Coś chciałeś?')
  // Zaczepki, które nie są zamówieniem, karczmarz puszcza mimo uszu.
  await ask(hero, 'Karczmarzu witaj', `${hero.name}: Karczmarzu witaj`)
  await ask(hero, 'Zamawiam u karczmarzu 5', `${hero.name}: Zamawiam u karczmarzu 5`)
})

test('gdy na sali siedzi sędzia, Barnaba odsyła do niego', async ({ game }) => {
  const hero = await game.play()
  const judge = await game.play({ roles: [JUDGE] })
  await clearChat(game.db, 'izba')
  await judge.goto('/tawerna')
  await hero.goto('/tawerna')
  await expect(hero.page.getByRole('list', { name: 'Obecni' })).toContainText(judge.name)
  await ask(
    hero,
    'Hej, karczmarzu, daj piwo',
    `Barnaba: Karczmarza nie ma, teraz ${judge.name} tutaj rządzi.`,
  )
})

test('zakaz w tawernie ucisza także karczmarza', async ({ game }) => {
  const keeper = await game.play({ roles: [KEEPER] })
  await banFromChat(game.db, {
    playerId: keeper.id,
    room: 'izba',
    resets: 2,
    reason: 'hałas',
    byId: keeper.id,
  })
  await keeper.goto('/tawerna')
  await expect(keeper.page.getByText('Nie możesz tutaj pisać jeszcze przez 2 resetów')).toBeVisible()
})
