import { expect, test } from '../support/fixtures.ts'

const { activeChatBan, banFromChat } = await import('@orodlin/server/modules/chat/service')

test('zakaz wypowiadania się wygasa z kolejnymi resetami', async ({ game }) => {
  const [hero, boss] = [await game.createPlayer(), await game.createPlayer({ roles: [4] })]
  await banFromChat(game.db, { playerId: hero.id, room: 'izba', resets: 2, reason: 'hałas', byId: boss.id })
  await game.reset('small')
  expect(await activeChatBan(game.db, hero.id, 'izba')).toMatchObject({ resets: 1 })
  expect(await activeChatBan(game.db, hero.id, 'piwnica')).toBeNull()
  await game.reset('small')
  expect(await activeChatBan(game.db, hero.id, 'izba')).toBeNull()
})

test('karczmarz opowiada o zdarzeniach świata', async ({ game }) => {
  const { worldEvents } = game.schema
  const hero = await game.play()
  await game.db
    .insert(worldEvents)
    .values({ name: 'eclipse', good: true, mainResets: 5 })
    .onConflictDoUpdate({ target: worldEvents.name, set: { mainResets: 5 } })
  await hero.goto('/tawerna')
  const field = hero.page.getByRole('textbox', { name: 'Wiadomość', exact: true })
  await field.fill('Karczmarzu, jakieś wieści?')
  await field.press('Enter')
  const talk = hero.page.getByRole('log', { name: 'Rozmowa' })
  await expect(talk.getByText('Zaćmienie. Złodziejom w to graj.').last()).toBeVisible()
  await game.db.delete(worldEvents)
})
