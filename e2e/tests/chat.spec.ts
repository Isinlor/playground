import { eq } from 'drizzle-orm'
import { expect, type Game, type Session, test, uniqueName } from '../support/fixtures.ts'

const { activeChatBan, banFromChat, chatArchive, chatBanList, clearChat, unbanFromChat } = await import(
  '@orodlin/server/modules/chat/service'
)

/**
 * Pokoje tawerny są wspólne dla całej krainy, a testy biegną równolegle. Dlatego
 * większość z nich zakłada klan z własną karczmą, do której nikt inny nie zajrzy.
 */
async function buildTribe(game: Game, owner: { id: number }, ...members: { id: number }[]): Promise<string> {
  const { tribeBuildings, tribeMembers, tribes } = game.schema
  const [tribe] = await game.db
    .insert(tribes)
    .values({ name: uniqueName('Klan'), ownerId: owner.id })
    .returning()
  await game.db
    .insert(tribeMembers)
    .values([owner, ...members].map(({ id }) => ({ playerId: id, tribeId: tribe!.id, active: true })))
  await game.db.insert(tribeBuildings).values({ tribeId: tribe!.id, type: 'tribechat', finished: true })
  return `klan-${tribe!.id}`
}
const talk = (hero: Session) => hero.page.getByRole('log', { name: 'Rozmowa' }).getByRole('listitem')
async function say(hero: Session, text: string) {
  const field = hero.page.getByRole('textbox', { name: 'Wiadomość', exact: true })
  await field.fill(text)
  await field.press('Enter')
}
/** Wysyła wiadomość i czeka, aż pojawi się w rozmowie. */
async function speak(hero: Session, text: string, shown: string | RegExp = text) {
  await say(hero, text)
  await expect(talk(hero).last()).toContainText(shown)
  await expect(hero.page.getByRole('textbox', { name: 'Wiadomość', exact: true })).toHaveValue('')
}

test('rozmowa na żywo i lista obecnych', async ({ game }) => {
  const [hero, friend] = [await game.play(), await game.play()]
  await buildTribe(game, hero, friend)
  await hero.goto('/tawerna/klan')
  await friend.goto('/tawerna')
  await friend.page.getByRole('link', { name: 'Karczma klanowa' }).click()
  const present = hero.page.getByRole('list', { name: 'Obecni' })
  await expect(present).toContainText(friend.name)
  await expect(hero.page.getByTestId('chat-players')).toHaveText('2')

  await speak(hero, 'Witajcie [b]wszyscy[/b]! *kłania się*', 'Witajcie wszyscy! *kłania się*')
  await expect(talk(friend).last()).toContainText('Witajcie wszyscy!')
  await expect(talk(friend).last().locator('.gesture')).toHaveText('*kłania się*')
  await expect(friend.page.getByTestId('chat-messages')).toHaveText('1')

  await speak(friend, 'Spójrz: https://example.test/mapa', 'Spójrz')
  await expect(talk(hero).last().getByRole('link', { name: 'https://example.test/mapa' })).toBeVisible()

  await speak(friend, 'Kto stawia? :D', 'Kto stawia?')
  const smile = talk(hero).last().getByRole('img', { name: ':D' })
  await expect(smile).toBeVisible()
  expect(await smile.evaluate((image: HTMLImageElement) => image.naturalWidth)).toBeGreaterThan(0)

  await friend.goto('/miasto')
  await expect(present).not.toContainText(friend.name)
})

test('wulgaryzmy znikają, a puste wiadomości są odrzucane', async ({ game }) => {
  const hero = await game.play()
  await buildTribe(game, hero)
  await hero.goto('/tawerna/klan')
  await speak(hero, 'Ta kurwa[b][/b]cja jest nudna', 'Ta [kwiatek] jest nudna')
  await say(hero, '   ')
  await expect(hero.flash).toContainText('Wiadomość: to pole nie może być puste')
})

test('szepty widzą tylko rozmówcy', async ({ game }) => {
  const [hero, lady] = [await game.play(), await game.play({ gender: 'female' })]
  const witness = await game.play()
  await buildTribe(game, hero, lady, witness)
  for (const player of [hero, lady, witness]) await player.goto('/tawerna/klan')
  await hero.page.getByRole('button', { name: `Prywatna wiadomość do: ${lady.name}` }).click()
  await expect(hero.page.getByRole('textbox', { name: 'Wiadomość', exact: true })).toBeFocused()
  await hero.page
    .getByRole('textbox', { name: 'Wiadomość', exact: true })
    .pressSequentially('Spotkajmy się o świcie')
  await hero.page.keyboard.press('Enter')
  await expect(talk(hero).last()).toContainText(`Powiedziałeś do ${lady.name}: Spotkajmy się o świcie`)
  await expect(talk(lady).last()).toContainText(`${hero.name} powiedział do Ciebie: Spotkajmy się o świcie`)
  await say(lady, `!w ${hero.id} Będę`)
  await expect(talk(lady).last()).toContainText(`Powiedziałaś do ${hero.name}: Będę`)
  await expect(talk(hero).last()).toContainText(`${lady.name} powiedziała do Ciebie: Będę`)
  await speak(hero, 'Głośno i wyraźnie')
  await expect(talk(witness)).toHaveCount(1)

  await say(hero, '!w 999999999 Jest tam kto?')
  await expect(hero.flash).toContainText('Użytkownik o podanym ID nie istnieje')
  await say(hero, '!tańcz')
  await expect(hero.flash).toContainText('Taka komenda nie istnieje')
})

test('komendy właściciela karczmy: wyrzucanie, cudzy głos i sprzątanie', async ({ game }) => {
  const [owner, guest] = [await game.play(), await game.play()]
  const room = await buildTribe(game, owner, guest)
  await owner.goto('/tawerna/klan')
  await guest.goto('/tawerna/klan')
  await say(guest, '!clear')
  await expect(guest.flash).toContainText('Nie masz uprawnień do używania tej komendy')

  await speak(owner, '!bot Tajemniczy Mam dla was zadanie', 'Tajemniczy: Mam dla was zadanie')
  await say(owner, `!ban ${owner.id} 3 test`)
  await expect(owner.flash).toContainText('Nie możesz wyrzucić samego siebie')
  await say(owner, `!ban ${guest.id} 0 test`)
  await expect(owner.flash).toContainText('Zakaz może trwać od 1 do')
  await speak(
    owner,
    `!ban ${guest.id} 3 bójka`,
    `Barnaba: Gracz ${guest.name} został wyrzucony z karczmy z powodu: bójka`,
  )
  expect(await activeChatBan(game.db, guest.id, room)).toMatchObject({ resets: 3, reason: 'bójka' })
  await expect(guest.page.getByTestId('unread-log')).toHaveText('1')
  await say(guest, 'Ale za co?')
  await expect(guest.flash).toContainText('jesteś zbanowany jeszcze przez 3 resetów')

  await say(owner, `!unban ${guest.id}`)
  await expect(owner.flash).toContainText(`Gracz o ID ${guest.id} został odbanowany`)
  await say(owner, `!unban ${guest.id}`)
  await expect(owner.flash).toContainText('Ten gracz nie ma zakazu')
  await speak(guest, 'Już będę grzeczny')
  await speak(owner, '!clear', 'Zocha: Karczma wymieciona, nie bałaganić mi tu!')
  await expect(talk(guest)).toHaveCount(1)
})

test('karczmarz odpowiada na zaczepki i zamówienia', async ({ game }) => {
  const [hero, friend] = [await game.play(), await game.createPlayer()]
  await buildTribe(game, hero)
  await hero.goto('/tawerna/klan')
  const ask = (text: string, answer: string | RegExp) => speak(hero, `Karczmarzu, ${text}`, answer)
  await ask(`piwo dla ${friend.id}`, `Karczmarz: Proszę, ${friend.name}, oto piwo od: ${hero.name}.`)
  await ask('miód dla 999999999', `Proszę, ${hero.name}, oto miód od: ${hero.name}.`)
  await ask('piwo dla wszystkich!', `Uwaga! ${hero.name} stawia wszystkim piwo!`)
  await ask('o której jest reset?', 'Resety są codziennie o godzinach: 0, 8, 10')
  await ask('jakieś wieści?', 'Nic ciekawego się nie wydarzyło ostatnio')
  await hero.roll(0)
  await ask('potrzebuję pomocy', 'Dlaczego potrzebujesz pomocy?')
  await hero.roll(1)
  await ask('co sądzisz o mnie?', 'Dlaczego pytasz mnie o Ciebie?')
  await hero.roll(2)
  await ask('witaj', 'A, znowu Ty.')
  await hero.roll(4)
  await ask('abrakadabra', 'Pytania są tendencyjne.')
})

test('gdy na sali jest prawdziwy karczmarz, Barnaba odsyła do niego', async ({ game }) => {
  const hero = await game.play()
  const boss = await game.play({ roles: [4] })
  await buildTribe(game, hero, boss)
  await hero.goto('/tawerna/klan')
  await expect(hero.page.getByTestId('chat-players')).toHaveText('1')
  await boss.goto('/tawerna/klan')
  await expect(hero.page.getByTestId('chat-players')).toHaveText('2')
  await speak(hero, 'Karczmarzu, daj piwo', `Barnaba: Karczmarza nie ma, teraz ${boss.name} tutaj rządzi.`)
})

test('obce karczmy klanowe są zamknięte', async ({ game }) => {
  const [owner, stranger] = [await game.createPlayer(), await game.play()]
  await buildTribe(game, owner)
  await stranger.goto('/tawerna/klan')
  await expect(stranger.page.getByText('Nie należysz do klanu, który zbudował własną karczmę')).toBeVisible()
  await expect(stranger.page.getByRole('link', { name: 'Karczma klanowa' })).toHaveCount(0)
})

test('izby tawerny i uprawnienia karczmarza', async ({ game }) => {
  const [hero, boss] = [await game.play(), await game.play({ roles: [4] })]
  await hero.goto('/tawerna')
  await expect(hero.page.getByRole('heading', { name: 'Tawerna u pirata' })).toBeVisible()
  await hero.page.getByRole('link', { name: 'Dom czarnych płaszczy' }).click()
  await expect(hero.page.getByText('Piwnica to obskurna')).toBeVisible()
  await expect(hero.page.getByRole('link', { name: 'Archiwum' })).toHaveCount(0)
  await expect(hero.page.getByRole('list', { name: 'Obecni' })).toContainText(hero.name)

  await boss.goto('/tawerna/piwnica')
  await expect(boss.page.getByRole('link', { name: 'Archiwum' })).toBeVisible()
  await say(boss, `!ban ${hero.id} 5 hałas`)
  await expect(hero.page.getByText('Nie możesz tutaj pisać jeszcze przez 5 resetów')).toBeVisible()
})

test('funkcje dla panelu karczmarza: zakaz ogólny, archiwum i sprzątanie', async ({ game }) => {
  const [hero, friend] = [await game.play(), await game.createPlayer()]
  const boss = await game.createPlayer({ roles: [4] })
  const room = await buildTribe(game, hero)
  await hero.goto('/tawerna/klan')
  await speak(hero, 'Słychać mnie?')
  await say(hero, `!w ${friend.id} Sekret`)
  await expect(talk(hero)).toHaveCount(2)
  const archive = await chatArchive(game.db, room)
  expect(archive).toMatchObject({
    pages: 1,
    messages: [
      { body: 'Sekret', recipient: { id: friend.id } },
      { body: 'Słychać mnie?', sender: { id: hero.id } },
    ],
  })

  await banFromChat(game.db, { playerId: friend.id, room: null, resets: 11, reason: 'spam', byId: boss.id })
  expect(await activeChatBan(game.db, friend.id, 'izba')).toMatchObject({ resets: 11 })
  const bans = await chatBanList(game.db)
  expect(bans.find((ban) => ban.player.id === friend.id)?.bannedBy?.id).toBe(boss.id)
  expect(await unbanFromChat(game.db, friend.id, boss.id)).toBe(true)
  expect(await unbanFromChat(game.db, friend.id, boss.id)).toBe(false)

  await clearChat(game.db, room)
  await expect(talk(hero)).toHaveCount(0)
  const { chatMessages } = game.schema
  const left = await game.db.select().from(chatMessages).where(eq(chatMessages.room, room))
  expect(left).toHaveLength(0)
})
