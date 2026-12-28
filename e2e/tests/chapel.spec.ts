import { eq, or } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'

/** Bez tej roli do kaplicy nie wejdzie nawet kapłan. */
const CITIZEN = 3
const INNKEEPER = 13
const PRIEST = 17
/** Kaplica jest jedna i odbywa się w niej jedna ceremonia, więc testy idą po kolei. */
test.describe.configure({ mode: 'default' })

async function couple(game: Game, status: { confirmed?: boolean; married?: boolean } = {}) {
  const groom = await game.play({ roles: [CITIZEN] })
  const bride = await game.play({ roles: [CITIZEN], gender: 'female' })
  const [marriage] = await game.db
    .insert(game.schema.marriages)
    .values({
      proposerId: groom.id,
      partnerId: bride.id,
      confirmedAt: status.confirmed === false ? null : new Date(),
      marriedAt: status.married ? new Date() : null,
    })
    .returning()
  return { groom, bride, marriage: marriage! }
}
const marriageOf = async (game: Game, playerId: number) => {
  const { marriages } = game.schema
  const [row] = await game.db
    .select()
    .from(marriages)
    .where(or(eq(marriages.proposerId, playerId), eq(marriages.partnerId, playerId)))
  return row
}
async function logOf(game: Game, playerId: number): Promise<string> {
  const { logEntries } = game.schema
  const rows = await game.db.select().from(logEntries).where(eq(logEntries.playerId, playerId))
  return rows.map((row) => row.body).join('\n')
}
/** Każda z tych osób ma na koncie jedno zerwanie. */
async function expectBroken(game: Game, ...playerIds: number[]) {
  const { brokenEngagements } = game.schema
  for (const id of playerIds) {
    const [row] = await game.db.select().from(brokenEngagements).where(eq(brokenEngagements.playerId, id))
    expect(row!.count).toBe(1)
  }
}

test('oświadczyny, przyjęcie i zerwanie narzeczeństwa', async ({ game }) => {
  const groom = await game.play({ roles: [CITIZEN] })
  const bride = await game.play({ roles: [CITIZEN], gender: 'female' })
  const priest = await game.createPlayer({ roles: [CITIZEN, PRIEST] })
  await groom.goto('/kaplica')
  await groom.page.getByRole('link', { name: 'Zgłoś ślub' }).click()
  await groom.act('Wyślij', 'Wskaż gracza', { confirm: true })
  await groom.pickPlayer('Wybranka lub wybranek serca', bride)
  await groom.act('Wyślij', 'Twoje zgłoszenie zostało dodane', { confirm: true })

  await bride.goto('/kaplica')
  await expect(bride.section('Czekają na Twoją odpowiedź')).toContainText(`${groom.name} prosi Cię o rękę`)
  await bride.act('Przyjmij oświadczyny', 'Wasze narzeczeństwo zostało oficjalnie potwierdzone', {
    confirm: true,
  })
  await expect(bride.section('Twój związek')).toContainText('jest z Tobą po słowie')
  expect((await marriageOf(game, groom.id))!.confirmedAt).not.toBeNull()
  expect(await logOf(game, groom.id)).toContain('została twoją narzeczoną')
  expect(await logOf(game, bride.id)).toContain('został twoim narzeczonym')
  expect(await logOf(game, priest.id)).toContain('Nowa para zgłosiła się do ślubu')

  await bride.act('Anuluj oświadczyny', 'Odwołałaś swoje oświadczyny', { confirm: true })
  expect(await marriageOf(game, groom.id)).toBeUndefined()
  expect(await logOf(game, groom.id)).toContain('wycofała swoje oświadczyny')
  await expectBroken(game, groom.id, bride.id)
})

test('odwołane oświadczyny liczą się obojgu, nawet gdy druga osoba jeszcze nie odpowiedziała', async ({
  game,
}) => {
  const { groom, bride } = await couple(game, { confirmed: false })
  await groom.goto('/kaplica')
  await expect(groom.section('Twój związek')).toContainText('nie zostały jeszcze zaakceptowane')
  await groom.act('Anuluj oświadczyny', 'Odwołałeś swoje oświadczyny', { confirm: true })
  await expectBroken(game, groom.id, bride.id)
  expect(await logOf(game, bride.id)).not.toContain('wycofał swoje oświadczyny')
})

test('komu nie można się oświadczyć', async ({ game }) => {
  const { bride } = await couple(game)
  const man = await game.createPlayer()
  const single = await game.createPlayer({ gender: 'female' })
  const widow = await game.createPlayer({ gender: 'female' })
  await game.db.insert(game.schema.widowhoods).values({ playerId: widow.id, spouseName: 'Śp. Małżonek' })
  const hero = await game.play({ roles: [CITIZEN] })
  await hero.goto('/kaplica/zglos')
  const propose = async (player: { id: number; name: string }, refusal: string) => {
    await hero.pickPlayer('Wybranka lub wybranek serca', player)
    await hero.act('Wyślij', refusal, { confirm: true })
  }
  await propose(hero, 'Nie możesz oświadczyć się samemu sobie')
  await propose(man, 'Ten gracz jest tej samej płci co Ty!')
  await propose(bride, `${bride.name} planuje już ślub z kimś innym`)
  await propose(widow, `${widow.name} planuje już ślub z kimś innym`)
  await propose(single, 'Twoje zgłoszenie zostało dodane')
  await propose(single, 'ponieważ masz już żonę lub planujesz ślub')

  for (const roles of [[], [PRIEST]]) {
    const stranger = await game.play({ roles })
    await stranger.goto('/kaplica')
    await expect(stranger.page.getByRole('alert')).toContainText('Nie masz uprawnień')
  }
})

test('nie da się odwołać dwa razy ani po ślubie', async ({ game }) => {
  const { marriages } = game.schema
  const { groom, marriage } = await couple(game)
  await groom.goto('/kaplica')
  const button = groom.page.getByRole('button', { name: 'Anuluj oświadczyny' })
  await expect(button).toBeVisible()
  await game.db.update(marriages).set({ marriedAt: new Date() }).where(eq(marriages.id, marriage.id))
  await groom.act('Anuluj oświadczyny', 'Małżeństwa zawartego w kaplicy nie da się odwołać', {
    confirm: true,
  })
  await expect(groom.section('Twój związek')).toContainText('są małżeństwem od')
  await game.db.update(marriages).set({ marriedAt: null }).where(eq(marriages.id, marriage.id))
  await groom.page.reload()
  await expect(button).toBeVisible()
  await game.db.delete(marriages).where(eq(marriages.id, marriage.id))
  await groom.act('Anuluj oświadczyny', 'Nie masz czego odwoływać', { confirm: true })
})

test('kapłan ustala datę ślubu i odwołuje ślub', async ({ game }) => {
  const { groom, bride } = await couple(game)
  const priest = await game.play({ roles: [CITIZEN, PRIEST] })
  await priest.goto('/kaplica')
  await priest.page.getByRole('link', { name: 'Zarządzaj ślubami' }).click()
  const card = priest.page.getByRole('listitem', { name: `${groom.name} i ${bride.name}` })
  await priest.act('Ustal datę', 'Podaj datę i godzinę ślubu', { within: card })
  const year = new Date().getFullYear() + 1
  await card.getByLabel('Dzień i godzina ślubu').fill(`${year}-05-01T12:00`)
  await priest.act('Ustal datę', 'Data ślubu została ustalona', { within: card })
  await expect(priest.section('Śluby z ustaloną datą')).toContainText(groom.name)
  expect((await marriageOf(game, groom.id))!.weddingAt!.getFullYear()).toBe(year)
  expect(await logOf(game, bride.id)).toContain('Data twojego ślubu została ustalona')
  await groom.goto('/kaplica')
  await expect(groom.section('Przyszłe śluby')).toContainText(bride.name)

  await priest.act('Usuń', 'Wpis został pomyślnie usunięty', { within: card, confirm: true })
  expect(await marriageOf(game, groom.id)).toBeUndefined()
  expect(await logOf(game, groom.id)).toContain('Twój ślub został odwołany')
  await groom.goto('/kaplica/zarzadzaj')
  await expect(groom.page.getByRole('alert')).toContainText('Nie masz uprawnień')
})

test('ceremonia: rozmowa, zaproszenie, szept i ślub', async ({ game }) => {
  await game.setSetting('currentMarriage', null)
  const { groom, bride } = await couple(game)
  const guest = await game.play({ roles: [CITIZEN] })
  await guest.goto('/kaplica/ceremonia')
  await expect(guest.page.getByRole('alert')).toContainText('nie odbywa się żadna ceremonia')

  const priest = await game.play({ roles: [CITIZEN, PRIEST] })
  await priest.goto('/kaplica/zarzadzaj')
  await priest.act('Rozpocznij', 'Ceremonia rozpoczęta', {
    within: priest.page.getByRole('listitem', { name: `${groom.name} i ${bride.name}` }),
  })
  await expect(priest.page).toHaveURL(/\/kaplica\/ceremonia$/)

  await guest.goto('/kaplica')
  await guest.page.getByRole('link', { name: 'Wejdź do kaplicy' }).click()
  const inside = guest.section('Kaplica')
  await expect(inside).toContainText('nikt Cię do niej nie zaprosił')
  await expect(guest.section('Goście')).toContainText(guest.name)

  await priest.pickPlayer('Kogo zaprosić', guest)
  await priest.act('Zaproś do kaplicy', `Dostęp przyznany: ${guest.name}`)
  await guest.page.reload()
  await inside.getByLabel('Wypowiedź').fill('Niech żyją!')
  await guest.act('Powiedz', 'Wiadomość wysłana', { within: inside })
  await inside.getByLabel('Wypowiedź').fill('Masz obrączki?')
  await inside.getByLabel('Szepnij jednej osobie').check()
  await guest.act('Powiedz', 'Wskaż, komu szepczesz', { within: inside })
  await guest.pickPlayer('Komu szepczesz', groom, inside)
  await guest.act('Powiedz', 'Szepczesz na ucho', { within: inside })

  await groom.goto('/kaplica/ceremonia')
  const heard = groom.page.getByRole('list', { name: 'Rozmowa: Kaplica' })
  await expect(heard).toContainText('Masz obrączki?')
  await bride.goto('/kaplica/ceremonia')
  const partial = bride.page.getByRole('list', { name: 'Rozmowa: Kaplica' })
  await expect(partial).toContainText('Niech żyją!')
  await expect(partial).not.toContainText('Masz obrączki?')
  // Bez zaproszenia milczy nawet panna młoda.
  await expect(bride.section('Kaplica')).toContainText('nikt Cię do niej nie zaprosił')
  await priest.pickPlayer('Kogo zaprosić', bride)
  await priest.act('Zaproś do kaplicy', `Dostęp przyznany: ${bride.name}`)
  await bride.page.reload()
  await bride.section('Kaplica').getByLabel('Wypowiedź').fill('Tak!')
  await bride.act('Powiedz', 'Wiadomość wysłana', { within: bride.section('Kaplica') })

  // Zaproszenie odebrane, zanim gość zdążył się odezwać.
  await inside.getByLabel('Wypowiedź').fill('Jeszcze słówko')
  await inside.getByLabel('Szepnij jednej osobie').uncheck()
  await priest.act('Odbierz głos', 'Dostęp odebrany', {
    within: priest.page
      .getByRole('list', { name: 'Zaproszeni' })
      .getByRole('listitem')
      .filter({ hasText: guest.name }),
  })
  await guest.act('Powiedz', 'nikt Cię do niej nie zaprosił', { within: inside })

  await priest.act('Udziel ślubu', 'Związek małżeński został zawarty', { confirm: true })
  await expect(priest.page.getByRole('list', { name: 'Rozmowa: Przed kaplicą' })).toContainText(
    'są odtąd małżeństwem!',
  )
  await expect(priest.page.getByRole('button', { name: 'Udziel ślubu' })).toHaveCount(0)
  expect((await marriageOf(game, groom.id))!.marriedAt).not.toBeNull()
})

test('porządek przed kaplicą', async ({ game }) => {
  const { chapelBans, marriages } = game.schema
  const { marriage } = await couple(game)
  await game.setSetting('currentMarriage', marriage.id)
  const rowdy = await game.play({ roles: [CITIZEN] })
  await rowdy.goto('/kaplica/ceremonia')
  const outside = rowdy.section('Przed kaplicą')
  await outside.getByLabel('Wypowiedź').fill('Gorzko, kurwa, gorzko!')
  await rowdy.act('Powiedz', 'Wiadomość wysłana', { within: outside })
  await expect(outside).toContainText('Gorzko, [kwiatek], gorzko!')

  const keeper = await game.play({ roles: [CITIZEN, INNKEEPER] })
  await keeper.goto('/kaplica/ceremonia')
  await keeper.act('Wyrzuć', /Wskaż gracza|Powód/)
  await keeper.pickPlayer('Kogo wyrzucić', rowdy)
  await keeper.page.getByLabel('Na ile resetów').fill('2')
  await keeper.page.getByLabel('Powód').fill('krzyki')
  await keeper.act('Wyrzuć', `Wyrzucono sprzed kaplicy: ${rowdy.name}`)
  expect(await logOf(game, rowdy.id)).toContain('na 2 resety z przyczyny: krzyki')
  await outside.getByLabel('Wypowiedź').fill('Ale za co?')
  await rowdy.act('Powiedz', 'masz zakaz jeszcze przez 2 resety', { within: outside })
  await expect(outside.getByLabel('Wypowiedź')).toHaveCount(0)

  const banned = keeper.page.getByRole('listitem').filter({ hasText: `${rowdy.name} (resetów: 2)` })
  await keeper.act('Zdejmij zakaz', 'Zakaz został zdjęty', { within: banned })
  expect(await game.db.select().from(chapelBans).where(eq(chapelBans.playerId, rowdy.id))).toHaveLength(0)
  expect(await logOf(game, rowdy.id)).toContain('Możesz znów rozmawiać przed kaplicą')

  await keeper.act('Przemów', /Imię postaci|Wiadomość/)
  await keeper.page.getByLabel('Gdzie').selectOption('Przed kaplicą')
  await keeper.page.getByLabel('Imię postaci').fill('Dzwony')
  await keeper.page.getByLabel('Co mówi').fill('Bim, bam!')
  await keeper.act('Przemów', 'Wiadomość wysłana')
  const talk = keeper.page.getByRole('list', { name: 'Rozmowa: Przed kaplicą' })
  await expect(talk.getByRole('listitem').filter({ hasText: 'Dzwony' })).toContainText('Bim, bam!')
  await keeper.act('Uprzątnij', 'Kaplica została uprzątnięta', {
    within: keeper.section('Przed kaplicą'),
    confirm: true,
  })
  await expect(talk).not.toContainText('Bim, bam!')
  await expect(talk).toContainText('Inkwizytor')

  // Para jest już po ślubie, ale kapłan patrzy na nieodświeżoną stronę.
  const priest = await game.play({ roles: [CITIZEN, PRIEST] })
  await priest.goto('/kaplica/ceremonia')
  await priest.page.getByRole('button', { name: 'Udziel ślubu' }).click()
  await game.db.update(marriages).set({ marriedAt: new Date() }).where(eq(marriages.id, marriage.id))
  await priest.act('Potwierdź', 'Ta para jest już małżeństwem')
  await game.setSetting('currentMarriage', null)
})
