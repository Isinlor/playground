import { and, eq, getTableName, inArray, is, ne } from 'drizzle-orm'
import { PgTable } from 'drizzle-orm/pg-core'
import { expect, type Game, PASSWORD, type Session, test, uniqueName } from '../support/fixtures.ts'
import { actionsOf, RANK } from '../support/staff.ts'

const { testOutbox } = await import('@orodlin/server/core/mailer')
const { postMessage } = await import('@orodlin/server/modules/chat/service')
const { addValars } = await import('@orodlin/server/modules/pages/service')

const daysAgo = (days: number) => new Date(Date.now() - days * 24 * 3600_000)
const refusalFor = async (player: Session): Promise<string> => {
  const response = await player.page.request.get('/api/trpc/admin.start')
  return response.ok() ? '' : ((await response.json()) as { error: { message: string } }).error.message
}

/** Przerwany test nie może zostawić zamkniętej krainy następnym. */
test.afterEach(async ({ game }) => {
  await game.setSetting('closedByAdmin', null)
  await game.setSetting('closedByTech', null)
  await game.setSetting('registrationOpen', true)
})

test('władca zamyka i otwiera grę', async ({ game }) => {
  const viceroy = await game.play({ roles: [RANK.viceroy] })
  const player = await game.play()
  await viceroy.goto('/panel/swiat')
  const gate = viceroy.section('Zamknij/otwórz grę')
  await gate.getByLabel('Powód zamknięcia (opcjonalnie)').fill('Najazd orków')
  await viceroy.act('Zamknij grę', 'Gra została zamknięta.', { confirm: true })
  expect(await game.getSetting('closedByAdmin')).toBe('Najazd orków')
  await player.goto('/dziennik')
  await expect(player.page.getByText('Gra jest zamknięta: Najazd orków').first()).toBeVisible()
  await expect(gate).toContainText('Powód zamknięcia: Najazd orków')
  await viceroy.goto('/panel/administracja')
  await expect(
    viceroy.page.getByText('Gra jest zamknięta dla wszystkich oprócz grupy władców.'),
  ).toBeVisible()
  await viceroy.goto('/panel/swiat')
  await viceroy.act('Otwórz grę', 'Gra została otwarta.', { confirm: true })
  expect(await game.getSetting('closedByAdmin')).toBeNull()
  await player.goto('/dziennik')
  await expect(player.page.getByRole('heading', { name: 'Dziennik' })).toBeVisible()
  const again = await viceroy.page.request.post('/api/trpc/admin.world.setAdminGate', {
    data: { open: true, reason: '' },
  })
  expect(await again.text()).toContain('Gra jest już otwarta.')
})

test('budowniczy zamyka grę także przed władcami bez technicznych uprawnień', async ({ game }) => {
  const builder = await game.play({ roles: [RANK.builder] })
  const viceroy = await game.play({ roles: [RANK.viceroy] })
  await builder.goto('/panel/techniczny')
  await builder.act('Zamknij grę', 'Gra została zamknięta.', { confirm: true })
  expect(await refusalFor(viceroy)).toBe('Gra jest zamknięta: Nie podano')
  await expect(builder.page.getByText('Status gry: zamknięta')).toBeVisible()
  await builder.act('Otwórz grę', 'Gra została otwarta.', { confirm: true })
  await expect(builder.page.getByText('Status gry: otwarta')).toBeVisible()
  expect(await refusalFor(viceroy)).toBe('')
  expect((await actionsOf(game, builder)).map((entry) => entry.body)).toEqual([
    'Otwarcie gry zamkniętej dla wszystkich oprócz grupy budowniczych.',
    'Zamknięcie gry dla wszystkich oprócz grupy budowniczych. Powód: Nie podano',
  ])
})

test('blokada rejestracji i znaczniki meta', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const guest = await game.guest()
  await admin.goto('/panel/swiat')
  await admin.act('Zablokuj rejestrację', 'Podaj przyczynę zablokowania rejestracji.')
  await admin.page.getByLabel('Przyczyna zablokowania rejestracji').fill('Brak miejsc w karczmie.')
  await admin.act('Zablokuj rejestrację', 'Zablokowałeś rejestrację nowych graczy.')
  await guest.goto('/rejestracja')
  await expect(guest.getByText('Rejestracja jest wyłączona. Brak miejsc w karczmie.')).toBeVisible()
  await admin.act('Odblokuj rejestrację', 'Odblokowałeś rejestrację nowych graczy.')
  await guest.goto('/rejestracja')
  await expect(guest.getByRole('button', { name: 'Rejestracja' })).toBeVisible()

  await admin.page.getByLabel('Słowa kluczowe').fill('gra, "rpg" & smoki')
  await admin.page.getByLabel('Opis gry').fill('<b>Kraina</b> smoków')
  await admin.act('Zapisz znaczniki', 'Zaktualizowano znaczniki meta.')
  await guest.goto('/')
  await expect(guest.locator('meta[name="keywords"]')).toHaveAttribute('content', 'gra, "rpg" & smoki')
  await expect(guest.locator('meta[name="description"]')).toHaveAttribute('content', '<b>Kraina</b> smoków')
  await admin.page.getByLabel('Słowa kluczowe').fill('')
  await admin.page.getByLabel('Opis gry').fill('')
  await admin.act('Zapisz znaczniki', 'Zaktualizowano znaczniki meta.')
  await expect(async () => {
    expect(await (await guest.request.get('/')).text()).not.toContain('smoków')
  }).toPass()
})

test('wiadomość do rangi, do wszystkich i e-mail', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const [prince, citizen] = [await game.createPlayer({ roles: [RANK.prince] }), await game.createPlayer()]
  const { mailMessages, mailThreads, players, roles, playerRoles } = game.schema
  // List do wszystkich dociera także do kogoś, kto nie ma żadnej rangi.
  await game.db.delete(playerRoles).where(eq(playerRoles.playerId, citizen.id))
  const received = async (playerId: number, subject: string) =>
    (
      await game.db
        .select({ id: mailMessages.id })
        .from(mailMessages)
        .innerJoin(mailThreads, eq(mailThreads.id, mailMessages.threadId))
        .where(and(eq(mailMessages.recipientId, playerId), eq(mailThreads.subject, subject)))
    ).length
  await admin.goto('/panel/rozsylka')
  const letters = admin.section('Wiadomość w grze')
  const write = async (audience: RegExp, subject: string) => {
    const option = letters.getByLabel('Do', { exact: true }).locator('option', { hasText: audience })
    await letters.getByLabel('Do', { exact: true }).selectOption((await option.getAttribute('value'))!)
    await letters.getByLabel('Temat').fill(subject)
    await letters.getByRole('textbox', { name: 'Treść' }).fill('Zbiórka na rynku.')
    await admin.act('Wyślij wiadomość', /Wysłałeś wiadomość do \d+ gracz/, { confirm: true })
  }
  const [role] = await game.db.select().from(roles).where(eq(roles.id, RANK.prince))
  await write(new RegExp(`^${role!.pluralName} \\(`), `Narada ${admin.id}`)
  expect(await received(prince.id, `Narada ${admin.id}`)).toBe(1)
  expect(await received(citizen.id, `Narada ${admin.id}`)).toBe(0)
  await write(/^Wszyscy gracze/, `Święto ${admin.id}`)
  expect(await received(citizen.id, `Święto ${admin.id}`)).toBe(1)
  const everyone = await game.db.$count(players)
  expect((await actionsOf(game, admin))[0]!.body).toContain(`do ${everyone} graczy`)

  const email = admin.section('E-mail do wszystkich graczy')
  await email.getByLabel('Temat e-maila').fill('Wielki turniej')
  await email.getByLabel('Treść e-maila').fill('Przybywajcie!')
  await admin.act('Wyślij e-maile', `Maile są rozsyłane (adresatów: ${everyone}).`, { confirm: true })
  await expect(async () => {
    const [letter] = await game.mailTo(citizen.email)
    expect(letter).toMatchObject({ subject: `${citizen.name}! Wielki turniej` })
    expect(letter!.text).toContain('Przybywajcie!')
  }).toPass()

  // Honorową rangę można nadać wszystkim naraz.
  const honour = uniqueName('Świadek')
  const [created] = await game.db
    .insert(roles)
    .values({ maleName: honour, femaleName: honour, pluralName: honour, maleIcon: '', femaleIcon: '' })
    .returning()
  await admin.goto(`/panel/role/${created!.id}`)
  await admin.act('Nadaj wszystkim graczom', 'Pomyślnie dodano wszystkich graczy do grupy.', {
    confirm: true,
  })
  expect(await game.db.$count(playerRoles, eq(playerRoles.roleId, created!.id))).toBe(
    await game.db.$count(players),
  )
  await admin.act('Nadaj wszystkim graczom', 'Wszyscy gracze mają już tę rangę.', { confirm: true })
  await game.db.delete(roles).where(eq(roles.id, created!.id))
})

test('czyszczenie karczmy i dziennika władz', async ({ game }) => {
  const prince = await game.play({ roles: [RANK.prince] })
  const { chatMessages, staffActions } = game.schema
  const drinker = await game.createPlayer()
  for (const room of ['izba', 'piwnica', 'klan-1']) {
    await game.db.insert(chatMessages).values({ room, senderId: drinker.id, body: `Echo ${drinker.id}` })
  }
  await prince.goto('/panel/karczmarza')
  await prince.act('Wyczyść karczmę', 'Wyczyściłeś karczmę.', { confirm: true })
  const left = await game.db.select().from(chatMessages).where(eq(chatMessages.senderId, drinker.id))
  expect(left.map((message) => message.room)).toEqual(['klan-1'])
  await game.db.delete(chatMessages).where(eq(chatMessages.senderId, drinker.id))

  const admin = await game.play({ roles: [RANK.administrator] })
  await admin.goto('/panel/dzienniki')
  await admin.act('Wyczyść logi', /Logi wyczyszczone \(wpisów: \d+\)/, { confirm: true })
  const entries = await game.db.select().from(staffActions)
  expect(entries).toHaveLength(1)
  expect(entries[0]).toMatchObject({ actorId: admin.id })
})

test('kasowanie nieaktywnych i ostrzeżenia przed nim', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const { players } = game.schema
  const old = { age: 100, logins: 5 }
  const cases = {
    absent: await game.createPlayer({ ...old, lastSeenAt: daysAgo(23) }),
    unused: await game.createPlayer({ age: 4, lastSeenAt: null, logins: 0 }),
    active: await game.createPlayer({ ...old, lastSeenAt: daysAgo(2) }),
    newcomer: await game.createPlayer({ age: 3, lastSeenAt: null, logins: 0 }),
    official: await game.createPlayer({ ...old, lastSeenAt: daysAgo(50), roles: [RANK.prince] }),
    young: await game.createPlayer({ age: 21, lastSeenAt: daysAgo(30), logins: 5 }),
    frozen: await game.createPlayer({ ...old, lastSeenAt: daysAgo(14.5), frozenDays: 1 }),
    warned: await game.createPlayer({ ...old, lastSeenAt: daysAgo(14.5) }),
    lastCall: await game.createPlayer({ ...old, lastSeenAt: daysAgo(20.5) }),
  }
  await admin.goto('/panel/konta')
  const list = admin.section('Wykasuj nieaktywnych graczy')
  await expect(list.getByRole('listitem').filter({ hasText: cases.absent.name })).toBeVisible()
  await expect(list.getByRole('listitem').filter({ hasText: cases.unused.name })).toContainText(
    'nigdy się nie zalogował',
  )
  await admin.act('Skasuj nieaktywnych', /Skasowałeś \d+ nieaktywnych użytkowników, \d+ nigdy/, {
    confirm: true,
  })
  await expect(list).toContainText('Obecnie nie ma nieaktywnych graczy do usunięcia.')
  const remaining = await game.db
    .select({ id: players.id })
    .from(players)
    .where(
      inArray(
        players.id,
        Object.values(cases).map(({ id }) => id),
      ),
    )
    .orderBy(players.id)
  const { absent, unused, official, ...kept } = cases
  expect(remaining.map(({ id }) => id)).toEqual(Object.values(kept).map(({ id }) => id))

  const empty = await admin.page.request.post('/api/trpc/admin.accounts.removeInactive', { data: {} })
  expect(await empty.text()).toContain('Obecnie nie ma nieaktywnych graczy do usunięcia.')

  await game.reset('main')
  const letters = (email: string) => testOutbox.filter((letter) => letter.to === email)
  await expect(async () => expect(letters(cases.lastCall.email)).toHaveLength(1)).toPass()
  expect(letters(cases.lastCall.email)[0]!.text).toContain('wygaśnie w ciągu doby')
  expect(letters(cases.warned.email)[0]!.text).toContain('nie logowano się na nie od 14 dni')
  for (const { email } of [cases.active, cases.frozen, cases.newcomer]) expect(letters(email)).toEqual([])
  await game.db.delete(players).where(
    inArray(
      players.id,
      Object.values(kept).map(({ id }) => id),
    ),
  )
})

test('kraina nie zostanie bez administratora', async ({ game }) => {
  const { playerRoles } = game.schema
  const others = inArray(playerRoles.roleId, [RANK.administrator, RANK.chiefBuilder])
  const suspended = await game.db.delete(playerRoles).where(others).returning()
  const admin = await game.play({ roles: [RANK.administrator] })
  await admin.goto(`/panel/role/${RANK.administrator}`)
  const refusal = 'Kraina nie może zostać bez administratora.'
  await admin.page.getByLabel(`Zaznacz: ${admin.name}`).check()
  await admin.act('Odbierz zaznaczonym', refusal)
  await admin.act('Skasuj rangę', refusal, { confirm: true })
  await admin.section('Uprawnienia').getByLabel('Zaznacz: Zmienianie uprawnień rang').check()
  await admin.act('Nie precyzuj', refusal)
  await admin.act('Zabroń', refusal)
  const successor = await game.play({ roles: [RANK.administrator] })
  await successor.goto('/panel/konta')
  await successor.pickPlayer('Gracz', admin, successor.section('Skasuj użytkownika'))
  await successor.act('Skasuj', `Skasowałeś ID ${admin.id}.`, { confirm: true })
  await successor.goto(`/panel/role/${RANK.administrator}`)
  await successor.page.getByLabel(`Zaznacz: ${successor.name}`).check()
  await successor.act('Odbierz zaznaczonym', refusal)
  if (suspended.length) await game.db.insert(playerRoles).values(suspended)
})

/**
 * Tabele, które przechodzą do nowej ery. Każda inna ma być po niej pusta: moduł, który dokłada
 * tabelę z dorobkiem graczy, czyści ją w haku `newEra`.
 */
const LASTING = new Set([
  // Konta, rangi i to, co gracze napisali.
  ...['players', 'sessions', 'login_attempts', 'signup_alerts', 'bans', 'roles', 'role_permissions'],
  ...['player_roles', 'profile_sections', 'name_changes', 'reputation_entries', 'player_achievements'],
  ...['player_statistics', 'profile_visits', 'character_verifications', 'notes', 'comments', 'gossip'],
  ...['updates', 'changes', 'chronicle_entries', 'chronicle_proposals', 'world_event_log'],
  ...['library_series', 'library_texts', 'library_ratings', 'library_reads', 'newspaper_issues', 'articles'],
  ...['newspaper_visits', 'court_texts', 'court_statements', 'team_members', 'donators', 'famous_heroes'],
  ...['famous_tribes', 'valars'],
  // Świat gry.
  ...['settings', 'bad_words', 'item_catalog', 'potion_catalog', 'spells', 'monsters', 'core_species'],
  ...['craft_plans', 'ring_stock', 'quest_settings', 'world_events'],
  // Świeże na początku ery: surowce na start, ceny w magazynie, nowa loteria i wpis o nowej erze.
  ...['player_resources', 'warehouse_days', 'lotteries', 'staff_actions'],
])
const tablesOf = (game: Game) =>
  Object.values(game.schema as Record<string, unknown>).filter((table) => is(table, PgTable)) as PgTable[]

test('nowa era zeruje dorobek, a zostawia konta', async ({ game }) => {
  const { schema, db } = game
  const { players, items, bans, valars, tribes, outposts, lotteries, warehouseDays, playerResources } = schema
  const admin = await game.play({ roles: [RANK.administrator], level: 50, gold: 9_000 })
  const [era, day] = [await game.getSetting('era'), await game.getSetting('day')]
  const hero = await game.createPlayer({
    level: 40,
    gold: 123_456,
    age: 77,
    description: 'Pogromca smoków',
    resources: { coal: 500 },
    roles: [RANK.prince],
  })
  const outcast = await game.createPlayer()
  await db.insert(items).values({ ownerId: hero.id, type: 'weapon', name: 'Miecz', power: 5 } as never)
  await db.insert(tribes).values({ name: uniqueName('Klan'), tag: '[NE]', ownerId: hero.id })
  await db.insert(outposts).values({ playerId: hero.id, size: 9, gold: 4_000 })
  await db.transaction((tx) => addValars(tx, hero.id, 30))
  await postMessage(db, { room: 'izba', senderId: hero.id, body: 'Pamiętacie starą erę?' })
  const kept = `${uniqueName('zakaz').toLowerCase()}@example.test`
  await db.insert(bans).values([
    { kind: 'id', value: String(outcast.id) },
    { kind: 'email', value: kept },
  ])
  await game.setSetting('heroId', hero.id)
  // Kawałki mapy, których nikt nie znalazł, czekają na poszukiwaczy w nowej erze.
  await game.setSetting('maps', 42)

  await admin.goto('/panel/swiat')
  const section = admin.section('Nowa era')
  await expect(section).toContainText('Najpierw zamknij grę')
  const early = await admin.page.request.post('/api/trpc/admin.world.newEra', {
    data: { phrase: 'NOWA ERA' },
  })
  expect(await early.text()).toContain('Najpierw zamknij grę, żeby nikt nie grał w trakcie zmiany ery.')
  await admin.act('Zamknij grę', 'Gra została zamknięta.', { confirm: true })
  await section.getByLabel('Przepisz słowa: NOWA ERA').fill('nowa')
  await admin.act('Rozpocznij nową erę', /.+/, { confirm: true })
  expect(await game.getSetting('era')).toBe(era)
  await section.getByLabel('Przepisz słowa: NOWA ERA').fill('NOWA ERA')
  await admin.act('Rozpocznij nową erę', `Rozpoczęła się era ${era + 1}.`, { confirm: true })
  await expect(admin.page).toHaveURL('/panel/administracja')

  for (const table of tablesOf(game)) {
    const name = getTableName(table)
    if (!LASTING.has(name)) expect(await db.$count(table), `Nowa era ma opróżnić tabelę ${name}`).toBe(0)
  }
  expect([await game.getSetting('era'), await game.getSetting('day')]).toEqual([era + 1, 1])
  expect(await game.getSetting('heroId')).toBeNull()
  expect(await game.getSetting('maps')).toBe(42)
  const row = async (id: number) => (await db.select().from(players).where(eq(players.id, id)))[0]
  expect(await row(hero.id)).toMatchObject({
    name: hero.name,
    email: hero.email,
    age: 77,
    description: 'Pogromca smoków',
    level: 1,
    gold: 0,
    bank: 10_000,
    race: null,
  })
  expect(await row(outcast.id)).toBeUndefined()
  const leftBans = await db.select().from(bans)
  expect(leftBans.map((ban) => ban.value)).toContain(kept)
  expect(leftBans.filter((ban) => ban.kind !== 'email')).toEqual([])
  const [stars] = await db.select().from(valars).where(eq(valars.playerId, hero.id))
  expect(stars).toMatchObject({ balance: 0, era: 0, ever: 30 })
  const wealth = await db.select().from(playerResources).where(eq(playerResources.playerId, hero.id))
  expect(Object.fromEntries(wealth.map(({ resource, amount }) => [resource, amount]))).toEqual({
    mithril: 50,
    pine: 50,
  })
  expect(await db.$count(lotteries)).toBe(1)
  expect(await db.$count(warehouseDays, ne(warehouseDays.day, 1))).toBe(0)

  // Gracz loguje się tym samym hasłem i tworzy postać od nowa.
  await game.setSetting('closedByAdmin', null)
  await game.setSetting('era', era)
  await game.setSetting('day', day)
  await db.delete(bans).where(eq(bans.value, kept))
  const page = await game.guest()
  await page.goto('/logowanie')
  await page.getByLabel('E-mail').fill(hero.email)
  await page.getByLabel('Hasło').fill(PASSWORD)
  await page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(page).toHaveURL('/kreator-postaci')
  await page.goto('/panel/ksiecia')
  await expect(page.getByText('Witaj w panelu Księcia.')).toBeVisible()
})
