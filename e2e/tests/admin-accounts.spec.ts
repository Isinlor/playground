import { and, eq } from 'drizzle-orm'
import { expect, PASSWORD, test, uniqueName } from '../support/fixtures.ts'
import { actionsOf, logOf, RANK } from '../support/staff.ts'

test('blokady po adresie, imieniu, ID i IP', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const outlaw = await game.play()
  const { bans } = game.schema
  const find = (value: string) => game.db.select().from(bans).where(eq(bans.value, value))
  await admin.goto('/panel/blokady')
  const ban = async (kind: string, value: string, message: string | RegExp) => {
    await admin.page.getByLabel('Zablokuj').selectOption(kind)
    await admin.page.getByLabel('Wartość').fill(value)
    await admin.act('Zbanuj', message)
  }
  await ban('IP', '300.1.2.3', /.+/)
  await expect(admin.page.locator('.error')).toHaveText('To nie jest adres IP')
  await ban('ID', 'dwa', /.+/)
  await expect(admin.page.locator('.error')).toHaveText('To nie jest numer ID')
  await ban('ID', String(admin.id), 'Ta blokada objęłaby Ciebie.')
  await ban('Imię', admin.name, 'Ta blokada objęłaby Ciebie.')

  await outlaw.goto('/miasto')
  await ban('Imię', outlaw.name, `Zbanowałeś imię ${outlaw.name.toLowerCase()}.`)
  await ban('Imię', outlaw.name, 'Taka blokada już istnieje.')
  // Zbanowany traci sesję od razu i już się nie zaloguje.
  await outlaw.goto('/dziennik')
  await expect(outlaw.page).toHaveURL(/\/logowanie/)
  await outlaw.page.getByLabel('E-mail').fill(outlaw.player.email)
  await outlaw.page.getByLabel('Hasło').fill(PASSWORD)
  await outlaw.page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(outlaw.flash).toBeVisible()
  await expect(outlaw.page).toHaveURL(/\/logowanie/)

  const ip = `198.51.${admin.id % 256}.${Math.floor(admin.id / 256) % 256}`
  await ban('IP', ip, `Zbanowałeś IP ${ip}.`)
  await ban('Adres e-mail', `${uniqueName()}@example.test`, 'Zbanowałeś e-mail')
  await ban('ID', '999999998', 'Zbanowałeś ID 999999998.')
  for (const value of [ip, '999999998', outlaw.name.toLowerCase()]) {
    await admin.act('Odbanuj', `Odbanowałeś`, {
      within: admin.page.getByRole('row').filter({ hasText: value }),
    })
    await expect(async () => expect(await find(value)).toEqual([])).toPass()
  }
  expect((await actionsOf(game, admin))[0]!.body).toContain('Zdjęcie blokady: imię')
})

test('nikt nie zbanuje osoby stojącej wyżej', async ({ game }) => {
  const viceroy = await game.play({ roles: [RANK.viceroy] })
  const admin = await game.createPlayer({ roles: [RANK.administrator] })
  const { bans } = game.schema
  await viceroy.goto('/panel/blokady')
  await viceroy.page.getByLabel('Zablokuj').selectOption('Adres e-mail')
  await viceroy.page.getByLabel('Wartość').fill(admin.email)
  await viceroy.act('Zbanuj', 'Ta osoba stoi wyżej od Ciebie.')
  expect(await game.db.select().from(bans).where(eq(bans.value, admin.email))).toEqual([])
  await viceroy.goto('/panel/konta')
  await viceroy.pickPlayer('Gracz', admin, viceroy.section('Skasuj użytkownika'))
  await viceroy.act('Skasuj', 'Ta osoba stoi wyżej od Ciebie.', { confirm: true })
  await viceroy.pickPlayer('Gracz', admin, viceroy.section('Reset gracza'))
  await viceroy.act('Resetuj', 'Ta osoba stoi wyżej od Ciebie.', { confirm: true })
})

test('władca zakłada konto, resetuje je i kasuje', async ({ game }) => {
  const viceroy = await game.play({ roles: [RANK.viceroy], gender: 'female' })
  const { players, items, playerResources } = game.schema
  const name = uniqueName('Nowy')
  const email = `${name.toLowerCase()}@example.test`
  await viceroy.goto('/panel/konta')
  const creation = viceroy.section('Stwórz nowego gracza')
  await creation.getByLabel('Imię').fill(viceroy.name)
  await creation.getByLabel('E-mail').fill(email)
  await creation.getByLabel('Hasło').fill(PASSWORD)
  await viceroy.act('Stwórz', /.+/)
  expect(await game.db.select().from(players).where(eq(players.email, email))).toEqual([])
  await creation.getByLabel('Imię').fill(name)
  await viceroy.act('Stwórz', 'Gracz utworzony pomyślnie. Jego ID:')
  const row = async () => (await game.db.select().from(players).where(eq(players.name, name)))[0]
  const created = (await row())!

  const newcomer = await game.guest()
  await newcomer.goto('/logowanie')
  await newcomer.getByLabel('E-mail').fill(email)
  await newcomer.getByLabel('Hasło').fill(PASSWORD)
  await newcomer.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(newcomer).toHaveURL('/zadanie')
  await expect(newcomer.getByRole('heading', { name: 'Pierwsze kroki' })).toBeVisible()

  await game.db
    .update(players)
    .set({ race: 'elf', class: 'mage', gender: 'male', homeland: 'altara', level: 9, gold: 777 })
    .where(eq(players.id, created.id))
  const reset = viceroy.section('Reset gracza')
  await viceroy.pickPlayer('Gracz', created, reset)
  await viceroy.act('Resetuj', 'Reset postaci został wykonany.', { confirm: true })
  expect(await row()).toMatchObject({ level: 1, gold: 777, race: null })
  await game.db.insert(playerResources).values({ playerId: created.id, resource: 'coal', amount: 5 })
  await viceroy.pickPlayer('Gracz', created, reset)
  await reset.getByLabel('Rodzaj resetu').selectOption({ index: 1 })
  await viceroy.act('Resetuj', 'Reset postaci został wykonany.', { confirm: true })
  expect(await row()).toMatchObject({ gold: 10_000, name })
  expect(
    await game.db
      .select()
      .from(playerResources)
      .where(and(eq(playerResources.playerId, created.id), eq(playerResources.resource, 'coal'))),
  ).toEqual([])

  const removal = viceroy.section('Skasuj użytkownika')
  await viceroy.pickPlayer('Gracz', viceroy, removal)
  await viceroy.act('Skasuj', 'Własne konto usuniesz w opcjach konta.', { confirm: true })
  await viceroy.pickPlayer('Gracz', created, removal)
  await viceroy.act('Skasuj', `Skasowałaś ID ${created.id}.`, { confirm: true })
  expect(await row()).toBeUndefined()
  expect(await game.db.select().from(items).where(eq(items.ownerId, created.id))).toEqual([])
  expect((await actionsOf(game, viceroy)).map((entry) => entry.body)).toEqual([
    `Skasowanie konta: ${name}, ID ${created.id}.`,
    'Karny reset postaci.',
    'Zwykły reset postaci.',
    'Utworzenie konta.',
  ])
})

test('reputacja i dotacje', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const hero = await game.play({ gender: 'female', gold: 0, bank: 5, mapPieces: 1 })
  await admin.goto('/panel/nagrody')
  const merit = admin.section('Przyznaj reputację')
  await admin.pickPlayer('Gracz', hero, merit)
  await merit.getByLabel('Rodzaj zasługi').fill('konkurs poetycki')
  await merit.getByLabel('Liczba punktów').fill('0')
  await admin.act('Przyznaj', /.+/)
  await expect(merit).toContainText('Podaj liczbę różną od zera')
  await merit.getByLabel('Liczba punktów').fill('-3')
  await admin.act('Przyznaj', 'Reputacja została przyznana.')
  const { reputationEntries } = game.schema
  const [entry] = await game.db
    .select()
    .from(reputationEntries)
    .where(eq(reputationEntries.playerId, hero.id))
  expect(entry).toMatchObject({ points: -3 })
  expect((await logOf(game, hero.id))[0]!.body).toContain('Otrzymałaś -3 ')

  const gifts = admin.section('Dotuj użytkownika')
  const donate = async (gift: string, amount: string, message: string) => {
    await admin.pickPlayer('Gracz', hero, gifts)
    await gifts.getByLabel('Co').selectOption(gift)
    await gifts.getByLabel('Ilość').fill(amount)
    await admin.act('Dotuj', message)
  }
  await donate('Złoto w sakiewce', '1k', 'Przekazałeś zasoby!')
  await donate('Złoto w skarbcu', '20', 'Przekazałeś zasoby!')
  await donate('Fragmenty mapy skarbu', '1001', 'Najwyżej 1000 fragmentów mapy naraz.')
  await donate('Fragmenty mapy skarbu', '4', 'Przekazałeś zasoby!')
  await donate('Mithril', '7', 'Przekazałeś zasoby!')
  expect(await hero.row()).toMatchObject({ gold: 1000, bank: 25, mapPieces: 5 })
  expect((await hero.resources()).mithril).toBe(57)
  expect((await actionsOf(game, admin))[0]).toMatchObject({
    playerId: hero.id,
    body: 'Dotacja: Mithril, 7.',
  })
})
