import { eq } from 'drizzle-orm'
import { expect, test, uniqueName } from '../support/fixtures.ts'
import { RANK } from '../support/staff.ts'

/** Adres, którego nie ma żaden inny test: gracze dostają losowe IP z sieci 10.x. */
const ownIp = (id: number, last: number) => `203.${Math.floor(id / 256) % 256}.${id % 256}.${last}`

test('dzienniki władz i graczy można przeszukiwać i porządkować', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const [first, second] = [await game.createPlayer(), await game.createPlayer()]
  const { logEntries, staffActions } = game.schema
  await game.db.insert(staffActions).values([
    { actorId: admin.id, playerId: first.id, body: `Pochwała ${first.id} za męstwo` },
    { actorId: admin.id, playerId: second.id, body: `Nagana ${second.id} za lenistwo` },
  ])
  await game.db.insert(logEntries).values(
    Array.from({ length: 31 }, (_, n) => ({
      playerId: first.id,
      category: 'other' as const,
      body: `Wydarzenie numer ${n + 1}`,
    })),
  )
  await admin.goto('/panel/dzienniki')
  const rows = admin.page.getByRole('table', { name: 'Logi' }).locator('tbody tr')
  await admin.page.getByLabel('ID graczy').fill('jeden')
  await admin.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(admin.page.getByRole('alert')).toBeVisible()

  await admin.goto('/panel/dzienniki')
  await admin.page.getByLabel('ID graczy').fill(String(admin.id))
  await admin.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(rows).toHaveCount(2)
  await expect(rows.first()).toContainText('Nagana')
  await admin.page.getByRole('button', { name: 'Treść' }).click()
  await admin.page.getByRole('button', { name: 'Treść' }).click()
  await expect(rows.first()).toContainText('Pochwała')
  await admin.page.getByLabel('Treść', { exact: true }).fill('nagana*lenistwo')
  await admin.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(rows).toHaveCount(1)
  await expect(rows.first().getByRole('link', { name: second.name })).toBeVisible()

  await admin.page.getByLabel('Dzienniki graczy').check()
  await admin.page.getByLabel('Treść', { exact: true }).fill('')
  await admin.page.getByLabel('ID graczy').fill(`${first.id}, ${second.id}`)
  await admin.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(rows).toHaveCount(30)
  await expect(rows.first()).toContainText('Wydarzenie numer 31')
  await admin.page.getByRole('button', { name: '2', exact: true }).click()
  await expect(rows).toHaveCount(1)
  await expect(rows.first()).toContainText('Wydarzenie numer 1')
})

test('szpiegowanie IP pokazuje wspólne adresy bez zbanowanych', async ({ game }) => {
  const prince = await game.play({ roles: [RANK.prince] })
  const { bans } = game.schema
  const pair = [await game.createPlayer(), await game.createPlayer()]
  const [ip, lonely] = [ownIp(prince.id, 1), ownIp(prince.id, 2)]
  const { players } = game.schema
  for (const { id } of pair) await game.db.update(players).set({ lastIp: ip }).where(eq(players.id, id))
  const banned = await game.createPlayer({ lastIp: lonely })
  await game.createPlayer({ lastIp: lonely })
  await game.db.insert(bans).values({ kind: 'id', value: String(banned.id) })

  await prince.goto('/panel/adresy-ip')
  const table = prince.page.getByRole('table', { name: 'Wspólne adresy' })
  const row = table.getByRole('row').filter({ hasText: ip })
  for (let page = 2; !(await row.isVisible()) && page < 10; page++) {
    await prince.page.getByRole('button', { name: String(page), exact: true }).click()
    await expect(table).toBeVisible()
  }
  for (const { name } of pair) await expect(row).toContainText(name)
  await expect(table.getByRole('row').filter({ hasText: lonely })).toHaveCount(0)
})

test('szukanie multikont: podobne adresy, porównanie i podejrzane rejestracje', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const { loginAttempts, signupAlerts, players } = game.schema
  const mailbox = uniqueName('skrzynka').toLowerCase()
  const twins = [
    await game.createPlayer({ email: `${mailbox}@example.test`, gold: 40, bank: 2 }),
    await game.createPlayer({ email: `${mailbox}@inna.test` }),
  ] as const
  const [ip, other] = [ownIp(admin.id, 3), ownIp(admin.id, 4)]
  const setIp = (id: number, lastIp: string) =>
    game.db.update(players).set({ lastIp }).where(eq(players.id, id))
  await setIp(twins[0].id, ip)
  await setIp(twins[1].id, other)
  await game.db
    .insert(loginAttempts)
    .values(
      twins.map(({ id, email }) => ({ playerId: id, email, ip, result: 'success' as const, userAgent: '' })),
    )
  await game.db.insert(signupAlerts).values({ playerId: twins[1].id, ip, similarIds: [twins[0].id] })

  await admin.goto('/panel/wielokrotne-konta')
  const groups = admin.section('Podobne konta')
  const group = async (way: string, name: string) => {
    await groups.getByLabel('Łączy je').selectOption(way)
    const table = groups.getByRole('table', { name, exact: true })
    await expect(groups.getByRole('status')).toContainText('Znaleziono')
    for (let page = 2; !(await table.isVisible()) && page < 20; page++) {
      const next = groups.getByRole('button', { name: String(page), exact: true })
      if (!(await next.isVisible())) break
      await next.click()
      await expect(next).toHaveAttribute('aria-current', 'page')
    }
    for (const twin of twins) await expect(table).toContainText(twin.name)
  }
  await group('ta sama nazwa skrzynki e-mail', mailbox)
  await group('podobny ostatni adres IP (ta sama sieć)', ip.replace(/\d+$/, ''))
  await group('logowanie kiedykolwiek z tego samego IP', ip)
  await setIp(twins[1].id, ip)
  await group('ten sam ostatni adres IP', ip)
  await groups.getByLabel('Łączy je').selectOption('taki sam początek adresu e-mail')
  await groups.getByLabel('Liczba pierwszych liter').fill('2')
  await expect(groups.getByRole('alert')).toContainText('Porównaj co najmniej 3 litery')
  await groups.getByLabel('Liczba pierwszych liter').fill('20')
  await group('taki sam początek adresu e-mail', mailbox.slice(0, 20))

  const comparison = admin.section('Sprawdzanie informacji na podstawie ID')
  await comparison.getByLabel('ID graczy').fill('1; 2')
  await comparison.getByRole('button', { name: 'Sprawdź' }).click()
  await expect(comparison.getByRole('alert')).toContainText(
    'Zły ciąg ID! Tylko cyfry oddzielone przecinkami.',
  )
  await comparison.getByLabel('ID graczy').fill(`${twins[0].id}, ${twins[1].id}`)
  await comparison.getByRole('button', { name: 'Sprawdź' }).click()
  const compared = comparison.getByRole('row').filter({ hasText: twins[0].name })
  await expect(compared).toContainText(twins[0].email)
  await expect(compared).toContainText('42')
  await expect(comparison.locator('tbody tr')).toHaveCount(2)

  const alert = admin.section('Podejrzane rejestracje').getByRole('row').filter({ hasText: ip })
  await expect(alert).toContainText(twins[1].name)
  await expect(alert).toContainText(twins[0].name)
})
