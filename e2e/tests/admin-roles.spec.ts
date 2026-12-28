import { and, eq } from 'drizzle-orm'
import { expect, type Game, test, uniqueName } from '../support/fixtures.ts'
import { actionsOf, RANK } from '../support/staff.ts'

const PNG = Buffer.from(
  'iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mNk+M9QDwADhgGAWjR9awAAAABJRU5ErkJggg==',
  'base64',
)
/** Ranga bez członków, założona wprost w bazie. */
async function createRole(game: Game, permissions: [string, boolean][] = []) {
  const { roles, rolePermissions } = game.schema
  const name = uniqueName('Ranga')
  const [role] = await game.db
    .insert(roles)
    .values({ maleName: name, femaleName: `${name}a`, pluralName: `${name}y`, maleIcon: '', femaleIcon: '' })
    .returning()
  for (const [permission, allowed] of permissions) {
    await game.db
      .insert(rolePermissions)
      .values({ roleId: role!.id, permission: permission as 'viewIP', allowed })
  }
  return role!
}
const rolesOf = async (game: Game, playerId: number) => {
  const { playerRoles } = game.schema
  const rows = await game.db.select().from(playerRoles).where(eq(playerRoles.playerId, playerId))
  return Object.fromEntries(rows.map(({ roleId, isMain }) => [roleId, isMain]))
}
const permissionsOf = async (game: Game, roleId: number) => {
  const { rolePermissions } = game.schema
  const rows = await game.db.select().from(rolePermissions).where(eq(rolePermissions.roleId, roleId))
  return Object.fromEntries(rows.map(({ permission, allowed }) => [permission, allowed]))
}

test('administrator tworzy rangę, nadaje jej uprawnienia i kasuje ją', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const helper = await game.play()
  const { roles, playerRoles } = game.schema
  const name = uniqueName('Strażnik')
  await admin.goto('/panel/role')
  await admin.act('Utwórz', /.+/)
  await expect(
    admin.section('Utwórz nową rangę').getByRole('textbox', { name: 'Nazwa męska' }),
  ).toHaveAttribute('aria-invalid', 'true')
  await admin.page.getByLabel('Nazwa męska').fill(name)
  await admin.page.getByLabel('Nazwa żeńska').fill(`${name}czka`)
  await admin.page.getByLabel('Nazwa w liczbie mnogiej').fill(`${name}icy`)
  await admin.act('Utwórz', `Utworzono rangę: ${name}.`)
  await expect(admin.page.getByRole('heading', { level: 1 })).toHaveText(`${name}icy`)
  const row = async () => (await game.db.select().from(roles).where(eq(roles.maleName, name)))[0]!
  const { id } = await row()

  const members = admin.section('Członkowie (0)')
  await admin.pickPlayer('Gracz', helper, members)
  await admin.act('Nadaj rangę', 'Pomyślnie dodano użytkownika do grupy.')
  await expect(admin.section('Członkowie (1)')).toContainText(helper.name)
  await admin.pickPlayer('Gracz', helper)
  await admin.act('Nadaj rangę', 'Ten gracz ma już taką rangę.')
  expect(await rolesOf(game, helper.id)).toEqual({ [RANK.resident]: true, [id]: false })

  const permissions = admin.section('Uprawnienia')
  const set = async (labels: string[], button: string) => {
    for (const label of labels) await permissions.getByLabel(`Zaznacz: ${label}`).check({ force: true })
    await admin.act(button, 'Pomyślnie zmieniono uprawnienia.')
  }
  await set(['Panel Karczmarza', 'Szpiegowanie IP'], 'Dozwól')
  await set(['Szpiegowanie IP'], 'Zabroń')
  expect(await permissionsOf(game, id)).toEqual({ innkeeperStuff: true, spyIP: false })
  await helper.goto('/panel/karczmarza')
  await expect(helper.page.getByText('Witaj w Panelu Karczmarza.')).toBeVisible()
  // Ranga z uprawnieniami nie trafi do wszystkich naraz, a goła owszem.
  await expect(admin.page.getByRole('button', { name: 'Nadaj wszystkim graczom' })).toHaveCount(0)
  await set(['Panel Karczmarza', 'Szpiegowanie IP'], 'Nie precyzuj')
  expect(await permissionsOf(game, id)).toEqual({})
  await helper.goto('/panel/karczmarza')
  await expect(helper.page.getByRole('alert')).toContainText('Nie masz uprawnień')

  const settings = admin.section('Ustawienia rangi')
  await settings.getByLabel('Opis').fill('Pilnują bram.')
  await settings.getByLabel('Kolejność').fill('77')
  await settings.getByLabel('Pokazuj tę grupę w Sali Audiencyjnej').check()
  await admin.act('Zapisz ustawienia', 'Pomyślnie zastosowano zmiany.')
  expect(await row()).toMatchObject({ description: 'Pilnują bram.', sort: 77, showInStaffList: true })

  const icon = admin.page.getByRole('group', { name: 'Obrazek męski' })
  await icon
    .getByLabel('Obrazek męski')
    .last()
    .setInputFiles({ name: 'a.png', mimeType: 'image/png', buffer: PNG })
  await admin.act('Wyślij', 'Pomyślnie zmieniono ustawienia obrazków.', { within: icon })
  expect((await row()).maleIcon).toMatch(/^\/uploads\/rangi\//)
  await admin.act('Usuń obrazek', 'Pomyślnie zmieniono ustawienia obrazków.', { within: icon, confirm: true })
  expect((await row()).maleIcon).toBe('/images/icons/ranks/small/male.png')

  await admin.page.getByLabel(`Zaznacz: ${helper.name}`).check({ force: true })
  await admin.act('Odbierz zaznaczonym', 'Pomyślnie usunięto użytkownika z grupy.')
  expect(await rolesOf(game, helper.id)).toEqual({ [RANK.resident]: true })
  // Skasowana ranga główna ustępuje domyślnej.
  await game.db.delete(playerRoles).where(eq(playerRoles.playerId, helper.id))
  await game.db.insert(playerRoles).values({ playerId: helper.id, roleId: id, isMain: true })
  await admin.act('Skasuj rangę', `Skasowano rangę: ${name}.`, { confirm: true })
  await expect(admin.page).toHaveURL('/panel/role')
  expect(await rolesOf(game, helper.id)).toEqual({ [RANK.resident]: true })
  expect((await actionsOf(game, admin))[0]!.body).toBe(`Skasowanie rangi: ${name} (członków: 1).`)
})

test('zarządca rang nie zdobędzie ani nie rozda władzy, której sam nie ma', async ({ game }) => {
  const viceroy = await game.play({ roles: [RANK.viceroy] })
  const [friend, admin] = [
    await game.createPlayer(),
    await game.createPlayer({ roles: [RANK.administrator] }),
  ]
  const powerful = await createRole(game, [['grantPerms', true]])
  const denying = await createRole(game, [['techStuff', false]])
  const plain = await createRole(game)
  for (const role of [RANK.administrator, powerful.id, denying.id]) {
    await viceroy.goto(`/panel/role/${role}`)
    await expect(viceroy.page.getByText('nie możesz jej zmieniać ani nadawać')).toBeVisible()
    await expect(viceroy.page.getByRole('button', { name: 'Nadaj rangę' })).toHaveCount(0)
    // Uprawnień rang Namiestnik nawet nie widzi.
    await expect(viceroy.section('Uprawnienia')).toHaveCount(0)
  }
  const send = async (procedure: string, input: object) => {
    const response = await viceroy.page.request.post(`/api/trpc/admin.roles.${procedure}`, { data: input })
    return { status: response.status(), text: await response.text() }
  }
  const roleId = powerful.id
  const { id, isDefault, showPanel, femaleIcon, maleIcon, ...fields } = powerful
  for (const [procedure, input] of [
    ['addMember', { roleId, playerId: viceroy.id }],
    ['removeMembers', { roleId: RANK.administrator, playerIds: [admin.id] }],
    ['edit', { roleId, ...fields, isDefault }],
    ['remove', { roleId }],
    ['removeIcon', { roleId, gender: 'male' }],
  ] as const) {
    const { status, text } = await send(procedure, input)
    expect(status, procedure).toBe(403)
    expect(text, procedure).toContain('Ta ranga daje więcej uprawnień, niż sam posiadasz.')
  }
  expect(
    (await send('setPermissions', { roleId: plain.id, permissions: ['viewIP'], allowed: true })).status,
  ).toBe(403)

  await viceroy.goto(`/panel/role/${plain.id}`)
  await viceroy.pickPlayer('Gracz', admin)
  await viceroy.act('Nadaj rangę', 'Ta osoba stoi wyżej od Ciebie.')
  await viceroy.pickPlayer('Gracz', friend)
  await viceroy.act('Nadaj rangę', 'Pomyślnie dodano użytkownika do grupy.')
  expect(await rolesOf(game, friend.id)).toEqual({ [RANK.resident]: true, [plain.id]: false })
})

test('rozdający uprawnienia dysponuje tylko własnymi', async ({ game }) => {
  const chief = await game.play({ roles: [RANK.chiefBuilder] })
  const plain = await createRole(game)
  await chief.goto(`/panel/role/${plain.id}`)
  await chief.section('Uprawnienia').getByLabel('Zaznacz: Panel Księcia').check({ force: true })
  await chief.act('Dozwól', 'Możesz rozporządzać tylko tymi uprawnieniami, które masz.')
  await chief.section('Uprawnienia').getByLabel('Zaznacz: Panel Księcia').uncheck({ force: true })
  await chief.section('Uprawnienia').getByLabel('Zaznacz: Panel techniczny').check({ force: true })
  await chief.act('Dozwól', 'Pomyślnie zmieniono uprawnienia.')
  expect(await permissionsOf(game, plain.id)).toEqual({ techStuff: true })
})

test('ranga domyślna jest zawsze jedna i bez uprawnień', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const { roles } = game.schema
  await admin.goto(`/panel/role/${RANK.resident}`)
  await expect(admin.page.getByRole('button', { name: 'Skasuj rangę' })).toHaveCount(0)
  const settings = admin.section('Ustawienia rangi')
  await settings.getByLabel('Domyślna dla nowych użytkowników').uncheck()
  await admin.act('Zapisz ustawienia', 'Zawsze jedna ranga musi być domyślna.')
  await admin.section('Uprawnienia').getByLabel('Zaznacz: Podgląd adresów IP graczy').check({ force: true })
  await admin.act('Dozwól', 'Ranga domyślna nie może dawać uprawnień.')
  const post = (procedure: string, data: object) =>
    admin.page.request.post(`/api/trpc/admin.roles.${procedure}`, { data })
  const removal = await post('remove', { roleId: RANK.resident })
  expect(await removal.text()).toContain('Nie można skasować rangi domyślnej.')
  const lonely = await game.createPlayer()
  const revoked = await post('removeMembers', { roleId: RANK.resident, playerIds: [lonely.id] })
  expect(await revoked.text()).toContain('Rangi domyślnej nie można odebrać')

  const strong = await createRole(game, [['viewIP', true]])
  await admin.goto(`/panel/role/${strong.id}`)
  await admin.section('Ustawienia rangi').getByLabel('Domyślna dla nowych użytkowników').check()
  await admin.act('Zapisz ustawienia', 'Ranga domyślna nie może dawać uprawnień.')
  const everyone = await post('addEveryone', { roleId: strong.id })
  expect(await everyone.text()).toContain('Rangi z uprawnieniami nie można nadać wszystkim naraz.')
  expect(await game.db.select({ id: roles.id }).from(roles).where(eq(roles.isDefault, true))).toEqual([
    { id: RANK.resident },
  ])
})

test('budowniczy ogląda rangi, ale ich nie zmienia', async ({ game }) => {
  const builder = await game.play({ roles: [RANK.builder] })
  await builder.goto('/panel/role')
  await expect(builder.page.getByRole('button', { name: 'Utwórz' })).toHaveCount(0)
  await builder.page.getByRole('link', { name: 'Administratorzy' }).click()
  await expect(
    builder.section('Uprawnienia').getByRole('row').filter({ hasText: 'adminStuff' }),
  ).toContainText('Dozwolone')
  await expect(
    builder.page.locator('main').getByRole('button', { name: /Nadaj|Dozwól|Zapisz|Skasuj/ }),
  ).toHaveCount(0)
})

test('sędzia mianuje ludzi sądu', async ({ game }) => {
  const judge = await game.play({ roles: [RANK.administrator] })
  const [citizen, prince] = [await game.createPlayer(), await game.createPlayer({ roles: [RANK.prince] })]
  const { playerRoles } = game.schema
  await judge.goto('/panel/sedziego')
  const appoint = async (player: { id: number; name: string }, rank: string, message: string) => {
    await judge.pickPlayer('Gracz', player)
    await judge.page.getByLabel('Jako').selectOption(rank)
    await judge.act('Dodaj', message)
  }
  await appoint(citizen, 'Prawnik', `Dodałeś ID ${citizen.id} jako Prawnik.`)
  expect(await rolesOf(game, citizen.id)).toEqual({ [RANK.resident]: false, [RANK.lawyer]: true })
  await appoint(citizen, 'Prawnik', 'Ten gracz ma już taką rangę.')
  await appoint(citizen, 'Ławnik', `Dodałeś ID ${citizen.id} jako Ławnik.`)
  expect(await rolesOf(game, citizen.id)).toEqual({ [RANK.resident]: false, [RANK.juror]: true })
  await appoint(citizen, 'Mieszkaniec', `Dodałeś ID ${citizen.id} jako Mieszkaniec.`)
  expect(await rolesOf(game, citizen.id)).toEqual({ [RANK.resident]: true })
  await appoint(prince, 'Prawnik', 'Sędzia rozporządza tylko rangami')
  const kept = and(eq(playerRoles.playerId, prince.id), eq(playerRoles.roleId, RANK.prince))
  expect(await game.db.select().from(playerRoles).where(kept)).toHaveLength(1)
  expect(await actionsOf(game, judge)).toHaveLength(3)
})
