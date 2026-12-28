import { readFile } from 'node:fs/promises'
import { and, eq } from 'drizzle-orm'
import { BASE_URL } from '../env.ts'
import { expect, test } from '../support/fixtures.ts'
import { foundClan, journalOf, membershipOf, uniqueTag } from '../support/tribes.ts'

const FORBIDDEN = 'Nie masz uprawnień do wykonania tej akcji.'
const image = (name: string) =>
  readFile(new URL(`../../apps/web/public/images/avatars/default/${name}`, import.meta.url))

test('informacje o klanie i plac klanowy', async ({ game }) => {
  const clan = await foundClan(game, { privateMessage: 'Zbiórka [i]o świcie[/i]!' })
  const member = await clan.join({ class: 'mage', race: 'elf', level: 9 })
  await member.goto('/moj-klan')
  await expect(member.page.getByText('Zbiórka o świcie!')).toBeVisible()
  await expect(member.page.getByText('Nie masz jeszcze rangi.')).toBeVisible()
  const tabs = member.page.getByRole('navigation', { name: 'Klan', exact: true })
  await expect(tabs.getByRole('link', { name: 'Zarządzanie' })).toHaveCount(0)
  await tabs.getByRole('link', { name: 'Informacje' }).click()
  const row = member.page
    .getByRole('table', { name: 'Członkowie' })
    .getByRole('row')
    .filter({ hasText: member.name })
  await expect(row).toContainText('Elf')
  await expect(row).toContainText('9')
})

test('przyjmowanie i odrzucanie podań', async ({ game }) => {
  const clan = await foundClan(game)
  const { tribeMembers } = game.schema
  const wanted = await game.play()
  const unwanted = await game.play()
  await game.db.insert(tribeMembers).values([
    { playerId: wanted.id, tribeId: clan.id, petition: 'Proszę o przyjęcie' },
    { playerId: unwanted.id, tribeId: clan.id },
  ])
  const { leader } = clan
  await leader.goto('/moj-klan/zarzadzanie/czlonkowie')
  const row = (name: string) =>
    leader.page.getByRole('table', { name: 'Podania' }).getByRole('row').filter({ hasText: name })
  await expect(row(wanted.name)).toContainText('Proszę o przyjęcie')
  await leader.act('Przyjmij', 'Przyjąłeś do klanu gracza', { within: row(wanted.name) })
  await leader.act('Odrzuć', 'Odrzuciłeś podanie gracza', { within: row(unwanted.name) })
  expect(await membershipOf(game, wanted.id)).toMatchObject({ active: true, petition: '' })
  expect(await membershipOf(game, unwanted.id)).toBeNull()
  expect(await journalOf(game, wanted.id)).toContain('Twoje podanie zostało przyjęte')
  expect(await journalOf(game, unwanted.id)).toContain('odrzucił Twoje podanie')
  await wanted.goto('/moj-klan')
  await expect(wanted.page.getByRole('heading', { name: clan.name })).toBeVisible()

  await game.db.insert(tribeMembers).values({ playerId: unwanted.id, tribeId: clan.id })
  await leader.page.reload()
  await expect(row(unwanted.name)).toBeVisible()
  await game.db.delete(tribeMembers).where(eq(tribeMembers.playerId, unwanted.id))
  await leader.act('Przyjmij', 'podania', { within: row(unwanted.name) })
})

test('nadawanie rang i usuwanie członków', async ({ game }) => {
  const clan = await foundClan(game)
  const member = await clan.join()
  await clan.addRank('Strażnik', {})
  const { leader } = clan
  await leader.goto('/moj-klan/zarzadzanie/czlonkowie')
  const change = async (label: string, message: string) => {
    await leader.page.getByLabel(`Ranga: ${member.name}`).selectOption({ label })
    await expect(leader.flash).toContainText(message)
  }
  await change('Strażnik', 'Nadałeś rangę graczowi.')
  expect((await membershipOf(game, member.id))!.rankId).not.toBeNull()
  await member.goto('/moj-klan')
  await expect(member.page.getByText('Twoja ranga: Strażnik.')).toBeVisible()
  await change('Brak rangi', 'Odebrałeś rangę graczowi.')
  expect((await membershipOf(game, member.id))!.rankId).toBeNull()

  const row = (name: string) =>
    leader.page.getByRole('table', { name: 'Klanowicze' }).getByRole('row').filter({ hasText: name })
  await expect(row(leader.name).getByRole('button', { name: 'Usuń' })).toHaveCount(0)
  await leader.act('Usuń', 'Gracz został usunięty z klanu.', { within: row(member.name), confirm: true })
  expect(await membershipOf(game, member.id)).toBeNull()
  expect(await journalOf(game, member.id)).toContain('Usunięto cię z klanu')
})

test('rangi: zakładanie, uprawnienia i usuwanie', async ({ game }) => {
  const clan = await foundClan(game, { goods: { gold: 100 } })
  const { leader } = clan
  await leader.goto('/moj-klan/zarzadzanie/rangi')
  await leader.page.getByLabel('Nazwa rangi').fill('Skarbnik')
  await leader.page.getByLabel('Tag zamykający').fill('SK')
  await leader.act('Dodaj rangę', 'Dodano nową rangę: Skarbnik.')
  const rank = leader.section('Ranga: Skarbnik')
  await expect(rank).toContainText('tag zamykający: SK')
  await rank.getByText('Uprawnienia', { exact: true }).click()
  const grant = rank.getByLabel('Wypłacanie złota')
  await grant.selectOption({ label: 'Wykonywanie + powiadomienia' })
  await expect(leader.flash).toContainText('Zmieniłeś uprawnienie rangi Skarbnik')
  const { tribeRanks, tribeMembers } = game.schema
  const ranks = () =>
    game.db
      .select()
      .from(tribeRanks)
      .where(and(eq(tribeRanks.tribeId, clan.id), eq(tribeRanks.name, 'Skarbnik')))
  const [created] = await ranks()
  expect(created!.permissions).toEqual({ goldWithdraw: 'notify' })

  // Uprawnienie działa: skarbnik widzi wypłatę i dostaje powiadomienia o wpłatach.
  const treasurer = await clan.join()
  await treasurer.goto('/moj-klan/skarbiec')
  await expect(treasurer.section('Wpłata')).toBeVisible()
  await expect(treasurer.section('Wypłata')).toBeHidden()
  await game.db
    .update(tribeMembers)
    .set({ rankId: created!.id })
    .where(eq(tribeMembers.playerId, treasurer.id))
  await treasurer.page.reload()
  await expect(treasurer.section('Wypłata')).toBeVisible()

  await grant.selectOption({ label: 'Brak uprawnień' })
  await expect.poll(async () => (await ranks())[0]!.permissions).toEqual({})
  await treasurer.page.getByLabel('Ilość', { exact: true }).last().fill('10')
  await treasurer.pickPlayer('Dla gracza', treasurer)
  await treasurer.act('Wypłać', FORBIDDEN, { within: treasurer.section('Wypłata') })

  await leader.act('Usuń rangę', 'Ranga została usunięta.', { within: rank, confirm: true })
  expect(await ranks()).toHaveLength(0)
  expect((await membershipOf(game, treasurer.id))!.rankId).toBeNull()
})

test('zwykły klanowicz nie wejdzie na strony zarządzania', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['headquarters'] })
  const member = await clan.join()
  for (const path of ['', '/czlonkowie', '/rangi', '/listy']) {
    await member.goto(`/moj-klan/zarzadzanie${path}`)
    await expect(member.page.getByRole('main').getByRole('alert')).toContainText(FORBIDDEN)
  }
  await member.goto('/moj-klan/kwatera-glowna')
  await expect(member.page.getByRole('main').getByRole('alert')).toContainText(FORBIDDEN)
})

test('profil klanu', async ({ game }) => {
  const other = await foundClan(game)
  const clan = await foundClan(game)
  const { leader } = clan
  await leader.goto('/moj-klan/zarzadzanie')
  await expect(leader.page.getByLabel('Tag klanowy')).toHaveValue(clan.tribe.tag)
  await leader.page.getByLabel('Strona klanowa').fill('javascript:alert(1)')
  await leader.act('Zapisz', 'Podaj prawidłowy adres strony WWW')
  await leader.page.getByLabel('Strona klanowa').fill('https://example.test/')
  await leader.page.getByLabel('Profil zewnętrzny', { exact: true }).fill('Dla wszystkich')
  await leader.page.getByLabel('Profil wewnętrzny', { exact: true }).fill('Tylko dla nas')
  await leader.page.getByLabel('Tag klanowy').fill(other.tribe.tag)
  await leader.act('Zapisz', 'Ten tag jest już używany przez inny klan!')
  const tag = uniqueTag()
  await leader.page.getByLabel('Tag klanowy').fill(tag)
  await leader.act('Zapisz', 'Dane zapisane pomyślnie.')
  expect(await clan.row()).toMatchObject({
    tag,
    website: 'https://example.test/',
    publicMessage: 'Dla wszystkich',
    privateMessage: 'Tylko dla nas',
  })
})

test('herb klanu', async ({ game }) => {
  const clan = await foundClan(game)
  const { leader } = clan
  await leader.goto('/moj-klan/zarzadzanie')
  const field = leader.page.getByLabel('Nowy herb')
  const upload = async (name: string, buffer: Buffer, message: string) => {
    await field.setInputFiles({ name, mimeType: 'image/png', buffer })
    await leader.act('Wyślij', message)
  }
  await leader.act('Wyślij', 'Nie wybrałeś pliku!')
  await upload(
    'herb.png',
    Buffer.from('<svg xmlns="http://www.w3.org/2000/svg"></svg>'.padEnd(60)),
    'Zły typ pliku!',
  )
  await upload('herb.png', Buffer.alloc(150_000, 1), 'Może mieć najwyżej 100 kB')
  const tall = await image('human_m.png')
  tall.writeUInt32BE(400, 20)
  await upload('herb.png', tall, 'najwyżej 255 × 300 pikseli')
  expect((await clan.row()).logo).toBeNull()

  await upload('herb.png', await image('human_m.png'), 'Herb klanu został zmieniony.')
  const first = (await clan.row()).logo!
  expect(first).toMatch(/^\/uploads\/herby\/.+\.png$/)
  expect((await fetch(BASE_URL + first)).status).toBe(200)
  await expect(leader.section('Herb klanu').getByRole('img')).toHaveAttribute('src', first)
  await upload('herb.png', await image('elf_f.png'), 'Herb klanu został zmieniony.')
  expect((await fetch(BASE_URL + first)).status).toBe(404)

  const webp = Buffer.from('RIFF....WEBPVP8X....................', 'latin1')
  webp.writeUIntLE(99, 24, 3)
  webp.writeUIntLE(49, 27, 3)
  await upload('herb.png', webp, 'Herb klanu został zmieniony.')
  expect((await clan.row()).logo).toMatch(/\.webp$/)
  await leader.act('Usuń herb', 'Usunąłeś herb klanu.', { confirm: true })
  expect((await clan.row()).logo).toBeNull()

  const member = await clan.join()
  const response = await member.page.request.post('/api/klan/herb', {
    multipart: { file: { name: 'herb.png', mimeType: 'image/png', buffer: await image('elf_f.png') } },
  })
  expect(response.status()).toBe(403)

  // Herb rozwiązanego klanu nie zostaje na dysku.
  await upload('herb.png', await image('elf_f.png'), 'Herb klanu został zmieniony.')
  const last = (await clan.row()).logo!
  const { leaveTribe } = await import('@orodlin/server/modules/tribes/service')
  await game.db.transaction(async (tx) => {
    await leaveTribe(tx, member.id)
    await leaveTribe(tx, leader.id)
  })
  expect((await fetch(BASE_URL + last)).status).toBe(404)
})

test('listy do klanowiczów', async ({ game }) => {
  const clan = await foundClan(game)
  const { leader } = clan
  const ranked = await clan.enlist({}, {})
  const deaf = await clan.enlist()
  const { mailBans, mailBlocks, mailMessages, mailThreads } = game.schema
  await game.db.insert(mailBlocks).values({ ownerId: deaf.id, blockedId: leader.id })
  await leader.goto('/moj-klan/zarzadzanie/listy')
  await leader.page.getByLabel('Tytuł wiadomości').fill('Zbiórka')
  await leader.page.getByLabel('Treść wiadomości', { exact: true }).fill('Jutro o świcie.')
  await leader.act('Wyślij', 'Wybierz przynajmniej jednego adresata.')
  await leader.page.getByLabel('Pomocnik').check()
  await leader.page.getByLabel(deaf.name).check()
  await leader.act('Wyślij', 'Wysłane wiadomości: 1 z 2.')
  const report = leader.section('Raport z wysyłki')
  await expect(report.getByRole('listitem').filter({ hasText: ranked.name })).toContainText('wysłano')
  await expect(report.getByRole('listitem').filter({ hasText: deaf.name })).toContainText('nie przyjmuje')
  const letters = game.db
    .select({ subject: mailThreads.subject, senderId: mailMessages.senderId, to: mailMessages.recipientId })
    .from(mailMessages)
    .innerJoin(mailThreads, eq(mailThreads.id, mailMessages.threadId))
    .where(eq(mailMessages.senderId, leader.id))
  expect(await letters).toEqual([{ subject: 'KLAN: Zbiórka', senderId: leader.id, to: ranked.id }])
  // Kto ma zakaz pisania listów, nie obejdzie go pocztą klanową.
  await game.db.insert(mailBans).values({ playerId: leader.id })
  await leader.page.getByLabel(deaf.name).check()
  await leader.page.getByLabel('Tytuł wiadomości').fill('Jeszcze raz')
  await leader.page.getByLabel('Treść wiadomości', { exact: true }).fill('Halo?')
  await leader.act('Wyślij', 'Władze zabroniły Ci wysyłania wiadomości.')
})
