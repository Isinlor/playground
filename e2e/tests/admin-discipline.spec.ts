import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'
import { actionsOf, logOf, RANK } from '../support/staff.ts'

const { sendMail } = await import('@orodlin/server/modules/mail/service')

test('książę wtrąca do lochów, a władca uwalnia', async ({ game }) => {
  const prince = await game.play({ roles: [RANK.prince] })
  const thug = await game.createPlayer({ gender: 'female' })
  const { jailSentences, players } = game.schema
  const sentence = async () =>
    (await game.db.select().from(jailSentences).where(eq(jailSentences.playerId, thug.id)))[0]
  await prince.goto('/panel/lochy')
  await prince.act('Dodaj', /.+/)
  await expect(prince.page.getByRole('combobox', { name: 'Gracz' })).toHaveAttribute('aria-invalid', 'true')

  const imprison = async (days: string, bail: string, reason: string) => {
    await prince.pickPlayer('Gracz', thug)
    await prince.page.getByLabel('Czas (w dniach)').fill(days)
    await prince.page.getByLabel('Kaucja').fill(bail)
    await prince.page.getByLabel('Przyczyna').fill(reason)
  }
  await imprison('2', '5000', 'bójka [b]w karczmie[/b]')
  await prince.act('Dodaj', `Gracz o ID ${thug.id} został wtrącony do więzienia na 2 dni`)
  expect(await sentence()).toMatchObject({ duration: 20, bail: 5000 })
  const [jailed] = await game.db.select().from(players).where(eq(players.id, thug.id))
  expect(jailed!.location).toBe('jail')
  expect((await logOf(game, thug.id))[0]!.body).toContain('Zostałaś wtrącona do więzienia na 2 dni')
  const row = prince.page.getByRole('row').filter({ hasText: thug.name })
  await expect(row).toContainText('bójka (b)w karczmie(/b)')
  await expect(row.getByRole('button', { name: 'Uwolnij' })).toHaveCount(0)

  await imprison('1', '0', 'ucieczka')
  await prince.act('Dodaj', 'na 1 dzień')
  expect((await sentence())!.verdict).toContain('; ucieczka')
  const [entry] = await actionsOf(game, prince)
  expect(entry).toMatchObject({ playerId: thug.id })
  expect(entry!.body).toContain('Lochy na 1 dzień za: ucieczka')

  const admin = await game.play({ roles: [RANK.administrator] })
  await admin.goto('/panel/lochy')
  await admin.act('Uwolnij', 'Uwolniłeś z więzienia gracza', {
    within: admin.page.getByRole('row').filter({ hasText: thug.name }),
  })
  expect(await sentence()).toBeUndefined()
  expect((await logOf(game, thug.id))[0]!.body).toContain('uwolnił Cię z więzienia')
})

test('nikt nie karze osób stojących wyżej, a siebie dopiero po namyśle', async ({ game }) => {
  const prince = await game.play({ roles: [RANK.prince] })
  const admin = await game.createPlayer({ roles: [RANK.administrator] })
  await prince.goto('/panel/lochy')
  await prince.pickPlayer('Gracz', admin)
  await prince.page.getByLabel('Przyczyna').fill('zazdrość')
  await prince.act('Dodaj', 'Ta osoba stoi wyżej od Ciebie.')
  await prince.goto('/panel/grzywna')
  await prince.pickPlayer('Ukarany', admin)
  await prince.pickPlayer('Poszkodowany', prince)
  await prince.page.getByLabel('Ilość złota').fill('10')
  await prince.page.getByLabel('Przyczyna').fill('zazdrość')
  await prince.act('Zabierz', 'Ta osoba stoi wyżej od Ciebie.', { confirm: true })
  await prince.goto('/panel/karczmarza')
  await prince.pickPlayer('Gracz', prince)
  await prince.page.getByLabel('Przyczyna').fill('zmęczenie')
  await prince.act('Zablokuj', 'Nie możesz wyrzucić samego siebie.')
  expect(await actionsOf(game, prince)).toEqual([])

  await prince.goto('/panel/lochy')
  await prince.pickPlayer('Gracz', prince)
  await prince.page.getByLabel('Przyczyna').fill('pokuta')
  await prince.page.getByRole('button', { name: 'Dodaj', exact: true }).click()
  await expect(prince.page.getByText('Jesteś pewien, że chcesz się wrzucić do lochu?')).toBeVisible()
  await prince.page.getByRole('button', { name: 'Potwierdź' }).click()
  await expect(prince.flash).toContainText('został wtrącony do więzienia')
  // Z lochów też można rządzić.
  await expect(prince.page.getByRole('row').filter({ hasText: prince.name })).toBeVisible()
  expect((await prince.row()).location).toBe('jail')
})

test('grzywna może wpędzić w długi, a poszkodowany dowiaduje się o karze', async ({ game }) => {
  const prince = await game.play({ roles: [RANK.prince], gender: 'female' })
  const [thief, victim] = [await game.createPlayer({ gold: 100 }), await game.createPlayer()]
  await prince.goto('/panel/grzywna')
  await prince.pickPlayer('Ukarany', thief)
  await prince.page.getByLabel('Ilość złota').fill('250')
  await prince.page.getByLabel('Przyczyna').fill('kradzież')
  await prince.pickPlayer('Poszkodowany', thief)
  await prince.act('Zabierz', /.+/, { confirm: true })
  await expect(prince.page.locator('.error')).toHaveText('Poszkodowany i ukarany to ta sama osoba')
  await prince.pickPlayer('Poszkodowany', victim)
  await prince.act('Zabierz', `250 sztuk złota zostało zabranych ID: ${thief.id}.`, { confirm: true })
  const { players } = game.schema
  const [poor] = await game.db.select().from(players).where(eq(players.id, thief.id))
  expect(poor!.gold).toBe(-150)
  expect((await logOf(game, thief.id))[0]!.body).toContain('Zostałeś ukarany za: kradzież kwotą 250')
  expect((await logOf(game, victim.id))[0]!.body).toContain('Karę wymierzyła:')
  expect((await actionsOf(game, prince))[0]!.body).toBe('Grzywna 250 sztuk złota za: kradzież.')
})

test('blokada poczty i jej zniesienie', async ({ game }) => {
  const prince = await game.play({ roles: [RANK.prince] })
  const spammer = await game.play()
  const send = async (message: string) => {
    await spammer.goto('/wiadomosci/nowa')
    await spammer.pickPlayer('Odbiorca', prince)
    await spammer.page.getByLabel('Temat').fill('Kup')
    await spammer.page.getByRole('textbox', { name: 'Treść' }).fill('Tanio')
    await spammer.act('Napisz', message)
  }
  await prince.goto('/panel/blokada-poczty')
  await prince.pickPlayer('Gracz', spammer)
  await prince.act('Zablokuj', `Zablokowałeś wysyłanie wiadomości na poczcie przez gracza ${spammer.name}.`)
  await prince.pickPlayer('Gracz', spammer)
  await prince.act('Zablokuj', 'Ten gracz już nie może wysyłać wiadomości.')
  await send('Władze zabroniły Ci wysyłania wiadomości.')
  expect((await logOf(game, spammer.id))[0]!.body).toContain('zablokował Ci możliwość wysyłania wiadomości')

  const row = prince.section('Zablokowani').getByRole('listitem').filter({ hasText: spammer.name })
  await prince.act('Odblokuj', 'Odblokowałeś wysyłanie wiadomości na poczcie', { within: row })
  await expect(row).toHaveCount(0)
  await send('Wiadomość wysłana.')
  expect((await actionsOf(game, prince)).map((entry) => entry.body)).toEqual([
    'Zniesienie zakazu wysyłania wiadomości.',
    'Zakaz wysyłania wiadomości.',
  ])
})

test('karczmarz wyrzuca z karczmy, wpuszcza z powrotem i czyta archiwum', async ({ game }) => {
  const innkeeper = await game.play({ roles: [RANK.gameMaster] })
  const drunk = await game.play()
  await drunk.goto('/tawerna')
  await drunk.page.getByLabel('Wiadomość', { exact: true }).fill(`Piwa dla ID ${drunk.id}!`)
  await drunk.page.getByRole('button', { name: 'Wyślij' }).click()
  await expect(drunk.page.getByText(`Piwa dla ID ${drunk.id}!`)).toBeVisible()

  await innkeeper.goto('/tawerna')
  await innkeeper.page.getByRole('link', { name: 'Archiwum' }).click()
  await expect(innkeeper.page.getByRole('heading', { name: 'Panel Karczmarza' })).toBeVisible()
  await expect(innkeeper.section('Archiwum karczmy')).toContainText(`Piwa dla ID ${drunk.id}!`)
  await innkeeper.page.getByLabel('Izba').selectOption('Dom czarnych płaszczy')
  await expect(innkeeper.section('Archiwum karczmy')).not.toContainText(`Piwa dla ID ${drunk.id}!`)
  await expect(innkeeper.page.getByRole('button', { name: 'Wyczyść karczmę' })).toHaveCount(0)

  await innkeeper.pickPlayer('Gracz', drunk)
  await innkeeper.page.getByLabel('Na ile dni').fill('2')
  await innkeeper.page.getByLabel('Przyczyna').fill('awantura')
  await innkeeper.act('Zablokuj', `Zablokowałeś wysyłanie wiadomości na czacie przez gracza ${drunk.name}.`)
  const { chatBans } = game.schema
  const bans = () => game.db.select().from(chatBans).where(eq(chatBans.playerId, drunk.id))
  expect(await bans()).toMatchObject([{ resets: 18, room: null, reason: 'awantura' }])
  const row = innkeeper.page.getByRole('row').filter({ hasText: drunk.name })
  await expect(row).toContainText('Wszędzie')
  await innkeeper.act('Odblokuj', 'Odblokowałeś wysyłanie wiadomości na czacie', { within: row })
  expect(await bans()).toEqual([])
  expect(await actionsOf(game, innkeeper)).toHaveLength(2)
})

test('władca czyta cudzą pocztę, ale nie pocztę osób wyżej postawionych', async ({ game }) => {
  const viceroy = await game.play({ roles: [RANK.viceroy] })
  const [writer, reader, admin] = [
    await game.createPlayer(),
    await game.createPlayer(),
    await game.createPlayer({ roles: [RANK.administrator] }),
  ]
  await sendMail(game.db, { from: writer.id, to: [reader.id], subject: 'Spisek', body: 'O północy.' })
  await sendMail(game.db, { from: writer.id, to: [admin.id], subject: 'Donos', body: 'To on.' })
  await viceroy.goto('/panel/poczta-gracza')
  await viceroy.pickPlayer('Gracz', writer)
  await expect(viceroy.section(`Rozmowy: ${writer.name}`).getByRole('row')).toHaveCount(3)
  await viceroy.page.getByRole('button', { name: 'Donos' }).click()
  await expect(viceroy.page.getByRole('alert')).toContainText('Ta osoba stoi wyżej od Ciebie.')
  await viceroy.page.getByRole('button', { name: 'Spisek' }).click()
  await expect(viceroy.section('Rozmowa: Spisek')).toContainText('O północy.')
  await viceroy.page.getByRole('button', { name: 'Zamknij rozmowę' }).click()
  await expect(viceroy.section('Rozmowa: Spisek')).toHaveCount(0)
  await viceroy.pickPlayer('Gracz', admin)
  await expect(viceroy.page.getByRole('alert')).toContainText('Ta osoba stoi wyżej od Ciebie.')
})
