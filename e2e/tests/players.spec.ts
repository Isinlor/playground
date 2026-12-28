import { and, eq, isNull } from 'drizzle-orm'
import { expect, type Game, PASSWORD, type Session, test, uniqueName } from '../support/fixtures.ts'

const { addReputation, dropVerification, listVerifications, onlinePlayers, takeVerification } = await import(
  '@orodlin/server/modules/players/service'
)
const { deleteCharacter } = await import('@orodlin/server/modules/account/service')
const { addValars } = await import('@orodlin/server/modules/pages/service')

const GAME_MASTER = 13
const ADVENTURER = 3

/** Wartość z listy „nazwa: wartość”. */
const value = (hero: Session, list: string, label: string) =>
  hero.page.getByLabel(list, { exact: true }).locator(`dt:text-is("${label}") + dd`)
const detail = (hero: Session, label: string) => value(hero, 'Dane mieszkańca', label)
const logsOf = (game: Game, playerId: number) =>
  game.db
    .select()
    .from(game.schema.logEntries)
    .where(eq(game.schema.logEntries.playerId, playerId))
    .orderBy(game.schema.logEntries.id)
const visitsOf = async (game: Game, playerId: number) => {
  const { profileVisits } = game.schema
  const [row] = await game.db.select().from(profileVisits).where(eq(profileVisits.playerId, playerId))
  return row?.visits ?? 0
}
async function foundTribe(game: Game, ownerId: number) {
  const { tribeMembers, tribeRanks, tribes } = game.schema
  const [tribe] = await game.db
    .insert(tribes)
    .values({ name: uniqueName('Klan'), tag: '[KL]', ownerId })
    .returning()
  const [rank] = await game.db
    .insert(tribeRanks)
    .values({ tribeId: tribe!.id, name: 'Wódz', tagSuffix: '*' })
    .returning()
  await game.db
    .insert(tribeMembers)
    .values({ playerId: ownerId, tribeId: tribe!.id, rankId: rank!.id, active: true })
  return tribe!
}

test('profil pokazuje dane, ekwipunek i zakładki innego gracza', async ({ game }) => {
  const [hero, victim] = [await game.play(), await game.createPlayer()]
  const other = await game.play({
    gender: 'female',
    race: 'elf',
    class: 'rogue',
    deity: 'anea',
    level: 7,
    maxHp: 90,
    hp: 0,
    location: 'ardulith',
    wins: 3,
    losses: 1,
    lastKilledId: victim.id,
    lastKilledName: victim.name,
    lastKilledById: 0,
    lastKilledByName: 'Zapomniany',
    contacts: { gg: '123456', tlen: 'elfka' },
    immune: true,
    frozenDays: 2,
  })
  await other.giveItem({ name: 'Skórzana zbroja', type: 'armor' }, { place: 'equipped' })
  await other.giveItem({ name: 'Puklerz', type: 'shield' }, { place: 'equipped' })
  const { profileSections, rogueDisguises } = game.schema
  await game.db.insert(rogueDisguises).values({ playerId: other.id, class: 'mage' })
  await game.db
    .insert(profileSections)
    .values([{ playerId: other.id, title: 'Historia', content: 'Urodziła się [b]w lesie[/b].', position: 1 }])
  const tribe = await foundTribe(game, other.id)
  await addReputation(game.db, other.id, 12, 'pomoc')
  await addValars(game.db, other.id, 5)

  await hero.goto(`/gracz/${other.id}`)
  const main = hero.page.getByRole('main')
  await expect(main.getByRole('heading', { name: `[KL]${other.name}* (${other.id})` })).toBeVisible()
  for (const [label, text] of Object.entries({
    'Miejsce pobytu': 'Agarakar',
    Rasa: 'Elf',
    Klasa: 'Mag',
    Płeć: 'Kobieta',
    'Stan cywilny': 'Panna',
    Wyznanie: 'Anea',
    Poziom: '7',
    Status: 'Martwy',
    Klan: tribe.name,
    'Ranga w klanie': 'Wódz',
    'Maksymalne PŻ': '90',
    Wyniki: '3/1 (75%)',
    'Ostatnio zabity': victim.name,
    'Ostatnio zabity przez': 'Zapomniany',
    Reputacja: '12',
    'Valary (aktualna era / wszystkie ery)': '5/5',
  })) {
    await expect(detail(hero, label), label).toHaveText(text)
  }
  // 7 za poziom, 18/40 za cechy na starcie i drobne ułamki za umiejętności.
  await expect(detail(hero, 'Punkty rankingowe')).toHaveText('7,48')
  await expect(main.getByText('była ubrana w Skórzana zbroja')).toContainText('w drugiej dłoni Puklerz')
  await expect(main.getByText('Konto zablokowane')).toBeVisible()
  await expect(main.getByText('Posiada immunitet')).toBeVisible()
  await expect(hero.section('Rangi').getByText('Mieszkanka')).toBeVisible()
  await expect(hero.section('Kontakt').getByRole('link', { name: '123456' })).toHaveAttribute(
    'href',
    'gg:123456',
  )
  await expect(hero.section('Historia').locator('strong, b')).toHaveText('w lesie')
  await expect(main.getByText('IP gracza')).toHaveCount(0)
  await expect(hero.page.getByRole('region', { name: 'Weryfikacja postaci' })).toHaveCount(0)

  await main.getByRole('link', { name: 'Napisz wiadomość' }).click()
  await expect(hero.page).toHaveURL(`/wiadomosci/nowa?do=${other.id}`)
  await hero.goto('/gracz/99999999')
  await expect(main.getByRole('alert')).toContainText('Nie ma takiego gracza.')
})

test('stan cywilny: od oświadczyn do wdowieństwa', async ({ game }) => {
  const [hero, husband] = [await game.play({ gender: 'female' }), await game.createPlayer()]
  const { marriages } = game.schema
  const expectStatus = async (playerId: number, text: string) => {
    await hero.goto(`/gracz/${playerId}`)
    await expect(detail(hero, 'Stan cywilny')).toHaveText(text)
  }
  const change = (values: Partial<typeof marriages.$inferInsert>) =>
    game.db.update(marriages).set(values).where(eq(marriages.partnerId, hero.id))
  await game.db.insert(marriages).values({ proposerId: husband.id, partnerId: hero.id })
  await expectStatus(hero.id, 'Panna')
  await expectStatus(husband.id, 'Kawaler')
  await change({ confirmedAt: new Date() })
  await expectStatus(hero.id, `Zaręczona z ${husband.name}`)
  await change({ marriedAt: new Date() })
  await expectStatus(husband.id, `Żonaty z ${hero.name}`)
  await detail(hero, 'Stan cywilny').getByRole('link', { name: hero.name }).click()
  await expect(detail(hero, 'Stan cywilny')).toHaveText(`Zamężna z ${husband.name}`)

  await game.db.transaction((tx) => deleteCharacter(tx, husband.id))
  await expectStatus(hero.id, `Wdowa po ${husband.name}`)
  await expect(detail(hero, 'Stan cywilny').getByRole('link')).toHaveCount(0)
})

test('licznik odwiedzin rośnie tylko od cudzych wizyt', async ({ game }) => {
  const [hero, other] = [await game.play(), await game.play()]
  await hero.goto(`/gracz/${other.id}`)
  await expect.poll(() => visitsOf(game, other.id)).toBe(1)
  await hero.page.reload()
  await expect.poll(() => visitsOf(game, other.id)).toBe(2)
  await other.goto(`/gracz/${other.id}`)
  await expect(other.page.getByText('Liczba odwiedzin: 2')).toBeVisible()
  await expect(other.section('Opcje')).toHaveCount(0)
  expect(await visitsOf(game, other.id)).toBe(2)
})

test('atak jest możliwy tylko w tym samym mieście i bez immunitetu', async ({ game }) => {
  const [hero, other] = [await game.play(), await game.createPlayer()]
  const { players } = game.schema
  const attack = hero.section('Opcje').getByRole('button', { name: 'Atak', exact: true })
  const expectAttack = async (possible: boolean) => {
    await hero.goto(`/gracz/${other.id}`)
    await expect(hero.section('Opcje').getByRole('link', { name: 'Napisz wiadomość' })).toBeVisible()
    await expect(attack).toHaveCount(possible ? 1 : 0)
  }
  await expectAttack(true)
  for (const change of [{ location: 'ardulith' }, { immune: true }, { frozenDays: 1 }] as const) {
    await game.db.update(players).set(change).where(eq(players.id, other.id))
    await expectAttack(false)
    await game.db
      .update(players)
      .set({ location: 'altara', immune: false, frozenDays: 0 })
      .where(eq(players.id, other.id))
  }
  await hero.set({ immune: true })
  await expectAttack(false)
  await hero.set({ immune: false, location: 'forest' })
  await game.db.update(players).set({ location: 'forest' }).where(eq(players.id, other.id))
  await expectAttack(false)
})

test('opis ekwipunku znika, gdy jedna ze stron go wyłączy', async ({ game }) => {
  const [hero, other] = [await game.play(), await game.createPlayer()]
  await hero.goto(`/gracz/${other.id}`)
  const outfit = hero.page.getByText('Kiedy ostatni raz widziałeś')
  await expect(outfit).toContainText('nie miał ubrania, o którym warto wspominać')
  await hero.set({ preferences: { showDescription: false } })
  await hero.page.reload()
  await expect(detail(hero, 'Rasa')).toHaveText('Człowiek')
  await expect(outfit).toHaveCount(0)
})

test('władze widzą adres IP i szukają po nim mieszkańców', async ({ game }) => {
  const [prince, first, second] = [
    await game.play({ roles: [5] }),
    await game.createPlayer({ lastIp: '203.0.113.7' }),
    await game.createPlayer({ lastIp: '203.0.113.7' }),
  ]
  await prince.goto(`/gracz/${first.id}`)
  await prince.page.getByRole('link', { name: '203.0.113.7' }).click()
  const rows = prince.page.getByRole('table', { name: 'Mieszkańcy' }).locator('tbody tr')
  await expect(rows).toHaveCount(2)
  await expect(rows.filter({ hasText: second.name })).toContainText('203.0.113.7')
  await prince.page.getByLabel('IP', { exact: true }).fill('203.0.*.8')
  await prince.page.getByRole('button', { name: 'Pokaż', exact: true }).click()
  await expect(prince.page.getByText('Brak wyników. Zmień kryteria wyszukiwania')).toBeVisible()

  const hero = await game.play()
  await hero.goto('/mieszkancy?ip=203.0.113.7')
  await expect(hero.page.getByRole('alert')).toContainText('Nie masz uprawnień do tego!')
})

test('spis mieszkańców: szukanie i sortowanie', async ({ game }) => {
  const hero = await game.play()
  const prefix = uniqueName('Zenon')
  for (const [suffix, race, level] of [
    ['a', 'dwarf', 2],
    ['b', 'elf', 9],
    ['c', 'human', 4],
  ] as const) {
    await game.createPlayer({ name: prefix + suffix, race, level })
  }
  await hero.goto('/mieszkancy')
  const table = hero.page.getByRole('table', { name: 'Mieszkańcy' })
  const names = table.locator('tbody tr td:nth-child(2)')
  await expect(names.first()).toBeVisible()
  await expect(table.getByRole('columnheader', { name: 'IP' })).toHaveCount(0)

  const name = hero.page.getByLabel('Imię', { exact: true })
  const show = hero.page.getByRole('button', { name: 'Pokaż', exact: true })
  await name.fill(prefix.toLowerCase())
  await show.click()
  await expect(hero.page.getByText('Brak wyników.')).toBeVisible()
  await name.fill(`${prefix.toLowerCase()}*`)
  await show.click()
  await expect(names).toHaveText(['a', 'b', 'c'].map((suffix) => prefix + suffix))
  await table.getByRole('button', { name: 'Rasa' }).click()
  // Według nazw: Człowiek, Elf, Krasnolud.
  await expect(names).toHaveText(['c', 'b', 'a'].map((suffix) => prefix + suffix))
  await table.getByRole('button', { name: 'Poziom' }).click()
  await expect(names).toHaveText(['a', 'c', 'b'].map((suffix) => prefix + suffix))
  await table.getByRole('button', { name: 'Poziom' }).click()
  await expect(names).toHaveText(['b', 'c', 'a'].map((suffix) => prefix + suffix))

  await hero.page.getByRole('button', { name: 'Resetuj' }).click()
  await hero.page.getByLabel('ID', { exact: true }).fill(String(hero.id))
  await show.click()
  await expect(names).toHaveText([hero.name])
  await names.getByRole('link').click()
  await expect(hero.page).toHaveURL(`/gracz/${hero.id}`)
})

test('spis mieszkańców i lista obecnych dzielą się na strony po 30 osób', async ({ game }) => {
  const hero = await game.play()
  const prefix = uniqueName('Tłum')
  const suffixes = [...'abcdef']
    .flatMap((first) => [...'abcdef'].map((second) => first + second))
    .slice(0, 31)
  for (const suffix of suffixes) {
    await game.createPlayer({ name: prefix + suffix, lastSeenAt: new Date() })
  }
  await hero.goto('/mieszkancy')
  await hero.page.getByLabel('Imię', { exact: true }).fill(`${prefix}*`)
  await hero.page.getByRole('button', { name: 'Pokaż', exact: true }).click()
  const residents = hero.page.getByRole('table', { name: 'Mieszkańcy' }).locator('tbody tr')
  await expect(residents.filter({ hasText: prefix })).toHaveCount(30)
  await hero.page.getByRole('button', { name: 'Strona 2' }).click()
  await expect(residents).toHaveCount(1)
  await expect(residents).toContainText(prefix + suffixes.at(-1))

  // Na skróconej liście w prawej kolumnie gracz zawsze widzi także siebie.
  const shortened = await onlinePlayers(game.db, { order: 'role', limit: 5, including: hero.id })
  expect(shortened).toHaveLength(5)
  expect(shortened.map((player) => player.id)).toContain(hero.id)

  await hero.goto('/online')
  const online = hero.page.getByRole('table', { name: 'Przemierzający krainę' }).locator('tbody tr')
  await expect(online).toHaveCount(30)
  const firstPage = await online.allTextContents()
  await hero.page.getByRole('button', { name: 'Strona 2' }).click()
  await expect(online.first()).not.toHaveText(firstPage[0]!)
  await hero.page.getByRole('button', { name: 'Pokaż wszystkich' }).click()
  await expect(online.filter({ hasText: prefix })).toHaveCount(31)
  await expect(hero.page.getByRole('button', { name: 'Strona 2' })).toHaveCount(0)
})

test('podanie o weryfikację fabularną i decyzje Mistrza Gry', async ({ game }) => {
  const [hero, master] = [await game.play({ gender: 'female' }), await game.play({ roles: [GAME_MASTER] })]
  await hero.goto(`/gracz/${hero.id}`)
  const late = await game.enter(hero.player)
  await late.goto(`/gracz/${hero.id}`)
  const button = 'Wyślij zgłoszenie o weryfikację'
  await expect(late.page.getByRole('button', { name: button })).toBeVisible()
  await hero.act(button, 'Zgłoszenie zostało wysłane', { confirm: true })
  await expect(hero.page.getByText('czeka na rozpatrzenie')).toBeVisible()
  await late.act(button, 'Wysłałaś już wcześniej zgłoszenie', { confirm: true })
  const notice = (await logsOf(game, master.id)).find((entry) => entry.body.includes(hero.name))
  expect(notice?.category).toBe('staff')
  expect(notice?.body).toContain('wysłał podanie o zweryfikowanie go pod względem fabularnym')

  await master.goto(`/gracz/${hero.id}`)
  const form = master.section('Weryfikacja postaci')
  await expect(form.getByText('czeka na weryfikację fabularną')).toBeVisible()
  const decide = async (accept: boolean, comment: string, message: string) => {
    await form.getByLabel('Postać fabularna').setChecked(accept)
    await form.getByLabel('Komentarz', { exact: true }).fill(comment)
    await master.act('Aktualizuj', message, { confirm: true })
  }
  await decide(false, '', 'Podaj powód odmowy.')
  await decide(false, 'Uzupełnij profil.', 'Aktualizacja postaci przeprowadzona została z powodzeniem.')
  await expect(form.getByText('czeka na weryfikację fabularną')).toHaveCount(0)
  await decide(false, 'Jeszcze raz.', 'nie jest fabularna i nie czeka na weryfikację')

  await hero.page.reload()
  await hero.act(button, 'Zgłoszenie zostało wysłane', { confirm: true })
  await decide(true, 'Piękny profil!', 'Aktualizacja postaci przeprowadzona została z powodzeniem.')
  await expect(master.section('Rangi').getByText('Awanturniczka')).toBeVisible()
  await expect(form.getByLabel('Postać fabularna')).toBeChecked()
  await decide(true, '', 'Ta postać jest już uznana za fabularną.')

  // Odebranie rangi głównej przywraca rangę domyślną.
  const { playerRoles } = game.schema
  const roleOf = (roleId: number) => and(eq(playerRoles.playerId, hero.id), eq(playerRoles.roleId, roleId))
  await game.db.update(playerRoles).set({ isMain: false }).where(eq(playerRoles.playerId, hero.id))
  await game.db.update(playerRoles).set({ isMain: true }).where(roleOf(ADVENTURER))
  await decide(false, 'Zmieniłaś imię na niefabularne.', 'z powodzeniem')
  await expect(master.section('Rangi').getByText('Awanturniczka')).toHaveCount(0)
  await expect(master.section('Rangi').locator('strong')).toHaveText('Mieszkanka')
  await decide(true, '', 'z powodzeniem')

  const bodies = (await logsOf(game, hero.id)).map((entry) => entry.body)
  expect(bodies).toEqual([
    expect.stringContaining('rozpatrzone negatywnie, z komentarzem:\nUzupełnij profil.'),
    expect.stringContaining('rozpatrzone pozytywnie, z komentarzem:\nPiękny profil!'),
    expect.stringContaining('cofnięto Tobie przydomek Awanturnika'),
    expect.stringContaining('Od tej pory należysz do grona Awanturników'),
  ])
})

test('zgłoszenie przejęte przez jednego Mistrza Gry nie jest rozpatrywane przez innych', async ({ game }) => {
  const [hero, master, rival] = [
    await game.createPlayer(),
    await game.play({ roles: [GAME_MASTER] }),
    await game.createPlayer({ roles: [GAME_MASTER] }),
  ]
  const { characterVerifications } = game.schema
  const [request] = await game.db.insert(characterVerifications).values({ playerId: hero.id }).returning()
  const change = (run: typeof takeVerification, verifierId: number) =>
    game.db.transaction((tx) => run(tx, request!.id, verifierId))
  expect(await change(takeVerification, rival.id)).toBe(true)
  expect(await change(takeVerification, master.id)).toBe(false)
  await master.goto(`/gracz/${hero.id}`)
  await master.page.getByLabel('Postać fabularna').check()
  await master.act('Aktualizuj', 'To zgłoszenie rozpatruje już inna osoba.', { confirm: true })

  expect(await change(dropVerification, master.id)).toBe(false)
  expect(await change(dropVerification, rival.id)).toBe(true)
  await master.act('Aktualizuj', 'z powodzeniem', { confirm: true })
  const { accepted } = await listVerifications(game.db)
  const decided = accepted.find((row) => row.player.id === hero.id)
  expect(decided?.verifier?.name).toBe(master.name)
  expect(
    await game.db
      .select()
      .from(characterVerifications)
      .where(and(eq(characterVerifications.playerId, hero.id), isNull(characterVerifications.decidedAt))),
  ).toEqual([])
  // Własnej postaci nikt sobie nie zweryfikuje.
  await master.goto(`/gracz/${master.id}`)
  await expect(master.page.getByRole('button', { name: 'Aktualizuj' })).toHaveCount(0)
})

test('statystyki własnej postaci', async ({ game }) => {
  const hero = await game.play({
    class: 'rogue',
    ap: 4,
    strength: 10,
    faith: 150,
    mana: 1,
    magic: 12,
    blessing: 'strength',
    blessingValue: 5,
    antidoteNutari: 20,
    resurrectionCharm: 3,
    wins: 2,
    losses: 3,
    logins: 8,
    lastKilledName: 'Ofiara',
    contacts: { skype: 'moj.skype' },
  })
  await hero.giveItem({ name: 'pierścień ucznia siły', type: 'ring', power: 7 }, { place: 'equipped' })
  await hero.goto('/statystyki')
  const stat = (label: string) => value(hero, 'Statystyki w grze', label)
  await expect(stat('AP')).toHaveText('4 Użyj')
  await expect(stat('Fałszywa klasa')).toContainText('Zmień')
  await expect(stat('Wyznanie')).toHaveText('Wybierz')
  await expect(stat('Siła')).toHaveText('10 (22)')
  await expect(stat('Zręczność')).toHaveText('3')
  await expect(stat('Punkty Magii')).toHaveText('1 Odpocznij')
  await expect(stat('Punkty Wiary')).toHaveText('150 Pomódl się')
  await expect(stat('Anty nutari')).toHaveText('20%')
  await expect(stat('Wskrzeszenie')).toHaveText('3')
  await expect(stat('Błogosławieństwo do siły')).toHaveText('+5')
  await expect(stat('Wyniki (wygrane/przegrane/wszystkie)')).toHaveText('2/3/5')
  await expect(stat('Ostatnio zabity')).toHaveText('Ofiara')
  await expect(value(hero, 'Umiejętności', 'Rzucanie czarów')).toHaveText('12')
  await expect(value(hero, 'Umiejętności', 'Przesilenie magiczne')).toHaveCount(0)
  const info = (label: string) => value(hero, 'Informacje', label)
  await expect(info('Logowań')).toHaveText('8')
  await expect(info('E-mail')).toHaveText(hero.player.email)
  await expect(info('Skype')).toHaveText('moj.skype')
  await expect(info('Klan')).toHaveText('brak')
  await expect(hero.page.getByRole('img', { name: 'Kliknij po więcej sygnatur' })).toBeVisible()
  await expect(stat('Ucieczki (udane/wszystkie)')).toHaveText('0/0')
  await expect(stat('Ciążąca kara w resetach')).toHaveCount(0)
  await game.db
    .insert(game.schema.rogueEscapes)
    .values({ playerId: hero.id, attempts: 5, successes: 2, rememberedResets: 4, unservedResets: 9 })
  await hero.page.reload()
  await expect(stat('Ucieczki (udane/wszystkie)')).toHaveText('2/5')
  await expect(stat('Straż pamięta ucieczkę jeszcze przez (w resetach)')).toHaveText('4')
  await expect(stat('Ciążąca kara w resetach')).toHaveText('9')
  // Znowu w lochu: straż już go ma.
  await hero.set({ location: 'jail' })
  await hero.page.reload()
  await expect(stat('Ucieczki (udane/wszystkie)')).toHaveText('2/5')
  await expect(stat('Ciążąca kara w resetach')).toHaveCount(0)
  await info('Ranga główna').getByRole('link', { name: 'Mieszkaniec' }).click()
  await expect(hero.page).toHaveURL('/konto/rangi')
})

test('lista obecnych: miejsce pobytu i opisy', async ({ game }) => {
  const hero = await game.play({ description: 'Szuka [b]drużyny[/b]', location: 'ardulith' })
  await hero.goto('/miasto')
  await expect(hero.page.getByRole('main').getByRole('heading', { level: 1 })).toBeVisible()
  await hero.goto('/online')
  await hero.page.getByRole('button', { name: 'Pokaż wszystkich' }).click()
  const row = hero.page
    .getByRole('table', { name: 'Przemierzający krainę' })
    .locator('tbody tr')
    .filter({ hasText: hero.name })
  await expect(row).toContainText('Przemierzający krainę')
  const { players } = game.schema
  await game.db.update(players).set({ lastPage: 'Miasto' }).where(eq(players.id, hero.id))
  await hero.page.getByRole('button', { name: 'Dziel na strony' }).click()
  await hero.page.getByRole('button', { name: 'Pokaż wszystkich' }).click()
  await hero.page.getByRole('main').getByRole('button', { name: 'Pokaż opisy' }).click()
  await expect(row.getByText('Szuka drużyny')).toBeVisible()
  await expect(row).toContainText('Mieszkaniec')
  await hero.page.reload()
  await expect(hero.page.getByRole('main').getByRole('button', { name: 'Ukryj opisy' })).toBeVisible()
})

test('dymek przy graczu w prawej kolumnie', async ({ game }) => {
  const hero = await game.play({ race: 'gnome', hp: 0, description: 'Szuka guza' })
  await addReputation(game.db, hero.id, 31, 'dobre rady')
  await hero.goto('/statystyki')
  const panel = hero.section('W krainie')
  const link = panel.getByRole('link', { name: hero.name })
  await expect(panel.getByRole('tooltip')).toHaveCount(0)
  await link.hover()
  const tooltip = panel.getByRole('tooltip')
  for (const text of ['Ranga: Mieszkaniec', 'Rasa: Gnom', 'Status: Martwy', 'Reputacja: 31']) {
    await expect(tooltip).toContainText(text)
  }
  await panel.getByRole('button', { name: 'Z opisami' }).click()
  await expect(panel.getByText('Szuka guza')).toBeVisible()
  await panel.getByRole('button', { name: 'Bez opisów' }).click()
  await expect(panel.getByText('Szuka guza')).toHaveCount(0)

  await hero.set({ preferences: { tooltips: false } })
  await hero.page.reload()
  await link.hover()
  await expect(panel.getByRole('tooltip')).toHaveCount(0)
  await panel.getByRole('link', { name: 'Pełna lista' }).click()
  await expect(hero.page).toHaveURL('/online')
})

test('sala audiencyjna wymienia osoby pełniące funkcje', async ({ game }) => {
  const [hero, judge, dame] = [
    await game.play(),
    await game.createPlayer({ roles: [8] }),
    await game.createPlayer({ roles: [20], gender: 'female' }),
  ]
  await hero.goto('/wladze')
  const group = (kind: string, name: string) => hero.section(kind).getByRole('article', { name, exact: true })
  await expect(
    group('Rangi funkcyjne', 'Sędziowie Sądu Najwyższego').getByRole('link', { name: judge.name }),
  ).toBeVisible()
  await expect(group('Rangi honorowe', 'Damy i Rycerze').getByRole('link', { name: dame.name })).toBeVisible()
  await expect(hero.page.getByRole('main').getByRole('link', { name: hero.name })).toHaveCount(0)
})

test('osiągnięcia własne, cudze i całej krainy', async ({ game }) => {
  const { playerAchievements } = game.schema
  const [hero, other] = [
    await game.play({ strength: 900.7, wins: 5, frozenDays: 0 }),
    await game.createPlayer(),
  ]
  await game.db.insert(playerAchievements).values([
    { playerId: hero.id, key: 'strength_1' },
    { playerId: other.id, key: 'strength_1' },
  ])
  await hero.goto('/osiagniecia')
  await expect(hero.page.getByRole('main')).toContainText('Moje osiągnięcia (1/85)')
  await hero.page.getByRole('link', { name: 'Moje osiągnięcia' }).click()
  const strength = hero.section('Statystyki').getByRole('article', { name: 'Siła', exact: true })
  await expect(strength.getByText('Data otrzymania:')).toHaveCount(1)
  await expect(strength.getByRole('meter', { name: 'Bajceps' })).toHaveText('900 / 1 600')
  await expect(hero.page.getByRole('meter', { name: 'PvP I', exact: true })).toHaveText('5 / 250')

  await strength.getByRole('link', { name: 'Silniejszy zawsze ma rację' }).click()
  const main = hero.page.getByRole('main')
  await expect(main.getByText('Postęp krainy w odblokowaniu osiągnięcia')).toBeVisible()
  const owners = hero.section('Gracze, którzy odblokowali osiągnięcie')
  await expect(owners.getByRole('listitem').filter({ hasText: other.name })).toBeVisible()
  await main.getByRole('link', { name: 'Wróć do statystyk globalnych' }).click()
  const land = main.getByRole('list', { name: 'Osiągnięcia krainy' }).getByRole('listitem')
  await expect(land).toHaveCount(85)
  await expect(land.first()).toContainText('%')
  await main.getByRole('link', { name: 'Grafen' }).click()
  await expect(main.getByText('Nikt jeszcze nie zdobył tego osiągnięcia.')).toBeVisible()

  await hero.goto(`/gracz/${other.id}`)
  await detail(hero, 'Osiągnięcia').getByRole('link', { name: '1/85' }).click()
  await expect(main.getByText('Przeglądasz osiągnięcia gracza')).toContainText(other.name)
  await expect(main.getByText('Data otrzymania:')).toHaveCount(1)
  await expect(main.getByRole('meter')).toHaveCount(0)
  for (const [path, message] of [
    ['/osiagniecia/krainy/nie_ma', 'Nie ma takiego osiągnięcia.'],
    ['/osiagniecia/gracz/99999999', 'Nie ma takiego gracza.'],
  ] as const) {
    await hero.goto(path)
    await expect(main.getByRole('alert')).toContainText(message)
  }
})

test('reputacja: ranking, lista zasług i polecanie gry', async ({ game }) => {
  const [hero, other] = [await game.play(), await game.createPlayer()]
  await addReputation(game.db, other.id, 700_000, 'wieczór [b]poezji[/b]')
  await addReputation(game.db, other.id, 2, 'zgłoszenie błędu')
  await hero.goto('/reputacja')
  const ranking = hero.section('Zasłużeni').getByRole('listitem')
  await expect(ranking.first()).toContainText(`${other.name} (${other.id}) – 700 002 punkty`)
  await ranking.first().getByRole('link', { name: 'Pokaż listę zasług' }).click()
  const history = hero.page.getByRole('list', { name: 'Lista zasług' }).getByRole('listitem')
  await expect(history).toHaveText([
    /^\s*Przyznano 2 punkty za:\s+zgłoszenie błędu/,
    /^\s*Przyznano 700 000 punktów za:\s+wieczór poezji/,
  ])
  await hero.page.getByRole('link', { name: 'Wróć do listy zasłużonych' }).click()
  const link = await hero.page.getByLabel('Twój odnośnik').inputValue()
  expect(link).toContain(`/rejestracja?polecil=${hero.id}`)
  await expect(hero.section('Centrum poleconych')).toContainText('zapisało się 0 osób')

  const guest = await game.guest()
  await guest.goto(new URL(link).pathname + new URL(link).search)
  const name = uniqueName('Polecony')
  await guest.getByLabel('Imię postaci').fill(name)
  await guest.getByLabel('E-mail').fill(`${name.toLowerCase()}@example.test`)
  await guest.getByLabel('Hasło', { exact: true }).fill(PASSWORD)
  await guest.getByLabel('Potwierdź hasło').fill(PASSWORD)
  await guest.getByLabel(/Zapoznałem/).check()
  await guest.getByRole('button', { name: 'Rejestracja' }).click()
  await expect.poll(async () => (await hero.row()).referrals).toBe(1)
  await hero.page.reload()
  await expect(hero.section('Centrum poleconych')).toContainText('zapisała się 1 osoba')
  await hero.goto(`/reputacja/${hero.id}`)
  await expect(hero.page.getByText('nie otrzymała jeszcze żadnych punktów')).toBeVisible()
})
