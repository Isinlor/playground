import { existsSync } from 'node:fs'
import { join } from 'node:path'
import { and, eq } from 'drizzle-orm'
import { SERVER_ENV } from '../env.ts'
import { expect, type Game, PASSWORD, type Session, test, uniqueName } from '../support/fixtures.ts'

/** Najmniejszy obrazek PNG; `size` udaje inną szerokość zapisaną w nagłówku. */
function png(size = 1): Buffer {
  const bytes = Buffer.from(
    'iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mNk+M9QDwADhgGAWjR9awAAAABJRU5ErkJggg==',
    'base64',
  )
  bytes.writeUInt32BE(size, 16)
  return bytes
}
const uploaded = (avatar: string | null) => join(SERVER_ENV.UPLOAD_DIR, avatar!.replace('/uploads/', ''))

/** Odnośnik z ostatniego listu wysłanego na podany adres. */
async function linkFor(game: Game, email: string): Promise<string> {
  const letter = (await game.mailTo(email)).at(-1)
  const url = /https?:\/\/\S+/.exec(letter?.text ?? '')?.[0]
  if (!url) throw new Error(`Brak odnośnika w liście do ${email}`)
  const { pathname, search } = new URL(url)
  return pathname + search
}
const links = (hero: Session) => hero.page.getByRole('complementary', { name: 'Postać' })

test('menu opcji konta prowadzi do wszystkich ustawień', async ({ game }) => {
  const hero = await game.play({ race: null, class: null, homeland: null })
  await hero.goto('/konto')
  const options = hero.page.getByRole('main').getByRole('link')
  await expect(options).toHaveCount(18)
  const paths = await options.evaluateAll((anchors) => anchors.map((a) => a.getAttribute('href')!))
  for (const path of paths.filter((href) => href.startsWith('/konto/'))) {
    await hero.goto(path)
    await expect(hero.page.getByRole('main').getByRole('heading', { level: 1 })).toBeVisible()
    await expect(hero.page.getByRole('main').getByRole('alert')).toHaveCount(0)
  }
})

test('zmiana imienia', async ({ game }) => {
  const [hero, other] = [await game.play(), await game.createPlayer()]
  await hero.goto('/konto/imie')
  const name = hero.page.getByLabel('Nowe imię')
  await expect(name).toHaveValue(hero.name)
  await hero.act('Zmień', 'Postać już nosi to imię')
  await name.fill('małą literą')
  await hero.act('Zmień', 'Niepoprawne imię')
  await name.fill(other.name)
  await hero.act('Zmień', 'Ktoś już wybrał takie imię')
  await name.fill('Admin')
  await hero.act('Zmień', 'To imię jest zastrzeżone')
  const chosen = uniqueName('Nowe')
  await name.fill(chosen)
  await hero.act('Zmień', `Zmieniłeś imię na ${chosen}`)
  await expect(links(hero).getByRole('heading', { name: chosen })).toBeVisible()
  const { nameChanges } = game.schema
  const history = await game.db.select().from(nameChanges).where(eq(nameChanges.playerId, hero.id))
  expect(history).toMatchObject([{ oldName: hero.name, newName: chosen, changedById: null }])
})

test('zmiana hasła wylogowuje inne urządzenia', async ({ game }) => {
  const hero = await game.play()
  const elsewhere = await game.enter(hero.player)
  await hero.goto('/konto/haslo')
  const change = async (current: string, password: string, message: string) => {
    await hero.page.getByLabel('Obecne hasło').fill(current)
    await hero.page.getByLabel('Nowe hasło', { exact: true }).fill(password)
    await hero.page.getByLabel('Powtórz nowe hasło').fill(password)
    await hero.act('Zmień', message)
  }
  await change('zle-haslo1', 'nowe-haslo2', 'Niepoprawne stare hasło!')
  await change(PASSWORD, 'bezcyfry', 'W haśle brakuje cyfry')
  await hero.page.getByLabel('Powtórz nowe hasło').fill('cos-innego3')
  await expect(hero.page.getByText('Wpisane hasła się nie zgadzają')).toBeVisible()
  await expect(hero.page.getByRole('button', { name: 'Zmień', exact: true })).toBeDisabled()
  await change(PASSWORD, 'nowe-haslo2', 'Hasło zostało zmienione')
  await elsewhere.goto('/konto')
  await expect(elsewhere.page).toHaveURL(/\/logowanie/)

  await elsewhere.page.getByLabel('E-mail').fill(hero.player.email)
  await elsewhere.page.getByLabel('Hasło').fill('nowe-haslo2')
  await elsewhere.page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(elsewhere.page).toHaveURL(/\/konto/)
})

test('zmiana adresu e-mail wymaga hasła i potwierdzenia', async ({ game }) => {
  const [hero, other] = [await game.play(), await game.createPlayer()]
  const address = `${uniqueName().toLowerCase()}@example.test`
  await hero.goto('/konto/kontakt')
  const change = async (email: string, password: string, message: string) => {
    await hero.page.getByLabel('Nowy adres e-mail').fill(email)
    await hero.page.getByLabel('Hasło do gry').fill(password)
    await hero.act('Zmień adres', message)
  }
  await change('zly-adres', PASSWORD, 'Nieprawidłowy adres email')
  await change('ktos@gmial.com', PASSWORD, 'Czy chodziło Ci o: ktos@gmail.com?')
  await change(address, 'zle-haslo1', 'Niepoprawne hasło!')
  await change(other.email, PASSWORD, 'Ktoś już posiada taki adres e-mail')
  await change(address, PASSWORD, 'odbierz z nowego adresu wysłany do Ciebie list')
  expect((await hero.row()).email).toBe(hero.player.email)

  const link = await linkFor(game, address)
  const guest = await game.guest()
  await guest.goto(link)
  await guest.getByRole('button', { name: 'Zmień adres e-mail' }).click()
  await expect(guest.getByTestId('flash')).toContainText('Adres e-mail został zmieniony')
  expect((await hero.row()).email).toBe(address)
  await guest.goto(link)
  await guest.getByRole('button', { name: 'Zmień adres e-mail' }).click()
  await expect(guest.getByTestId('flash')).toContainText('Odnośnik wygasł albo został już użyty')
})

test('identyfikatory komunikatorów', async ({ game }) => {
  const number = String(Date.now())
  const [hero, other] = [await game.play(), await game.createPlayer({ contacts: { gg: `${number}1` } })]
  await hero.goto('/konto/kontakt')
  const save = async (kind: string, value: string, message: string) => {
    await hero.page.getByLabel('Komunikator', { exact: true }).selectOption(kind)
    await hero.page.getByLabel('Identyfikator').fill(value)
    await hero.act('Zapisz identyfikator', message)
  }
  await save('GG', 'abc', 'Numer GG składa się z samych cyfr')
  await save('GG', other.contacts.gg!, 'Ktoś już posiada taki identyfikator')
  await save('GG', number, 'Zmieniłeś identyfikator komunikatora GG')
  await save('Skype', '', 'Identyfikator: to pole nie może być puste')
  await save('Skype', 'wedrowiec', 'Zmieniłeś identyfikator komunikatora Skype')
  await hero.act('Usuń GG', 'Usunąłeś informację o komunikatorze')
  expect((await hero.row()).contacts).toEqual({ skype: 'wedrowiec' })
})

test('awatar: wgranie, podmiana i usunięcie', async ({ game }) => {
  const hero = await game.play({ avatar: 'default/human_m.png' })
  await hero.goto('/konto/awatar')
  await hero.act('Wyślij', 'Nie wybrałeś pliku!')
  const send = async (name: string, buffer: Buffer, message: string) => {
    await hero.page.getByLabel('Obraz z dysku').setInputFiles({ name, mimeType: 'image/png', buffer })
    await hero.act('Wyślij', message)
  }
  await send('wirus.png', Buffer.from('<script>alert(1)</script>'), 'Zły typ pliku!')
  await send('duzy.png', Buffer.concat([png(), Buffer.alloc(31 * 1024)]), 'Plik jest za duży')
  await send('szeroki.png', png(5000), 'Obrazek może mieć najwyżej 800')
  await expect(hero.page.getByRole('button', { name: 'Usuń awatar' })).toHaveCount(0)

  await send('twarz.png', png(), 'Awatar został załadowany!')
  const first = (await hero.row()).avatar
  expect(first).toMatch(/^\/uploads\/awatary\/.+\.png$/)
  await expect(hero.page.getByAltText('Obecny awatar')).toHaveAttribute('src', first!)
  await send('druga.png', png(), 'Awatar został załadowany!')
  const second = (await hero.row()).avatar
  expect(existsSync(uploaded(first))).toBe(false)
  expect(existsSync(uploaded(second))).toBe(true)

  await hero.act('Usuń awatar', 'Awatar został usunięty', { confirm: true })
  expect(existsSync(uploaded(second))).toBe(false)
  expect((await hero.row()).avatar).toBe('default/human_m.png')

  const guest = await game.guest()
  const refused = await guest.request.post('/api/konto/awatar')
  expect(refused.status()).toBe(401)
})

test('reset postaci potwierdzany z listu e-mail', async ({ game }) => {
  const { jailSentences, playerSpells, spells } = game.schema
  const hero = await game.play({
    level: 12,
    strength: 90,
    mining: 33,
    gold: 777,
    age: 40,
    immune: true,
    wins: 4,
  })
  const [spell] = await game.db.select().from(spells).limit(1)
  await game.db.insert(playerSpells).values({ playerId: hero.id, spellId: spell!.id })
  const sword = await hero.giveItem({ name: 'Stary miecz', type: 'weapon', power: 4 }, { place: 'equipped' })
  await game.db.insert(jailSentences).values({
    playerId: hero.id,
    verdict: 'test',
    duration: 3,
    baseDuration: 3,
    arrestedAt: 'altara',
  })
  await hero.goto('/konto/reset')
  const message = 'został wysłany list z prośbą o potwierdzenie resetu postaci'
  await hero.act('Resetuj postać', message, { confirm: true })
  await hero.goto(await linkFor(game, hero.player.email))
  await hero.act('Anuluj reset', 'Próba resetu została anulowana')
  expect((await hero.row()).level).toBe(12)

  await hero.goto('/konto/reset')
  await hero.act('Resetuj postać', message, { confirm: true })
  const link = await linkFor(game, hero.player.email)
  const guest = await game.guest()
  await guest.goto(link)
  await expect(guest.getByText(`Za chwilę ${hero.name} zacznie wszystko od nowa`)).toBeVisible()
  await guest.getByRole('button', { name: 'Zresetuj postać' }).click()
  await expect(guest.getByTestId('flash')).toContainText('Postać została zresetowana')
  expect(await hero.row()).toMatchObject({
    name: hero.name,
    level: 1,
    strength: 3,
    mining: 0.01,
    attack: 0.001,
    gold: 777,
    age: 40,
    immune: false,
    wins: 0,
    race: null,
    class: null,
    homeland: null,
  })
  const { items } = game.schema
  const [kept] = await game.db.select().from(items).where(eq(items.ownerId, hero.id))
  expect(kept).toMatchObject({ id: sword.id, place: 'backpack' })
  expect(await game.db.$count(playerSpells, eq(playerSpells.playerId, hero.id))).toBe(0)
  expect(await game.db.$count(jailSentences, eq(jailSentences.playerId, hero.id))).toBe(0)
  await guest.goto(link)
  await expect(guest.getByText('Nie ma takiego zgłoszenia')).toBeVisible()
  await hero.goto('/miasto')
  await expect(hero.page).toHaveURL('/kreator-postaci')
})

test('pełny reset przez władze zabiera majątek', async ({ game }) => {
  const { resetCharacter } = await import('@orodlin/server/modules/account/service')
  const hero = await game.play({ gold: 5, bank: 900_000, resources: { mithril: 900, steel: 70 } })
  await hero.giveItem({ name: 'Topór', type: 'weapon', power: 4 })
  await game.db.transaction((tx) => resetCharacter(tx, hero.id, { hard: true }))
  expect(await hero.row()).toMatchObject({ gold: 10_000, bank: 0 })
  expect(await hero.resources()).toMatchObject({ mithril: 50, pine: 50, steel: 0 })
  const { items } = game.schema
  expect(await game.db.$count(items, eq(items.ownerId, hero.id))).toBe(0)
})

test('immunitet tylko dla rzemieślników, a rezygnacja osłabia', async ({ game }) => {
  const [hero, warrior] = [
    await game.play({ class: 'artisan', strength: 100, agility: 10 }),
    await game.play(),
  ]
  await warrior.goto('/konto/immunitet')
  await expect(warrior.page.getByText('nie możesz posiadać immunitetu')).toBeVisible()
  await expect(warrior.page.getByRole('button', { name: 'Weź immunitet' })).toHaveCount(0)

  await hero.goto('/konto/immunitet')
  await hero.act('Weź immunitet', 'Od tej chwili posiadasz immunitet', { confirm: true })
  expect((await hero.row()).immune).toBe(true)
  await hero.act('Zdejmij immunitet', 'Immunitet został zdjęty', { confirm: true })
  expect(await hero.row()).toMatchObject({ immune: false, strength: 75, agility: 7.5, speed: 2.25 })
})

test('zamrożenie konta wylogowuje na podany czas', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/konto/zamrozenie')
  const days = hero.page.getByLabel('Na ile dni chcesz zablokować konto')
  await days.fill('22')
  await hero.act('Zablokuj', 'Podałeś zbyt długi okres blokady', { confirm: true })
  await days.fill('5')
  await hero.act('Zablokuj', 'Zablokowałeś swoje konto na okres 5 dni', { confirm: true })
  expect((await hero.row()).frozenDays).toBe(5)
  await hero.goto('/logowanie')
  await hero.page.getByLabel('E-mail').fill(hero.player.email)
  await hero.page.getByLabel('Hasło').fill(PASSWORD)
  await hero.page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(hero.flash).toContainText('nieaktywne jeszcze przez 5 dni')
})

test('usunięcie konta oddaje klan najstarszemu członkowi', async ({ game }) => {
  const { players, tribeMembers, tribes } = game.schema
  const [hero, heir, rookie] = [await game.play(), await game.play(), await game.createPlayer()]
  const [tribe] = await game.db
    .insert(tribes)
    .values({ name: uniqueName('Klan'), ownerId: hero.id })
    .returning()
  const joined = (daysAgo: number) => new Date(Date.now() - daysAgo * 86_400_000)
  await game.db.insert(tribeMembers).values([
    { playerId: hero.id, tribeId: tribe!.id, active: true, joinedAt: joined(30) },
    { playerId: rookie.id, tribeId: tribe!.id, active: true, joinedAt: joined(1) },
    { playerId: heir.id, tribeId: tribe!.id, active: true, joinedAt: joined(9) },
  ])
  await hero.goto('/konto/usuniecie')
  await hero.page.getByLabel('Hasło do gry').fill('zle-haslo1')
  await hero.act('Usuń konto', 'Niepoprawne hasło!', { confirm: true })
  await hero.page.getByLabel('Hasło do gry').fill(PASSWORD)
  await hero.act('Usuń konto', 'Twoje konto zostało usunięte', { confirm: true })
  expect(await game.db.$count(players, eq(players.id, hero.id))).toBe(0)
  const [left] = await game.db.select().from(tribes).where(eq(tribes.id, tribe!.id))
  expect(left!.ownerId).toBe(heir.id)
  await heir.goto('/dziennik')
  await expect(heir.page.getByText('Od tej chwili Ty dowodzisz klanem')).toBeVisible()

  // Ostatni członek zabiera klan ze sobą.
  const { deleteCharacter } = await import('@orodlin/server/modules/account/service')
  await game.db.transaction(async (tx) => {
    await deleteCharacter(tx, rookie.id)
    await deleteCharacter(tx, heir.id)
  })
  expect(await game.db.$count(tribes, eq(tribes.id, tribe!.id))).toBe(0)
})

test('dodatkowe opcje zmieniają wygląd gry', async ({ game }) => {
  const [hero, friend] = [await game.play(), await game.play()]
  await hero.goto('/konto/opcje')
  const vitals = hero.page.getByRole('region', { name: 'Stan postaci' })
  await expect(vitals.locator('.meter')).toHaveCount(2)
  const { addLog } = await import('@orodlin/server/core/log')
  const toast = hero.page.getByRole('region', { name: 'Powiadomienie' })
  await expect(vitals).toBeVisible()
  await addLog(game.db, hero.id, 'Pierwsza wieść')
  await expect(toast.getByRole('link', { name: '1 nowy wpis w dzienniku' })).toBeVisible()
  await toast.getByRole('button', { name: 'Zamknij' }).click()
  await expect(toast).toHaveCount(0)

  await hero.page.getByLabel('Wysyłanie przebiegu walki na pocztę, jeśli atakujesz').check()
  await hero.page.getByLabel('Wyświetlanie graficznych pasków').uncheck()
  await hero.page.getByLabel('Wyskakujące powiadomienia o wpisach do dziennika').uncheck()
  await hero.act('Zapisz opcje', 'Dodatkowe opcje zostały zapisane')
  await expect(vitals.locator('.meter')).toHaveCount(0)
  await expect(vitals.getByRole('meter', { name: 'Zdrowie' })).toHaveText('15 / 15')
  expect((await hero.row()).preferences).toMatchObject({
    logAttacks: true,
    logDefences: false,
    graphBars: false,
    notifyLog: false,
    notifyMail: true,
  })

  await addLog(game.db, hero.id, 'Druga wieść')
  await expect(hero.page.getByTestId('unread-log')).toHaveText('2')
  await expect(toast).toHaveCount(0)
  await friend.goto(`/wiadomosci/nowa?do=${hero.id}`)
  await friend.page.getByLabel('Temat').fill('Halo')
  await friend.page.getByRole('textbox', { name: 'Treść' }).fill('Jesteś tam?')
  await friend.act('Napisz', 'Wiadomość wysłana')
  await expect(toast.getByRole('link', { name: '1 nowy list' })).toBeVisible()
})

test('zakładki menu poziomego', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/konto/zakladki')
  const menu = hero.page.getByRole('navigation', { name: 'Menu główne' }).getByRole('listitem')
  const row = (name: string) => hero.page.getByRole('row', { name })
  await expect(menu).toHaveCount(7)
  await hero.page.getByLabel('Nowa zakładka').selectOption('Dziennik')
  await hero.act('Dodaj zakładkę', 'Limit wynosi 7')
  await hero.act('Usuń', 'Zakładka usunięta pomyślnie', { within: row('Arena Walk') })
  await expect(menu).toHaveCount(6)
  await hero.page.getByLabel('Nowa zakładka').selectOption('Dziennik')
  await hero.act('Dodaj zakładkę', 'Zakładka dodana pomyślnie')
  await expect(menu.last()).toHaveText('Dziennik')
  await hero.act('W lewo', 'Zakładki zaktualizowane pomyślnie', { within: row('Dziennik') })
  await expect(menu.nth(5)).toHaveText('Dziennik')
  await hero.act('W prawo', 'Zakładki zaktualizowane pomyślnie', { within: row('Dziennik') })
  await expect(menu.last()).toHaveText('Dziennik')
  await hero.act('Przywróć domyślne zakładki', 'Zakładki zaktualizowane pomyślnie')
  await expect(menu.last()).toHaveText('Arena Walk')
})

test('własne odnośniki w menu', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/konto/odnosniki')
  const mine = hero.page.getByRole('heading', { name: 'Własne odnośniki', level: 2 }).locator('../..')
  const save = async (button: string, url: string, label: string, message: string) => {
    await hero.page.getByLabel('Adres').fill(url)
    await hero.page.getByLabel('Nazwa').fill(label)
    await hero.act(button, message)
  }
  await save('Dodaj odnośnik', '', 'Pusty', 'Wypełnij wszystkie pola!')
  await save('Dodaj odnośnik', 'javascript:alert(1)', 'Zły', 'Podaj ścieżkę w grze')
  await save('Dodaj odnośnik', '/kasyno', 'Hazard', 'Dodałeś odnośnik do menu')
  await save('Dodaj odnośnik', '/kasyno', 'Drugi raz', 'Masz już taki odnośnik')
  await save('Dodaj odnośnik', 'https://example.test/', 'Strona klanu', 'Dodałeś odnośnik do menu')
  await expect(mine.getByRole('link')).toHaveText(['Hazard', 'Strona klanu'])

  const row = (name: string) => hero.page.getByRole('row', { name })
  await hero.act('Wyżej', 'Zmieniłeś kolejność odnośników', { within: row('Strona klanu') })
  await expect(mine.getByRole('link')).toHaveText(['Strona klanu', 'Hazard'])
  await row('Hazard').getByRole('button', { name: 'Edytuj' }).click()
  await expect(hero.page.getByLabel('Adres')).toHaveValue('/kasyno')
  await hero.page.getByRole('button', { name: 'Anuluj' }).click()
  await row('Hazard').getByRole('button', { name: 'Edytuj' }).click()
  await save('Zapisz odnośnik', '/portal', 'Brama', 'Zmieniłeś odnośnik w menu')
  await expect(mine.getByRole('link')).toHaveText(['Strona klanu', 'Brama'])
  await hero.act('Skasuj', 'Usunąłeś odnośnik z menu', { within: row('Strona klanu') })
  expect((await hero.row()).preferences.links).toEqual([{ url: '/portal', label: 'Brama' }])
})

test('opis postaci', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/konto/opis')
  await hero.page.getByLabel('Twój opis').fill('Szukam <b>smoka</b>')
  await hero.act('Zmień', 'Zmieniłeś poprzedni opis na: Szukam <b>smoka</b>')
  expect((await hero.row()).description).toBe('Szukam <b>smoka</b>')
  await hero.page.getByLabel('Twój opis').fill('')
  await hero.act('Zmień', 'Usunąłeś swój opis')
})

test('wybór głównej rangi', async ({ game }) => {
  const { playerRoles } = game.schema
  const hero = await game.play({ roles: [12] })
  await hero.goto('/konto/rangi')
  await expect(hero.page.getByText('Artysta (główna)')).toBeVisible()
  await hero.act('Zmień na główną', 'Zmieniłeś główną rangę', {
    within: hero.page.getByRole('listitem').filter({ hasText: 'Mieszkaniec' }),
  })
  await expect(hero.page.getByText('Mieszkaniec (główna)')).toBeVisible()
  const main = await game.db
    .select()
    .from(playerRoles)
    .where(and(eq(playerRoles.playerId, hero.id), eq(playerRoles.isMain, true)))
  expect(main).toMatchObject([{ roleId: 2 }])
})

test('zakładki profilu', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/konto/profil')
  const title = hero.page.getByLabel('Nazwa zakładki')
  const content = hero.page.getByRole('textbox', { name: 'Treść' })
  const add = async (name: string, text: string, message: string) => {
    await title.fill(name)
    await content.fill(text)
    await hero.act('Dodaj zakładkę', message)
  }
  await add('', 'cokolwiek', 'Zakładka: to pole nie może być puste')
  await add('Historia', '[b]Dawno temu[/b] w kurwa lesie', 'Dodałeś nową zakładkę profilu')
  await add('Przyjaciele', 'Nie mam', 'Dodałeś nową zakładkę profilu')
  const names = hero.page.getByRole('table', { name: 'Zakładki profilu' }).locator('tbody td:first-child')
  await expect(names).toHaveText(['Historia', 'Przyjaciele'])

  const row = (name: string) => hero.page.getByRole('row', { name })
  await row('Historia').getByRole('button', { name: 'Edytuj' }).click()
  await expect(content).toHaveValue('[b]Dawno temu[/b] w [kwiatek] lesie')
  await title.fill('Moja historia')
  await hero.act('Zapisz', 'Nowy profil został zapisany!')
  await expect(names).toHaveText(['Moja historia', 'Przyjaciele'])

  await hero.page.getByLabel('Pierwsza zakładka').selectOption('Moja historia')
  await hero.page.getByLabel('Druga zakładka').selectOption('Moja historia')
  await hero.act('Zamień', 'Wybierz dwie różne zakładki')
  await hero.page.getByLabel('Druga zakładka').selectOption('Przyjaciele')
  await hero.act('Zamień', 'Zakładki zostały zamienione miejscami')
  await expect(names).toHaveText(['Przyjaciele', 'Moja historia'])
  await hero.act('Usuń', 'Usunąłeś zakładkę profilu', { confirm: true, within: row('Przyjaciele') })
  await expect(names).toHaveText(['Moja historia'])
})

test('sygnatury pokazują aktualne dane postaci', async ({ game }) => {
  const rogue = await game.play({ class: 'rogue', level: 7, age: 12 })
  await rogue.goto('/konto/sygnatury')
  for (const style of ['Ognisko', 'Noc', 'Las']) {
    const image = rogue.page.getByAltText(`Sygnatura: ${style}`)
    await expect(image).toHaveJSProperty('naturalWidth', 300)
  }
  const address = await rogue.section('Noc').getByLabel('URL').inputValue()
  expect(await rogue.section('Noc').getByLabel('HTML').inputValue()).toContain(`<img src="${address}"`)
  const response = await rogue.page.request.get(address)
  expect(response.headers()['content-type']).toContain('image/svg+xml')
  expect(response.headers()['cross-origin-resource-policy']).toBe('cross-origin')
  const image = await response.text()
  expect(image).toContain(`${rogue.name} (${rogue.id})`)
  expect(image).toContain('Poziom 7. Wiek 12.')
  expect((await rogue.page.request.get('/podpis/999999999')).status()).toBe(404)
  expect((await rogue.page.request.get(`/podpis/${rogue.id}?styl=9`)).status()).toBe(400)
})

test('zgłoszenie błędu trafia do budowniczych', async ({ game }) => {
  const [hero, builder] = [await game.play(), await game.play({ roles: [11] })]
  await hero.goto('/konto/blad')
  await hero.page.getByLabel('Temat').fill('Zniknął mój miecz')
  await hero.act('Wyślij zgłoszenie', 'Opis błędu: to pole nie może być puste')
  await hero.page.getByLabel('Opis błędu').fill('Po walce nie mam broni.')
  await hero.act('Wyślij zgłoszenie', 'Zgłoszenie zostało wysłane do budowniczych')
  await builder.goto('/wiadomosci')
  await builder.page
    .getByRole('row', { name: hero.name })
    .getByRole('link', { name: 'Błąd: Zniknął mój miecz' })
    .click()
  await expect(builder.page.getByText('Po walce nie mam broni.')).toBeVisible()

  const { banFromMail } = await import('@orodlin/server/modules/mail/service')
  await banFromMail(game.db, hero.id)
  await hero.page.getByLabel('Temat').fill('Jeszcze raz')
  await hero.page.getByLabel('Opis błędu').fill('Spam')
  await hero.act('Wyślij zgłoszenie', 'Władze zabroniły Ci wysyłania wiadomości')
})
