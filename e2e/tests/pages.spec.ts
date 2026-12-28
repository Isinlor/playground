import { eq } from 'drizzle-orm'
import { expect, PASSWORD, test } from '../support/fixtures.ts'

test.describe('przed bramą', () => {
  test('strona główna zaprasza gościa i wpuszcza gracza do gry', async ({ game }) => {
    const player = await game.createPlayer()
    const guest = await game.guest()
    await guest.goto('/')
    await expect(guest.getByRole('heading', { name: 'Witaj w Orodlinie' })).toBeVisible()
    await expect(guest.getByRole('link', { name: 'Załóż konto' }).first()).toHaveAttribute(
      'href',
      '/rejestracja',
    )
    const gate = guest.getByRole('region', { name: 'Brama Królestwa' })
    await gate.getByLabel('E-mail').fill(player.email)
    await gate.getByLabel('Hasło').fill('nie to hasło')
    await gate.getByRole('button', { name: 'Wejdź' }).click()
    await expect(guest.getByTestId('flash')).toBeVisible()
    await expect(guest).toHaveURL(/\/$/)
    await gate.getByLabel('Hasło').fill(PASSWORD)
    await gate.getByRole('button', { name: 'Wejdź' }).click()
    await expect(guest).toHaveURL(/\/miasto$/)

    await guest.goto('/')
    await expect(guest.getByRole('link', { name: 'Wejdź do gry' })).toBeVisible()
    await expect(guest.getByRole('region', { name: 'Brama Królestwa' })).toHaveCount(0)
  })

  test('strony informacyjne', async ({ game }) => {
    const guest = await game.guest()
    const pages = [
      ['/o-grze', 'Informacje o grze', 'Cel gry'],
      ['/regulamin', 'Zasady', 'Kodeks Orodlin'],
      ['/spolecznosc', 'Społeczność', 'Tawerna'],
      ['/wymagania', 'Wymagania', 'obsługi JavaScriptu'],
      ['/partnerzy', 'Partnerzy', 'Tymczasowo brak stron partnerskich'],
      ['/zrzuty', 'Zrzuty ekranu', 'Targowisko z minerałami'],
    ] as const
    for (const [path, heading, text] of pages) {
      await guest.goto(path)
      await expect(guest.getByRole('heading', { level: 1, name: heading })).toBeVisible()
      await expect(guest.getByRole('main')).toContainText(text)
    }
    for (const image of await guest.getByRole('main').getByRole('img').all()) {
      await image.scrollIntoViewIfNeeded()
      await expect(image).not.toHaveJSProperty('naturalWidth', 0)
    }
  })

  test('kontakt podaje władców, a materiały promocyjne gotowe kody', async ({ game }) => {
    const ruler = await game.createPlayer({ roles: [1] })
    const guest = await game.guest()
    await guest.goto('/kontakt')
    await guest.getByRole('list', { name: 'Władcy' }).getByRole('link', { name: ruler.name }).click()
    await expect(guest).toHaveURL(new RegExp(`/profil/${ruler.id}$`))

    await guest.goto('/materialy-promocyjne')
    const banner = guest.getByRole('region', { name: 'Baner 468×60' })
    await expect(banner.getByRole('img')).toHaveJSProperty('naturalWidth', 468)
    const origin = new URL(guest.url()).origin
    await expect(banner.getByLabel('BBCode')).toHaveValue(
      `[url=${origin}][img]${origin}/images/promo/banner468x60.png[/img][/url]`,
    )
    await expect(banner.getByLabel('HTML')).toHaveValue(/<a href="http/)
  })

  test('publiczny profil gracza', async ({ game }) => {
    const first = await game.createPlayer({ class: 'rogue', race: 'elf', deity: 'yala' })
    const second = await game.createPlayer({
      gender: 'female',
      level: 7,
      roles: [14],
      description: 'Zbieram [b]muszelki[/b].',
    })
    const guest = await game.guest()
    await guest.goto(`/profil/${second.id}`)
    await expect(guest.getByRole('heading', { name: second.name })).toBeVisible()
    await expect(guest.getByRole('main')).toContainText('Zbieram muszelki.')
    await expect(guest.getByRole('main')).toContainText('Redaktorka')
    await expect(guest.locator('.ranks img').first()).not.toHaveJSProperty('naturalWidth', 0)
    await guest.getByRole('link', { name: 'Poprzedni gracz' }).click()
    await expect(guest).not.toHaveURL(new RegExp(`/profil/${second.id}$`))
    // Przebrany złodziej nie zdradza swojego fachu.
    await game.db.insert(game.schema.rogueDisguises).values({ playerId: first.id, class: 'mage' })
    await guest.goto(`/profil/${first.id}`)
    await expect(guest.getByRole('main')).toContainText('Yala')
    await expect(guest.getByRole('main')).not.toContainText('Łotrzyk')
    await guest.getByRole('link', { name: 'Następny gracz' }).click()
    await guest.goto('/profil/99999999')
    await expect(guest.getByRole('alert')).toContainText('Przykro nam, nie ma takiego gracza.')
  })
})

test.describe('zespół', () => {
  test('książę dodaje, poprawia i usuwa członka zespołu', async ({ game }) => {
    const { teamMembers } = game.schema
    const helper = await game.createPlayer()
    const prince = await game.play({ roles: [5] })
    const { page } = prince
    const name = `Pomocnik ${prince.id}`
    await prince.goto('/zespol')
    const form = prince.section('Dodaj członka')
    await prince.act('Dodaj członka', /Nick|zajmuje|Odpowiedzialny/)
    await form.getByLabel('Nick').fill(name)
    await form.getByLabel('Zajmuje się').selectOption('grafiką')
    await form.getByLabel('Odpowiedzialny za').fill('ikony')
    await form.getByLabel('Kontakt').fill('w tawernie')
    await prince.pickPlayer('Postać w grze', helper)
    await prince.act('Dodaj członka', 'Członek zespołu dodany pomyślnie!')
    await expect(form.getByLabel('Nick')).toHaveValue('')

    const guest = await game.guest()
    await guest.goto('/zespol')
    const group = guest.getByRole('region', { name: 'Zajmują się grafiką' })
    const card = group.getByRole('listitem', { name })
    await expect(card).toContainText('Odpowiedzialny za: ikony')
    await expect(card.getByRole('link', { name })).toHaveAttribute('href', `/profil/${helper.id}`)
    await expect(guest.getByRole('button', { name: 'Usuń' })).toHaveCount(0)

    const own = page.getByRole('listitem', { name })
    await own.getByRole('button', { name: 'Edytuj dane' }).click()
    await own.getByLabel('Zajmuje się').selectOption('programowaniem')
    await own.getByLabel('Odpowiedzialny za').fill('skrypty')
    await prince.act('Zapisz', 'Modyfikacja przeprowadzona pomyślnie!')
    await expect(prince.section('Zajmują się programowaniem')).toContainText('skrypty')
    const row = () => game.db.select().from(teamMembers).where(eq(teamMembers.name, name))
    expect((await row())[0]).toMatchObject({ role: 'code', duties: 'skrypty', playerId: helper.id })
    await prince.act('Usuń', 'Usunięcie przebiegło pomyślnie!', { within: own, confirm: true })
    expect(await row()).toHaveLength(0)
  })

  test('zwykły gracz nie zmieni zespołu', async ({ game }) => {
    const { playerRoles, teamMembers } = game.schema
    const prince = await game.play({ roles: [5] })
    const name = `Uzurpator ${prince.id}`
    await prince.goto('/zespol')
    const form = prince.section('Dodaj członka')
    await form.getByLabel('Nick').fill(name)
    await form.getByLabel('Zajmuje się').selectOption('grafiką')
    await form.getByLabel('Odpowiedzialny za').fill('nic')
    await game.db.delete(playerRoles).where(eq(playerRoles.playerId, prince.id))
    await prince.act('Dodaj członka', 'Nie masz uprawnień')
    expect(await game.db.select().from(teamMembers).where(eq(teamMembers.name, name))).toHaveLength(0)
  })
})

test.describe('wiedza o grze', () => {
  test('pomoc, także dla gości', async ({ game }) => {
    const guest = await game.guest()
    await guest.goto('/pomoc')
    await guest.getByRole('link', { name: 'Kuźnia' }).click()
    await expect(guest.getByRole('heading', { level: 1, name: 'Kuźnia' })).toBeVisible()
    await guest.getByRole('link', { name: 'Wszystkie tematy pomocy' }).click()
    await guest.getByRole('link', { name: 'Znaczniki BBCode' }).click()
    const table = guest.getByRole('table', { name: 'Znaczniki BBCode' })
    const emoticons = guest.getByRole('list', { name: 'Emotikony' }).getByRole('listitem')
    await expect(emoticons).toHaveCount(28)
    await expect(
      emoticons.filter({ hasText: ':-D' }).getByRole('img', { name: 'szeroki uśmiech' }),
    ).toBeVisible()
    await expect(table.getByRole('row').filter({ hasText: 'Pogrubienie' }).locator('strong, b')).toHaveText(
      'miecz',
    )
    await guest.goto('/pomoc/hodowla-smokow')
    await expect(guest.getByRole('alert')).toContainText('pomoc nie jest jeszcze zdefiniowana')
  })

  test('wszystkie tematy pomocy mają treść', async ({ game }) => {
    test.slow()
    const hero = await game.play()
    await hero.goto('/pomoc')
    const links = hero.section('Tematy pomocy').getByRole('link')
    await expect(links.first()).toBeVisible()
    const paths = await links.evaluateAll((all) => all.map((link) => link.getAttribute('href')!))
    expect(paths.length).toBeGreaterThan(35)
    for (const path of paths) {
      await hero.goto(path)
      await expect(hero.page.getByRole('heading', { level: 1 })).toBeVisible()
      await expect(hero.page.getByRole('main').getByRole('alert')).toHaveCount(0)
    }
  })

  test('pytania rozwijają się po kliknięciu', async ({ game }) => {
    const guest = await game.guest()
    for (const path of ['/faq', '/fabularny-faq']) {
      await guest.goto(path)
      const question = guest.getByRole('main').locator('details').first()
      await expect(question.locator('.rich')).toBeHidden()
      await question.locator('summary').click()
      await expect(question.locator('.rich')).toBeVisible()
    }
  })

  test('tomy encyklopedii', async ({ game }) => {
    const hero = await game.play()
    await hero.goto('/encyklopedia')
    await expect(hero.page.getByText('Stoisz przed regałem')).toBeVisible()
    const volumes = [
      ['Zasoby', 'Mithril'],
      ['Chowańce', 'Zwykłe'],
      ['Bóstwa', 'Gulgard'],
      ['Klasy', 'Barbarzyńca'],
      ['Rasy', 'Hobbit'],
    ] as const
    for (const [volume, entry] of volumes) {
      await hero.page
        .getByRole('navigation', { name: 'Tomy encyklopedii' })
        .getByRole('link', { name: volume })
        .click()
      await expect(hero.page.getByRole('main')).toContainText(entry)
    }
  })

  test('mapa prowadzi do stajni i pokazuje nazwy krain', async ({ game }) => {
    const hero = await game.play()
    await hero.goto('/mapa')
    const map = hero.page.getByRole('group', { name: 'Mapa Królestwa Orodlin' })
    await expect(map.getByText('Góra Heimeroth')).toBeAttached()
    await map.getByRole('link', { name: 'Agarakar' }).click()
    await expect(hero.page).toHaveURL(/\/stajnia$/)
  })
})

test('ranking liczy punkty z poziomu i umiejętności', async ({ game }) => {
  const hero = await game.play({
    level: 500,
    agility: 40,
    strength: 40,
    intelligence: 0,
    willpower: 0,
    speed: 0,
    endurance: 0,
    herbalism: 0,
    smithing: 4,
    fletching: 0,
    jewelling: 0,
    alchemy: 0,
    attack: 0,
    shooting: 0,
    magic: 0,
    breeding: 0,
    robbery: 0,
    smelting: 0,
    dodge: 6,
    lumberjacking: 0,
    leadership: 8,
    mining: 20,
    espionage: 25,
  })
  await hero.goto('/ranking')
  const table = hero.page.getByRole('table', { name: 'Ranking' })
  const mine = table.getByRole('row').filter({ hasText: `(${hero.id})` })
  await expect(mine).toContainText('506,50')
  await expect(mine).toContainText('Ty')
  await expect(mine.getByRole('link')).toHaveAttribute('href', `/gracz/${hero.id}`)

  const guest = await game.guest()
  await guest.goto('/ranking')
  await expect(guest.getByRole('link', { name: hero.name })).toHaveAttribute('href', `/profil/${hero.id}`)
})

test('zegar pokazuje dzień ery i czas do resetu', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/zegar')
  await expect(hero.page.getByRole('heading', { name: 'Zegar słoneczny' })).toBeVisible()
  await expect(hero.page.getByRole('timer')).toHaveText(/^\d{1,2}:\d\d:\d\d$/)
  await expect(hero.page.getByText('Najbliższy reset za')).toHaveText(/\d+ godz\. \d+ min/)
  await hero.set({ location: 'ardulith' })
  await hero.goto('/zegar')
  await expect(hero.page.getByRole('heading', { name: 'Zegar miejski' })).toBeVisible()
})

test('posągi stawia się najlepszym', async ({ game }) => {
  const champion = await game.createPlayer({
    strength: 90_000,
    gold: 9_000_000_000,
    bank: 0,
    smelting: 9_999,
  })
  const hero = await game.play()
  await hero.goto('/posagi')
  for (const [monument, value] of [
    ['Siła', '90 000'],
    ['Najwięcej złota (sakiewka, bank i lokaty)', '9 000 000 000'],
    ['Hutnictwo', '9 999'],
  ] as const) {
    const statue = hero.page.getByRole('list', { name: monument, exact: true })
    await expect(statue.getByRole('listitem')).toHaveCount(5)
    await expect(statue.getByRole('listitem').filter({ hasText: champion.name })).toContainText(value)
  }
  await hero.page.getByRole('link', { name: 'Statystyki ogólne krainy' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Statystyki krainy' })).toBeVisible()
  await expect(
    hero.page.getByRole('table', { name: 'Rasa' }).getByRole('row', { name: 'Człowiek' }),
  ).toContainText('%')
  await expect(hero.page.getByRole('table', { name: 'Bóstwo' })).toContainText('Brak wybranego bóstwa')
})

test('statystyki krainy wiszą w mieście', async ({ game }) => {
  const hero = await game.play({ location: 'forest' })
  await hero.goto('/statystyki-krainy')
  await expect(hero.page.getByRole('alert')).toContainText('Nie znajdujesz się w mieście')
})

test('Hala Chwały i Aleja Zasłużonych', async ({ game }) => {
  const { donators, famousHeroes, famousTribes, playerRoles } = game.schema
  const ruler = await game.play({ roles: [1] })
  await game.db.insert(famousHeroes).values({
    name: `Heros ${ruler.id}`,
    fame: 'Elf Mag',
    era: 2,
    formerId: 77,
    playerId: ruler.id,
  })
  await game.db.insert(famousTribes).values({ name: `Klan ${ruler.id}`, members: 1234, era: 3 })
  await ruler.goto('/hala-chwaly')
  const hero = ruler
    .section('Galeria Bohaterów')
    .getByRole('listitem')
    .filter({ hasText: `Heros ${ruler.id}` })
  await expect(hero).toContainText('Zasłynął jako: Elf Mag')
  await expect(hero.getByRole('link')).toHaveAttribute('href', `/gracz/${ruler.id}`)
  await expect(ruler.section('Galeria Klanów')).toContainText('1 234')

  const friend = await game.createPlayer()
  await ruler.goto('/aleja-zasluzonych')
  await ruler.act('Dodaj', /Imię/)
  await ruler.page.getByRole('textbox', { name: 'Imię', exact: true }).fill(friend.name)
  await ruler.pickPlayer('Postać w grze', friend)
  await ruler.act('Dodaj', `Dodałeś gracza o imieniu ${friend.name} do Alei zasłużonych`)
  const list = ruler.page.getByRole('list', { name: 'Zasłużeni' })
  await expect(list.getByRole('link', { name: friend.name })).toHaveAttribute('href', `/gracz/${friend.id}`)
  expect(await game.db.select().from(donators).where(eq(donators.playerId, friend.id))).toHaveLength(1)

  await ruler.page.getByRole('textbox', { name: 'Imię', exact: true }).fill('Skąpiec')
  await game.db.delete(playerRoles).where(eq(playerRoles.playerId, ruler.id))
  await ruler.act('Dodaj', 'Nie masz uprawnień')
})

test('głos na toplistę daje Valara raz dziennie', async ({ game }) => {
  const { unvisited, valars } = game.schema
  const hero = await game.play()
  await hero.context.route(/toplista\.pl|topka\.pl/, (route) =>
    route.fulfill({ contentType: 'text/html', body: '<h1>Toplista</h1>' }),
  )
  await hero.goto('/glosuj')
  await expect(hero.page.getByText('Dzisiaj oddano już Twój głos na wszystkie toplisty')).toBeVisible()
  await game.db.insert(unvisited).values([
    { playerId: hero.id, kind: 'voteOne' },
    { playerId: hero.id, kind: 'voteTwo' },
  ])
  await hero.page.reload()
  const popup = hero.page.waitForEvent('popup')
  await hero.act('Głosuj: MMORPG top 50', 'Otrzymujesz 1 Valara')
  await expect(await popup).toHaveURL(/toplista\.pl/)
  await expect(hero.page.getByTestId('valars')).toHaveText('1 / 1')
  await expect(hero.page.getByRole('button', { name: 'Głosuj: MMORPG top 50' })).toHaveCount(0)

  // Ta sama toplista kliknięta w drugim oknie.
  await game.db.delete(unvisited).where(eq(unvisited.playerId, hero.id))
  await hero.act('Głosuj: Toplista gier top 50', 'już był oddany Twój głos')
  const [row] = await game.db.select().from(valars).where(eq(valars.playerId, hero.id))
  expect(row).toMatchObject({ balance: 1, era: 1, ever: 1 })

  await game.db.update(valars).set({ balance: 0, era: 0, ever: 5000 }).where(eq(valars.playerId, hero.id))
  await hero.page.reload()
  const ranking = hero.page.getByRole('table', { name: 'Ranking Valarów' })
  await hero.page.getByRole('radio', { name: 'wszystkich er' }).check()
  await expect(ranking.getByRole('row').filter({ hasText: hero.name })).toContainText('5 000')
  await hero.page.getByRole('radio', { name: 'aktualnej ery' }).check()
  await expect(ranking.getByRole('link', { name: hero.name })).toHaveCount(0)
})
