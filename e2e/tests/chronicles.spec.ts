import { eq, inArray } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('gracz proponuje wydarzenie, a kronikarz wpisuje je do kronik', async ({ game }) => {
  const { chronicleEntries, chronicleProposals, unvisited } = game.schema
  const hero = await game.play()
  const title = `Turniej ${hero.id}`
  await hero.goto('/kroniki')
  await hero.page.getByRole('link', { name: 'Wyślij propozycję wydarzenia' }).click()
  await hero.act('Wyślij', /Dzień|Krótka nazwa|Opis/)
  await hero.page.getByLabel('Dzień lub dni wydarzenia').fill('12-15')
  await hero.page.getByLabel('Krótka nazwa').fill(title)
  await hero.page.getByRole('textbox', { name: 'Opis wydarzenia' }).fill('Wygrał [b]nikt[/b].')
  await hero.act('Wyślij', 'Dane wprowadzono pomyślnie')

  const annalist = await game.play({ roles: [16] })
  await annalist.goto('/kroniki')
  await annalist.page.getByRole('link', { name: 'Pokaż nadesłane propozycje' }).click()
  const card = annalist.section(title)
  await expect(card).toContainText('Dzień: 12-15')
  await card.getByRole('button', { name: 'Akceptuj' }).click()
  await expect(annalist.page.getByLabel('Dzień', { exact: true })).toHaveValue('12')
  await annalist.page.getByRole('textbox', { name: 'Treść' }).fill('Turniej wygrał [b]nikt[/b].')
  await annalist.act('Zapisz w Kronikach', 'Wydarzenie trafiło do kronik')
  await expect(card).toHaveCount(0)
  const [entry] = await game.db.select().from(chronicleEntries).where(eq(chronicleEntries.title, title))
  expect(entry).toMatchObject({ day: 12, authorId: hero.id })
  expect(
    await game.db.select().from(chronicleProposals).where(eq(chronicleProposals.title, title)),
  ).toHaveLength(0)

  const markers = () => game.db.select().from(unvisited).where(eq(unvisited.playerId, hero.id))
  expect((await markers()).map((marker) => marker.kind)).toContain('chronicles')
  // Inny test może po tych odwiedzinach dopisać coś do kronik, dlatego w razie potrzeby gracz zagląda tam znowu.
  await expect(async () => {
    await hero.goto('/kroniki')
    await expect
      .poll(async () => (await markers()).map((marker) => marker.kind), { timeout: 2000 })
      .not.toContain('chronicles')
  }).toPass()
  await hero.page.getByRole('link', { name: `Dzień 12: ${title}` }).click()
  await expect(hero.page).toHaveURL(`/kroniki/${entry!.id}`)
  await expect(hero.page.getByText('Turniej wygrał nikt.')).toBeVisible()
  await expect(hero.page.getByRole('button', { name: 'Edytuj' })).toHaveCount(0)
  await hero.goto('/kroniki/propozycje')
  await expect(hero.page.getByRole('alert')).toContainText('Nie masz uprawnień')
})

test('kronikarz pisze, poprawia i usuwa zapisy', async ({ game }) => {
  const { chronicleEntries } = game.schema
  const annalist = await game.play({ roles: [16] })
  const title = `Powódź ${annalist.id}`
  await annalist.goto('/kroniki')
  await annalist.page.getByRole('link', { name: 'Pisz Kroniki' }).click()
  await annalist.page.getByLabel('Dzień', { exact: true }).fill('7')
  await annalist.act('Zapisz w Kronikach', /Tytuł|Treść/)
  await annalist.page.getByLabel('Tytuł').fill(title)
  await annalist.page.getByRole('textbox', { name: 'Treść' }).fill('Woda sięgała kolan.')
  await annalist.act('Zapisz w Kronikach', 'Dane wprowadzono pomyślnie')

  await annalist.page.getByRole('link', { name: `Dzień 7: ${title}` }).click()
  await annalist.page.getByRole('button', { name: 'Edytuj' }).click()
  await annalist.page.getByRole('textbox', { name: 'Treść' }).fill('Woda sięgała szyi.')
  await annalist.act('Zapisz', 'Dane wprowadzono pomyślnie')
  await expect(annalist.page.getByText('Woda sięgała szyi.')).toBeVisible()
  await annalist.act('Usuń', 'Usunięto wybrane zapisy', { confirm: true })
  await expect(annalist.page).toHaveURL(/\/kroniki$/)

  const extra = [`Pierwszy ${annalist.id}`, `Drugi ${annalist.id}`]
  await game.db
    .insert(chronicleEntries)
    .values(extra.map((name) => ({ title: name, body: 'Krótko.', era: 1, day: 1 })))
  await annalist.page.reload()
  await expect(annalist.page.getByRole('button', { name: 'Usuń zaznaczone' })).toBeDisabled()
  for (const name of extra) await annalist.page.getByLabel(`Zaznacz „${name}”`).check()
  await annalist.act('Usuń zaznaczone', 'Usunięto wybrane zapisy', { confirm: true })
  expect(
    await game.db
      .select()
      .from(chronicleEntries)
      .where(inArray(chronicleEntries.title, [title, ...extra])),
  ).toHaveLength(0)
  await annalist.goto('/kroniki/999999')
  await expect(annalist.page.getByRole('alert')).toContainText('Nie ma takiego zapisu')
})

test('strona zdarzeń losowych pokazuje trwające, ostatnie i statystyki', async ({ game }) => {
  const { worldEventLog } = game.schema
  const era = await game.getSetting('era')
  await game.db.delete(worldEventLog).where(eq(worldEventLog.name, 'flood'))
  await game.db.insert(worldEventLog).values([
    { name: 'flood', era, players: 12 },
    { name: 'flood', era: era + 1, players: 3 },
  ])
  const hero = await game.play()
  await hero.goto('/kroniki/zdarzenia')
  await expect(hero.section('Ostatnie').getByRole('row').filter({ hasText: 'Powódź' })).toBeVisible()
  await expect(hero.section('Statystyki').getByRole('row').filter({ hasText: 'Powódź' })).toContainText(
    '1 / 2',
  )
  await expect(hero.section('Aktywne')).toContainText('W krainie panuje spokój.')
})

test.describe('pradawne kroniki', () => {
  test('spis powszechny z wyszukiwarką', async ({ game }) => {
    const hero = await game.play()
    await hero.goto('/pradawne-kroniki')
    await hero.page.locator('a[href="/pradawne-kroniki/wasteland/spis"]').click()
    await expect(hero.page.getByText('618')).toBeVisible()
    const table = hero.page.getByRole('table', { name: 'Mieszkańcy' })
    await expect(table.getByRole('row')).toHaveCount(51)
    await hero.page.getByRole('button', { name: 'Strona 2' }).click()
    await expect(table.getByRole('cell', { name: 'Suarez Averial' })).toHaveCount(0)
    await hero.page.getByLabel('Szukaj imienia').fill('suarez')
    await expect(table.getByRole('cell', { name: 'Suarez Averial' })).toBeVisible()
    await hero.page.getByLabel('Szukaj imienia').fill('xyzzy')
    await expect(hero.page.getByText('Nikt taki nie widnieje na zwoju.')).toBeVisible()
  })

  test('biblioteki, kronika, gazeta i bohaterowie', async ({ game }) => {
    const hero = await game.play()
    const { page } = hero
    await hero.goto('/pradawne-kroniki/wasteland/bohaterowie')
    await expect(hero.section('Galeria Bohaterów')).toContainText('Etheriel Averial Estari')
    await expect(hero.section('Budowniczy Astralnej Machiny')).toContainText(
      'Mithrilowa Kompania Rodu Aquila',
    )

    await hero.goto('/pradawne-kroniki/vallheru/biblioteka')
    await page.getByRole('list', { name: 'Opowiadania' }).getByRole('link').first().click()
    await expect(page.getByText('Autor:')).toBeVisible()
    await page.getByRole('link', { name: 'Odłóż zwój na półkę' }).click()
    await expect(page).toHaveURL(/vallheru\/biblioteka$/)

    await hero.goto('/pradawne-kroniki/wasteland/kronika')
    await page.getByRole('list', { name: 'Rozdziały kroniki' }).getByRole('link').first().click()
    await expect(page.getByRole('heading', { level: 1 })).not.toHaveText('Kronika Wastelandu')

    await hero.goto('/pradawne-kroniki/vallheru/vallweek')
    const issue = hero.section('Numer 1')
    await issue.getByText('Nowości').click()
    await issue.getByRole('list', { name: 'Nowości, numer 1' }).getByRole('link').first().click()
    await expect(page).toHaveURL(/vallheru-newspaper\/9$/)
    await hero.goto('/pradawne-kroniki/zwoj/vallheru-newspaper/408')
    const picture = '/images/oldchronicles/vall/newspaper/408-planowanieba.jpg'
    await hero.page.locator(`a[href="${picture}"]`).click()
    await expect(hero.page).toHaveURL(picture)
    expect((await hero.page.request.get(picture)).headers()['content-type']).toBe('image/jpeg')
    await hero.goto('/pradawne-kroniki/zwoj/vallheru-newspaper/99999')
    await expect(page.getByRole('alert')).toContainText('Ten zwój rozsypał się w pył')
  })
})
