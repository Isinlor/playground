import { eq, sql } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const { addLog } = await import('@orodlin/server/core/log')

const rows = (hero: Session) => hero.page.getByRole('table', { name: 'Wpisy' }).getByRole('row')
const entriesOf = (game: Game, hero: Session) =>
  game.db.select().from(game.schema.logEntries).where(eq(game.schema.logEntries.playerId, hero.id))

test('wpisy pojawiają się na żywo, a po pokazaniu przestają być nowe', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/dziennik')
  await expect(hero.page.getByText('Dziennik jest pusty')).toBeVisible()
  await addLog(game.db, hero.id, 'Znalazłeś [b]miedziaka[/b].')
  await expect(rows(hero).nth(1).locator('strong')).toHaveText('miedziaka')
  await expect(rows(hero).nth(1).getByText('nowe')).toBeVisible()
  await expect(hero.page.getByTestId('unread-log')).toHaveCount(0)
  expect((await entriesOf(game, hero))[0]!.readAt).not.toBeNull()
})

test('filtry, kolejność i strony', async ({ game }) => {
  const hero = await game.play()
  for (let i = 1; i <= 30; i++) await addLog(game.db, hero.id, `Wpis ${i}`)
  await addLog(game.db, hero.id, 'Napadł Cię zbój', 'fight')
  await addLog(game.db, hero.id, 'Sprzedałeś miecz', 'market')
  await hero.goto('/dziennik')
  await expect(rows(hero)).toHaveCount(31)
  await expect(rows(hero).nth(1)).toContainText('Sprzedałeś miecz')
  await hero.page.getByRole('button', { name: 'Następna' }).click()
  await expect(rows(hero)).toHaveCount(3)
  await expect(rows(hero).last()).toContainText('Wpis 1')

  await hero.page.getByLabel('Kolejność').selectOption({ label: 'Od najstarszych' })
  await expect(rows(hero).nth(1)).toContainText('Wpis 1')
  await hero.page.getByLabel('Kolejność').selectOption({ label: 'Według rodzaju, rosnąco' })
  await expect(rows(hero).nth(1)).toContainText('Napadł Cię zbój')
  await hero.page.getByLabel('Kolejność').selectOption({ label: 'Według rodzaju, malejąco' })
  await expect(rows(hero).nth(1)).toContainText('Wpis 30')

  await hero.page.getByRole('button', { name: /^Walki/ }).click()
  await expect(rows(hero)).toHaveCount(2)
  await expect(rows(hero).nth(1)).toContainText('Napadł Cię zbój')
})

test('zapisywanie i kasowanie wpisów', async ({ game }) => {
  const { logEntries } = game.schema
  const hero = await game.play()
  for (const body of ['Ważny', 'Zbędny', 'Stary', 'Nowy']) await addLog(game.db, hero.id, body)
  await game.db
    .update(logEntries)
    .set({ createdAt: sql`now() - interval '8 days'` })
    .where(sql`${logEntries.playerId} = ${hero.id} and ${logEntries.body} in ('Stary', 'Ważny')`)
  await hero.goto('/dziennik')
  const row = (body: string) => rows(hero).filter({ hasText: body })
  await hero.act('Zapisz', 'Wpis zapisany', { within: row('Ważny') })
  await hero.page.getByRole('button', { name: /^Zapisane/ }).click()
  await expect(rows(hero)).toHaveCount(2)
  await hero.page.getByRole('button', { name: 'Wszystkie' }).click()

  await hero.act('Kasuj zaznaczone', 'Nie zaznaczyłeś żadnego wpisu')
  await row('Zbędny').getByLabel('Zaznacz wpis').check()
  await hero.act('Kasuj zaznaczone', 'Wybrane wpisy zostały wykasowane')
  await expect(row('Zbędny')).toHaveCount(0)

  await hero.page.getByLabel('Kasuj starsze niż').selectOption({ label: 'tydzień' })
  await hero.act('Kasuj', 'Wykasowałeś stare wpisy')
  await expect(row('Stary')).toHaveCount(0)
  await expect(row('Ważny')).toHaveCount(1)

  await hero.act('Nie zapisuj', 'Wpis nie jest już zapisany')
  await hero.page.getByRole('button', { name: 'Zaznacz wszystko' }).click()
  await hero.page.getByRole('button', { name: 'Odznacz wszystko' }).click()
  await hero.page.getByRole('button', { name: 'Odwróć zaznaczenie' }).click()
  await hero.act('Kasuj zaznaczone', 'Wybrane wpisy zostały wykasowane')
  await expect(hero.page.getByText('Dziennik jest pusty')).toBeVisible()

  await addLog(game.db, hero.id, 'Pamiątka')
  await hero.page.reload()
  await hero.act('Zapisz', 'Wpis zapisany')
  await hero.act('Wyczyść cały dziennik', 'Dziennik wyczyszczony', { confirm: true })
  await expect(hero.page.getByText('Dziennik jest pusty')).toBeVisible()
})

test('wysłanie wpisu do władz', async ({ game }) => {
  const [hero, prince] = [await game.play({ gender: 'female' }), await game.play({ roles: [5] })]
  await addLog(game.db, hero.id, 'Zostałaś okradziona')
  await hero.goto('/dziennik')
  await hero.page.getByRole('button', { name: 'Wyślij władzom' }).click()
  const form = hero.section('Wyślij wpis do księcia lub władcy')
  await form.getByRole('button', { name: 'Anuluj' }).click()
  await expect(form).toHaveCount(0)
  await hero.page.getByRole('button', { name: 'Wyślij władzom' }).click()
  await form.getByLabel('Wyślij ten wpis z dziennika do').selectOption({ label: prince.name })
  await hero.act('Wyślij', `Wysłałaś wpis do: ${prince.name}`)

  await prince.goto('/dziennik')
  await expect(rows(prince).nth(1)).toContainText('fragment swojego dziennika')
  await prince.goto('/wiadomosci')
  await prince.page.getByRole('link', { name: 'Fragment dziennika' }).click()
  await expect(prince.page.getByRole('group', { name: 'List 1' })).toContainText('Zostałaś okradziona')
})
