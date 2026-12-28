import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

/** Panel zadań zmienia ustawienia wspólne dla całej krainy, więc działa w osobnym przebiegu. */
const GAMEMASTER = 13
const today = new Intl.DateTimeFormat('en-CA', {
  month: '2-digit',
  day: '2-digit',
  timeZone: 'Europe/Warsaw',
}).format(new Date())
const otherDay = today === '01-01' ? '01-02' : '01-01'

test.beforeEach(({ game }) => game.db.delete(game.schema.questSettings).then(() => {}))
test.afterEach(({ game }) => game.db.delete(game.schema.questSettings).then(() => {}))

test('mistrz gry ustala, gdzie, kiedy i jak często zaczyna się zadanie', async ({ game }) => {
  const master = await game.play({ roles: [GAMEMASTER] })
  await master.goto('/panel/mistrza-gry')
  await master.page.getByRole('link', { name: 'Ustal, gdzie i kiedy zaczynają się zadania' }).click()
  await expect(master.page).toHaveURL('/panel/zadania')
  const row = (title: string) => master.page.getByRole('row', { name: title })
  await expect(row('Samouczek')).toContainText('zaproszenie')
  await expect(row('Śniedziad')).toContainText('włączone')
  await expect(row('Śniedziad')).toContainText('5%')
  await expect(row('Śniedziad')).toContainText('12-06')
  await expect(row('Królewski wysłannik')).toContainText('wyłączone')

  const hero = await game.play({ quests: ['royal-envoy'] })
  await hero.goto('/miasto')
  await expect(hero.page.getByRole('heading', { name: 'Meredith' }).first()).toBeVisible()

  await row('Królewski wysłannik').getByRole('button').click()
  const form = master.section('Królewski wysłannik')
  await form.getByLabel('Zadanie jest włączone').check()
  await form.getByLabel('Gdzie się zaczyna').selectOption('Miasto')
  await form.getByLabel('Szansa w procentach').fill('101')
  await form.getByLabel('Tylko tego dnia roku').fill('6 grudnia')
  await form.getByRole('button', { name: 'Zapisz' }).click()
  await expect(form).toContainText('Szansa to najwyżej 100%.')
  await form.getByLabel('Szansa w procentach').fill('40')
  await form.getByRole('button', { name: 'Zapisz' }).click()
  await expect(form).toContainText('Podaj dzień jako miesiąc i dzień')
  await form.getByLabel('Tylko tego dnia roku').fill('02-30')
  await form.getByRole('button', { name: 'Zapisz' }).click()
  await expect(form).toContainText('Nie ma takiego dnia w kalendarzu.')
  await form.getByLabel('Tylko tego dnia roku').fill(otherDay)
  await master.act('Zapisz', 'czeka teraz na graczy')
  const { staffActions } = game.schema
  const journal = await game.db.select().from(staffActions).where(eq(staffActions.actorId, master.id))
  expect(journal.map(({ body }) => body)).toEqual(['Zadanie „Królewski wysłannik” czeka teraz na graczy.'])
  await expect(row('Królewski wysłannik')).toContainText('40%')
  await expect(row('Królewski wysłannik')).toContainText(otherDay)

  // Zły dzień.
  await hero.goto('/miasto')
  await expect(hero.page.getByTestId('gold')).toBeVisible()
  await expect(hero.page).toHaveURL('/miasto')
  await row('Królewski wysłannik').getByRole('button').click()
  await form.getByLabel('Tylko tego dnia roku').fill(today)
  await master.act('Zapisz', 'czeka teraz na graczy')

  // Złe miejsce, potem zły rzut, a w końcu spotkanie.
  await hero.goto('/notatnik')
  await expect(hero.page.getByRole('heading', { name: 'Notatnik' })).toBeVisible()
  await hero.roll(41)
  const visited = hero.page.waitForResponse((response) => response.url().includes('quests.visit'))
  await hero.goto('/miasto')
  await visited
  await expect(hero.page).toHaveURL('/miasto')
  await hero.roll(40)
  await hero.goto('/miasto')
  await expect(hero.page).toHaveURL('/zadanie')

  await row('Królewski wysłannik').getByRole('button').click()
  await form.getByRole('button', { name: 'Anuluj' }).click()
  await expect(form).toHaveCount(0)
  await row('Królewski wysłannik').getByRole('button').click()
  await form.getByLabel('Zadanie jest włączone').uncheck()
  await form.getByLabel('Tylko tego dnia roku').fill('')
  await master.act('Zapisz', 'jest wyłączone')
  const [saved] = await game.db
    .select()
    .from(game.schema.questSettings)
    .where(eq(game.schema.questSettings.quest, 'royal-envoy'))
  expect(saved).toEqual({ quest: 'royal-envoy', enabled: false, place: 'city', chance: 40, day: null })
})

test('panel zadań jest tylko dla mistrzów gry, a wyłączonego samouczka nie da się zacząć', async ({
  game,
}) => {
  const hero = await game.play()
  await hero.goto('/panel/zadania')
  await expect(hero.page.getByRole('table', { name: 'Zadania' })).toHaveCount(0)
  await expect(hero.page.getByRole('main')).toContainText('uprawnień')

  await hero.goto('/zadanie')
  const start = hero.page.getByRole('button', { name: 'Samouczek' })
  await expect(start).toBeVisible()
  const off = { quest: 'tutorial', enabled: false, place: 'anywhere', chance: 100, day: null }
  await game.db.insert(game.schema.questSettings).values(off)
  await hero.act('Samouczek', 'Tej przygody nie możesz teraz zacząć.')
  await expect(start).toHaveCount(0)
  await expect(hero.page.getByText('Nie jesteś w trakcie')).toBeVisible()
})
