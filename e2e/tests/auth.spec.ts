import type { Page } from '@playwright/test'
import { expect, PASSWORD, test, uniqueName } from '../support/fixtures.ts'

const flash = (page: Page) => page.getByTestId('flash')
async function login(page: Page, email: string, password = PASSWORD) {
  await page.goto('/logowanie')
  await page.getByLabel('E-mail').fill(email)
  await page.getByLabel('Hasło').fill(password)
  await page.getByRole('button', { name: 'Zaloguj się' }).click()
}

test('rejestracja, logowanie i wylogowanie', async ({ game }) => {
  const page = await game.guest()
  const name = uniqueName('Nowy')
  const email = `${name.toLowerCase()}@example.test`
  await page.goto('/rejestracja')
  await page.getByLabel('Imię postaci').fill(name)
  await page.getByLabel('E-mail').fill(email)
  await page.getByLabel('Hasło', { exact: true }).fill(PASSWORD)
  await page.getByLabel('Potwierdź hasło').fill('inne2')
  await expect(page.getByText('Wpisane hasła się nie zgadzają')).toBeVisible()
  await page.getByLabel('Potwierdź hasło').fill(PASSWORD)
  await page.getByRole('button', { name: 'Rejestracja' }).click()
  await expect(
    page.getByText('Do zarejestrowania się wymagana jest akceptacja zasad gry').first(),
  ).toBeVisible()
  await page.getByLabel('Zapoznałem/zapoznałam się z zasadami gry').check()
  await page.getByRole('button', { name: 'Rejestracja' }).click()
  await expect(flash(page)).toContainText('Twoje konto zostało utworzone')
  await expect(page).toHaveURL('/logowanie')

  await login(page, email)
  // Nowego gracza od razu wita poradnik.
  await expect(page).toHaveURL('/zadanie')
  await page.getByRole('button', { name: 'Wyloguj' }).click()
  await expect(page).toHaveURL('/')
  await page.goto('/miasto')
  await expect(page).toHaveURL(/\/logowanie\?powrot=/)
})

test('rejestracja odrzuca błędne i zajęte dane', async ({ game }) => {
  const taken = await game.createPlayer()
  const page = await game.guest()
  await page.goto('/rejestracja')
  const submit = async (name: string, email: string, password: string) => {
    await page.getByLabel('Imię postaci').fill(name)
    await page.getByLabel('E-mail').fill(email)
    await page.getByLabel('Hasło', { exact: true }).fill(password)
    await page.getByLabel('Potwierdź hasło').fill(password)
    await page.getByLabel('Zapoznałem/zapoznałam się z zasadami gry').check()
    await page.getByRole('button', { name: 'Rejestracja' }).click()
  }
  await submit(uniqueName(), 'zly-adres', PASSWORD)
  await expect(page.getByText('Nieprawidłowy adres email').first()).toBeVisible()
  await submit(uniqueName(), 'ktos@example.test', 'bezcyfry')
  await expect(page.getByText('W haśle brakuje cyfry').first()).toBeVisible()
  await submit(uniqueName(), 'ktos@gmial.com', PASSWORD)
  await expect(flash(page)).toContainText('Czy chodziło Ci o: ktos@gmail.com?')
  await submit(taken.name, `${uniqueName().toLowerCase()}@example.test`, PASSWORD)
  await expect(flash(page)).toContainText('Ktoś już wybrał takie imię')
  await submit(uniqueName(), taken.email.toUpperCase(), PASSWORD)
  await expect(flash(page)).toContainText('Ktoś już posiada taki adres e-mail')
})

test('po zalogowaniu gracz wraca na stronę, którą chciał otworzyć', async ({ game }) => {
  const player = await game.createPlayer()
  const page = await game.guest()
  await page.goto('/skarbiec')
  await page.getByLabel('E-mail').fill(player.email)
  await page.getByLabel('Hasło').fill(PASSWORD)
  await page.getByLabel('Zapamiętaj mnie na 28 dni').check()
  await page.getByRole('button', { name: 'Zaloguj się' }).click()
  await expect(page.getByRole('heading', { name: 'Skarbiec', level: 1 })).toBeVisible()
  const cookie = (await page.context().cookies()).find((c) => c.name === 'orodlin_session')
  expect(cookie!.expires).toBeGreaterThan(Date.now() / 1000 + 27 * 24 * 3600)
})

test('dziesięć nieudanych prób blokuje logowanie na 5 minut', async ({ game }) => {
  const player = await game.createPlayer()
  const page = await game.guest()
  await page.goto('/logowanie')
  await page.getByLabel('E-mail').fill(player.email)
  const button = page.getByRole('button', { name: 'Zaloguj się' })
  for (let attempt = 1; attempt <= 10; attempt++) {
    await page.getByLabel('Hasło').fill(`zle${attempt}`)
    const response = page.waitForResponse((r) => r.url().includes('auth.login'))
    await button.click()
    await response
    await expect(button).toBeEnabled()
  }
  await expect(flash(page)).toContainText('Błąd przy logowaniu')
  await page.getByLabel('Hasło').fill(PASSWORD)
  await button.click()
  await expect(flash(page)).toContainText('Odczekaj 5 minut')
})

test('zbanowany i zamrożony gracz nie wejdzie do gry', async ({ game }) => {
  const banned = await game.createPlayer()
  await game.db.insert(game.schema.bans).values({ kind: 'id', value: String(banned.id) })
  const frozen = await game.createPlayer({ frozenDays: 3 })
  const page = await game.guest()
  await login(page, banned.email)
  await expect(flash(page)).toContainText('zostałeś zbanowany')
  await login(page, frozen.email)
  await expect(flash(page)).toContainText('nieaktywne jeszcze przez 3 dni')
})

test('zmiana zapomnianego hasła przez e-mail', async ({ game }) => {
  const player = await game.createPlayer()
  const page = await game.guest()
  await page.goto('/logowanie')
  await page.getByRole('link', { name: 'Zapomniałem hasła' }).click()
  // Strona logowania też ma pole „E-mail”.
  await expect(page).toHaveURL('/zapomniane-haslo')
  await page.getByLabel('E-mail').fill(player.email)
  await page.getByRole('button', { name: 'Wyślij odnośnik' }).click()
  await expect(flash(page)).toContainText('wysłaliśmy na niego odnośnik')
  const [mail] = await game.mailTo(player.email)
  const link = mail!.text.match(/https?:\S+token=\S+/)![0]
  await page.goto(link)
  await page.getByLabel('Nowe hasło').fill('nowe22')
  await page.getByRole('button', { name: 'Zmień hasło' }).click()
  await expect(flash(page)).toContainText('Hasło do konta zostało zmienione')
  await login(page, player.email, 'nowe22')
  await expect(page).toHaveURL('/miasto')

  await page.goto(link)
  await page.getByLabel('Nowe hasło').fill('nowe33')
  await page.getByRole('button', { name: 'Zmień hasło' }).click()
  await expect(flash(page)).toContainText('został już użyty')
})

async function approve(page: Page, id: string, email: string) {
  await page.getByLabel('Identyfikator').fill(id)
  await page.getByLabel('E-mail').fill(email)
  await page.getByRole('button', { name: 'Zezwól' }).click()
}

test('rejestracja i logowanie przez Google', async ({ game }) => {
  const name = uniqueName('Gog')
  const email = `${name.toLowerCase()}@example.test`
  const page = await game.guest()
  await page.goto('/logowanie')
  await page.getByRole('link', { name: 'Wejdź przez Google' }).click()
  await approve(page, name, email)
  await expect(page.getByText(email)).toBeVisible()
  await page.getByLabel('Imię postaci').fill(name)
  await page.getByLabel('Zapoznałem/zapoznałam się z zasadami gry').check()
  await page.getByRole('button', { name: 'Rejestracja' }).click()
  await expect(page).toHaveURL('/zadanie')

  const other = await game.guest()
  await other.goto('/logowanie')
  await other.getByRole('link', { name: 'Wejdź przez Google' }).click()
  await approve(other, name, email)
  // Kto poradnik już spotkał, tego przy następnym logowaniu czeka tylko kreator.
  await expect(other).toHaveURL('/kreator-postaci')
  await expect(other.getByRole('heading', { name })).toBeVisible()
})

test('łączenie i odłączanie Facebooka', async ({ game }) => {
  const owner = await game.play()
  const { page, id } = owner
  await page.goto('/konto/polaczone')
  await page.getByRole('link', { name: 'Połącz z Facebook' }).click()
  await approve(page, `fb${id}`, 'ktokolwiek@example.test')
  await expect(page.getByText('Konto zostało połączone z Twoją postacią.')).toBeVisible()

  const rival = await game.play()
  await rival.goto('/konto/polaczone')
  await rival.page.getByRole('link', { name: 'Połącz z Facebook' }).click()
  await approve(rival.page, `fb${id}`, 'inny@example.test')
  await expect(rival.page.getByText('To konto jest już połączone z inną postacią.')).toBeVisible()

  await owner.act('Odłącz Facebook', 'Konto Facebook zostało odłączone', { confirm: true })
  expect((await owner.row()).facebookId).toBeNull()
})
