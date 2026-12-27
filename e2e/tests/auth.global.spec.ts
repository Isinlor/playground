import { expect, PASSWORD, test } from '../support/fixtures.ts'

test('zamknięta rejestracja, limit graczy i zamknięta gra', async ({ game }) => {
  const player = await game.createPlayer()
  const page = await game.guest()
  const login = async () => {
    await page.goto('/logowanie')
    await page.getByLabel('E-mail').fill(player.email)
    await page.getByLabel('Hasło').fill(PASSWORD)
    await page.getByRole('button', { name: 'Zaloguj się' }).click()
  }
  const flash = page.getByTestId('flash')

  await game.setSetting('registrationOpen', false)
  await game.setSetting('registrationClosedReason', 'Przebudowa bram.')
  await page.goto('/rejestracja')
  await expect(page.getByText('Rejestracja jest wyłączona. Przebudowa bram.')).toBeVisible()
  await game.setSetting('registrationOpen', true)

  await game.setSetting('maxOnline', 0)
  await login()
  await expect(flash).toContainText('maksymalnie 0 graczy')
  await game.setSetting('maxOnline', 1_000_000)

  await game.setSetting('closedByAdmin', 'Święto króla')
  await login()
  await expect(flash).toContainText('Powód: Święto króla')
  await game.setSetting('closedByAdmin', null)

  await login()
  await expect(page).toHaveURL('/miasto')
})
