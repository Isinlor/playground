import { addLog } from '@orodlin/server/core/log'
import { expect, test } from '../support/fixtures.ts'

test('pasek stanu, menu i lista obecnych', async ({ game }) => {
  const hero = await game.play({ level: 3, gold: 12_345, energy: 40.5, class: 'mage' })
  await hero.goto('/miasto')
  const { page } = hero
  await expect(page.getByTestId('level')).toHaveText('3')
  await expect(page.getByTestId('gold')).toHaveText('12 345')
  await expect(page.getByRole('meter', { name: 'Mana' })).toBeVisible()
  await expect(page.getByRole('navigation', { name: 'Menu główne' }).getByRole('link')).toHaveText([
    'Meredith',
    'Statystyki',
    'Skarbiec',
    'Bogactwa',
    'Ekwipunek',
    'Targowisko',
    'Arena Walk',
  ])
  await expect(
    page.getByRole('region', { name: 'W krainie' }).getByRole('link', { name: hero.name }),
  ).toBeVisible()
})

test('motyw kolorów jest zapamiętywany', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/miasto')
  await hero.act('Ciemne kolory', 'Włączono ciemne kolory')
  await hero.page.reload()
  await expect(hero.page.locator('html')).toHaveAttribute('data-theme', 'dark')
  await hero.act('Jasne kolory', 'Włączono jasne kolory')
  await expect(hero.page.locator('html')).toHaveAttribute('data-theme', 'light')
})

test('licznik dziennika rośnie na żywo', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/miasto')
  await expect(hero.page.getByTestId('unread-log')).toHaveCount(0)
  await expect(async () => {
    await addLog(game.db, hero.id, 'Ktoś zapukał do Twoich drzwi.', 'other')
    await expect(hero.page.getByTestId('unread-log')).toBeVisible({ timeout: 1000 })
  }).toPass()
})

test('gość widzi stronę powitalną, a nieznany adres ma swój komunikat', async ({ game }) => {
  const page = await game.guest()
  await page.goto('/')
  await expect(page.getByRole('heading', { name: 'Witaj w Orodlinie' })).toBeVisible()
  await page.goto('/nie-ma-mnie')
  await expect(page.getByRole('heading', { name: 'Nie ma takiego miejsca' })).toBeVisible()
})
