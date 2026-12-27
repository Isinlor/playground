import { expect, test } from '../support/fixtures.ts'

/** Testy grające o wspólne pule są w `casino.global.spec.ts`. */

test('kasyno działa tylko w Pirackiej Przystani i tylko dla żywych', async ({ game }) => {
  const hero = await game.play({ location: 'altara' })
  for (const path of ['/kasyno', '/kasyno/oczko']) {
    await hero.goto(path)
    await expect(hero.page.getByRole('alert')).toBeVisible()
  }
  await hero.set({ location: 'town3', hp: 0 })
  await hero.goto('/kasyno/oczko')
  await expect(hero.page.getByRole('alert')).toContainText(/martw/i)
  await hero.set({ hp: 15 })
  await hero.goto('/kasyno')
  await expect(hero.page.getByText('W środku dolnego pokładu')).toBeVisible()
  await hero.page.getByRole('link', { name: 'Zagraj z Rekinowym Drewutem w Oczko' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Oczko', level: 1 })).toBeVisible()
})

test('szulernia działa tylko w Altarze i Ardulith', async ({ game }) => {
  const hero = await game.play({ location: 'town3' })
  for (const path of ['/gry', '/gry/loteria', '/gry/jednocyca-ladacznica']) {
    await hero.goto(path)
    await expect(hero.page.getByRole('alert')).toBeVisible()
  }
  await hero.set({ location: 'ardulith' })
  await hero.goto('/gry')
  await expect(hero.page.getByText('Wchodzisz do ciemnego, niskiego budynku.')).toBeVisible()
  await hero.page.getByRole('link', { name: 'Loteria' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Wielka Loteria' })).toBeVisible()
  await hero.page.getByRole('link', { name: 'Wróć' }).click()
  await hero.page.getByRole('link', { name: 'Jednocyca Ladacznica' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Jednocyca Ladacznica' })).toBeVisible()
})
