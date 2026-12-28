import { changeBehind } from '../support/exploration.ts'
import { expect, test } from '../support/fixtures.ts'

const PLACES = [
  {
    location: 'mountains',
    path: '/gory',
    name: 'Góry Migotliwe',
    town: 'ardulith',
    trail: 'Agarakar',
    city: 'Agarakar',
  },
  {
    location: 'beach',
    path: '/plaza',
    name: 'Plaża',
    town: 'town3',
    trail: 'Pirackiej Przystani',
    city: 'Piracka Przystań',
  },
  {
    location: 'cave',
    path: '/grota-piratow',
    name: 'Grota Piratów',
    town: 'town3',
    trail: 'Pirackiej Przystani',
    city: 'Piracka Przystań',
  },
] as const

for (const { location, path, name, town, trail } of PLACES) {
  test(`${name}: opis miejsca i ścieżka do miasta`, async ({ game }) => {
    const hero = await game.play({ location })
    await hero.goto(path)
    await expect(hero.page.getByRole('heading', { name, level: 1 })).toBeVisible()
    await expect(hero.page.getByRole('link', { name: /^Zwiedzaj/ })).toHaveAttribute('href', '/wyprawa')

    await changeBehind(hero, path, hero.page.getByRole('button', { name: /^Wąska/ }), { hp: 0 })
    await hero.act(`Wąska ścieżka do ${trail}`, 'Nie możesz podróżować, ponieważ jesteś martwy!')
    await hero.set({ hp: 1 })
    await hero.goto(path)
    await hero.act(`Wąska ścieżka do ${trail}`, `Dotarłeś do ${trail}.`)
    await expect(hero.page).toHaveURL('/miasto')
    expect(await hero.row()).toMatchObject({ location: town, hp: 1 })
  })
}

test('Las: wyrąb, zwiedzanie i stajnia zamiast ścieżki', async ({ game }) => {
  const hero = await game.play({ location: 'forest' })
  await hero.goto('/las')
  await expect(hero.page.getByText('Witaj w Lesie Krętych Ścieżek')).toBeVisible()
  await expect(hero.page.getByRole('link', { name: 'Idź rąbać drewno' })).toHaveAttribute('href', '/wyrab')
  await expect(hero.page.getByRole('main').getByRole('link', { name: 'Stajnia' })).toHaveAttribute(
    'href',
    '/stajnia',
  )
  await expect(hero.page.getByRole('button', { name: /ścieżka/ })).toHaveCount(0)

  // Ten sam widok na ekranie, a gracz jest już gdzie indziej.
  await hero.set({ location: 'mountains' })
  await hero.goto('/gory')
  await expect(hero.page.getByRole('link', { name: 'Idź do kopalni' })).toHaveAttribute(
    'href',
    '/kopalnia-gorska',
  )
  await hero.set({ location: 'forest' })
  await hero.act('Wąska ścieżka do Agarakar', 'Z lasu nie prowadzi do miasta żadna bezpieczna ścieżka.')
  await hero.set({ location: 'jail' })
  await hero.goto('/las')
  await expect(hero.page.getByRole('link', { name: 'Idź rąbać drewno' })).toHaveCount(0)
})

test('dusza zmarłego wraca do szpitala w najbliższym mieście', async ({ game }) => {
  const hero = await game.play({ location: 'forest', hp: 0, gender: 'female' })
  await changeBehind(hero, '/las', hero.page.getByRole('button', { name: 'Powrót do: Meredith' }), { hp: 5 })
  await expect(hero.page.getByRole('link', { name: 'Zwiedzaj las' })).toHaveCount(0)
  await hero.act('Powrót do: Meredith', 'Nie potrzebujesz wskrzeszenia!')
  await hero.set({ hp: 0 })
  await hero.goto('/las')
  await hero.act(
    'Powrót do: Meredith',
    'Ponieważ jesteś martwa, twa dusza podąża z powrotem do szpitala w Meredith.',
  )
  await expect(hero.page).toHaveURL('/uzdrowiciel')
  expect(await hero.row()).toMatchObject({ location: 'altara', hp: 0 })

  for (const { location, path, town, city } of PLACES) {
    await hero.set({ location })
    await hero.goto(path)
    await hero.act(`Powrót do: ${city}`, 'twa dusza podąża z powrotem do szpitala')
    expect(await hero.row()).toMatchObject({ location: town })
  }
})

test('pustelnik wskrzesza za ofiarę albo każe czekać na czar', async ({ game }) => {
  const hero = await game.play({ location: 'mountains', hp: 0, maxHp: 30, level: 10, exp: 1000, gold: 0 })
  await hero.goto('/gory')
  await hero.page.getByRole('button', { name: 'Pozostań na miejscu' }).click()
  const hermit = hero.section('Pustelnik')
  await expect(hermit).toContainText('Twoje ciało odnalazł mieszkający w pobliżu pustelnik.')
  const offering = Number((await hermit.getByText('Ofiara:').innerText()).replace(/\D/g, ''))
  expect(offering).toBeGreaterThan(0)
  await hero.act('Skorzystaj z pobłogosławionej wody', 'Nie możesz zostać wskrzeszony. Potrzebujesz')

  await hero.page.getByRole('button', { name: 'Zaczekaj, aż pustelnik przygotuje czar' }).click()
  await expect(hermit).toContainText('Czar zadziała przy najbliższym resecie:')
  await hero.page.getByRole('button', { name: 'Wróć' }).click()
  await hero.page.getByRole('button', { name: 'Pozostań na miejscu' }).click()

  await hero.set({ gold: offering + 7 })
  await hero.act(
    'Skorzystaj z pobłogosławionej wody',
    'Zostałeś wskrzeszony, ale straciłeś 20 Punktów Doświadczenia.',
  )
  await expect(hero.page.getByRole('link', { name: 'Zwiedzaj góry' })).toBeVisible()
  expect(await hero.row()).toMatchObject({ gold: 7, hp: 30, exp: 980, location: 'mountains' })
})
