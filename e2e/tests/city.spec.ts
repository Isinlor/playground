import { PLACES } from '@orodlin/shared'
import { expect, test } from '../support/fixtures.ts'

test('mapa miasta prowadzi do jego budynków', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/miasto')
  const main = hero.page.getByRole('main')
  await expect(main.getByRole('heading', { name: 'Meredith' })).toBeVisible()
  await expect(main.getByRole('link', { name: 'Arena Walk' })).toHaveAttribute('href', PLACES.arena.path)
  await expect(main.getByRole('link', { name: 'Magiczna Wieża' })).toHaveAttribute('href', PLACES.tower.path)
  await hero.set({ location: 'ardulith' })
  await hero.goto('/miasto')
  await expect(main.getByRole('link', { name: 'Krasnoludzki Bank' })).toBeVisible()
  await expect(main.getByRole('link', { name: 'Magiczna Wieża' })).toHaveCount(0)
})

test('płatne ogłoszenie, które może usunąć książę', async ({ game }) => {
  const hero = await game.play({ gold: 1000, level: 2 })
  await hero.goto('/miasto')
  await hero.page.getByText('Dodaj ogłoszenie (1 000 sztuk złota)').click()
  const title = `Szukam klanu ${hero.id}`
  await hero.page.getByLabel('Tytuł').fill(title)
  await hero.page.getByLabel('Tekst').fill('Znam się na kowalstwie.')
  await hero.act('Dodaj ogłoszenie', 'za 1 000 sztuk złota')
  expect((await hero.row()).gold).toBe(0)

  const prince = await game.play({ roles: [1] })
  await prince.goto('/miasto')
  const card = prince.page.getByRole('article').filter({ hasText: title })
  await prince.act(card.getByRole('button', { name: 'Usuń' }), 'Ogłoszenie zostało usunięte', {
    confirm: true,
  })
  await expect(prince.page.getByText(title)).toHaveCount(0)
})

test('wyjścia z miasta prowadzą w teren', async ({ game }) => {
  const exits = [
    { from: 'ardulith', link: 'Kopalnia w górach', to: 'mountains' },
    { from: 'town3', link: 'Plaża', to: 'beach' },
    { from: 'town3', link: 'Grota Piratów', to: 'cave' },
  ] as const
  const hero = await game.play()
  for (const { from, link, to } of exits) {
    await hero.set({ location: from })
    await hero.goto('/miasto')
    await hero.act(link, 'Opuszczasz miasto', { confirm: true })
    expect((await hero.row()).location).toBe(to)
  }
})

test('opowieść o różdżce Nubii ma dwa zakończenia', async ({ game }) => {
  const hero = await game.play({ gold: 0 })
  const staff = { name: 'Różdżka Nubii', type: 'staff', power: 1 } as const
  await hero.giveItem(staff)
  await hero.goto('/miasto')
  await hero.act('Zatrzymaj ją dla siebie', 'Otrzymujesz 10 000 sztuk złota')
  expect((await hero.row()).gold).toBe(10_000)
  await hero.giveItem(staff)
  await hero.goto('/miasto')
  await hero.act('Oddaj różdżkę', 'Otrzymujesz 100 000 sztuk złota')
  const row = await hero.row()
  expect(row.gold).toBe(110_000)
  expect(row.level).toBeGreaterThan(1)
})
