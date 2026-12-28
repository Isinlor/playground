import { HERO } from '../support/combat.ts'
import { expect, type Game, test } from '../support/fixtures.ts'

/** Zostawia w świecie tylko podane zdarzenie. */
async function happen(game: Game, name?: 'fire_in_forest' | 'trees_on_ground', main = true): Promise<void> {
  const { worldEvents } = game.schema
  await game.db.delete(worldEvents)
  if (!name) return
  await game.db
    .insert(worldEvents)
    .values({ name, good: name === 'trees_on_ground', mainResets: main ? 2 : 0, afterResets: 2 })
}

test('pożar zamyka las, a wichura i zgliszcza zmieniają jego opis', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'forest' })
  await hero.goto('/wyprawa')
  await expect(hero.page.getByRole('button', { name: 'Wędruj' })).toBeVisible()
  await happen(game, 'fire_in_forest')
  await hero.act('Wędruj', 'Las płonie! Nie możesz go zwiedzać.')
  await hero.goto('/wyprawa')
  await expect(hero.page.getByText('Las płonie! Nie możesz go zwiedzać.')).toBeVisible()
  await expect(hero.page.getByRole('button', { name: 'Wędruj' })).toHaveCount(0)
  await hero.goto('/las')
  await expect(hero.page.getByText('Czarny dym był widoczny na długo')).toBeVisible()
  await expect(hero.page.getByRole('link', { name: 'Zwiedzaj las' })).toHaveCount(0)
  await expect(hero.page.getByRole('link', { name: 'Idź rąbać drewno' })).toHaveCount(0)

  await happen(game, 'fire_in_forest', false)
  await hero.goto('/las')
  await expect(hero.page.getByText('świadcząc o niedawnym pożarze')).toBeVisible()
  await expect(hero.page.getByRole('link', { name: 'Zwiedzaj las' })).toBeVisible()
  await happen(game, 'trees_on_ground')
  await hero.goto('/las')
  await expect(hero.page.getByText('Przez las przeszła potężna wichura')).toBeVisible()
  await happen(game)
})

test('pula kawałków mapy skarbów wyczerpuje się i rośnie po resecie', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'altara' })
  await hero.goto('/kanaly')
  const before = await game.getSetting('maps')
  await game.setSetting('maps', 1)
  await hero.roll(8, 50)
  await hero.act('Tak, zwiedzaj kanały', 'Zdobywasz 1 kawałek mapy skarbów.')
  expect(await game.getSetting('maps')).toBe(0)
  await hero.roll(8, 50, 0)
  await hero.act('Zwiedzaj dalej', 'Nic nie znajdujesz.')
  expect(await game.getSetting('maps')).toBe(0)
  expect(await hero.row()).toMatchObject({ mapPieces: 1 })

  await game.reset('main')
  expect(await game.getSetting('maps')).toBe(5)
  await game.setSetting('maps', before)
})

test('reset kończy oczekiwanie u pustelnika', async ({ game }) => {
  const hero = await game.play({ location: 'forest', hp: 0, maxHp: 20 })
  await happen(game)
  await hero.goto('/las')
  await hero.page.getByRole('button', { name: 'Pozostań na miejscu' }).click()
  await hero.page.getByRole('button', { name: 'Zaczekaj, aż pustelnik przygotuje czar' }).click()
  await game.reset('small')
  await hero.goto('/las')
  await expect(hero.page.getByRole('link', { name: 'Zwiedzaj las' })).toBeVisible()
  expect(await hero.row()).toMatchObject({ hp: 20, location: 'forest' })
})
