import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('notatki: dodanie, poprawka i skasowanie', async ({ game }) => {
  const hero = await game.play()
  const { notes } = game.schema
  const mine = () => game.db.select().from(notes).where(eq(notes.playerId, hero.id))
  await hero.goto('/notatnik')
  await expect(hero.page.getByText('Notatnik jest jeszcze pusty')).toBeVisible()

  await hero.act('Dodaj wpis', /Notatka/)
  expect(await mine()).toHaveLength(0)

  await hero.page.getByRole('textbox', { name: 'Notatka' }).fill('Oddać [b]Kraterowi[/b] 100 sztuk złota')
  await hero.act('Dodaj wpis', 'Notatka dodana pomyślnie')
  const list = hero.page.getByRole('list', { name: 'Notatki' })
  await expect(list.getByText('Kraterowi')).toHaveCSS('font-weight', '700')

  await hero.page.getByRole('button', { name: 'Edytuj wpis' }).click()
  await list.getByRole('textbox', { name: 'Treść notatki' }).fill('Długi spłacone')
  await hero.act('Zapisz', 'Notatka zmieniona pomyślnie')
  await expect(list).toContainText('Długi spłacone')
  expect((await mine())[0]!.body).toBe('Długi spłacone')

  await hero.act('Skasuj wpis', 'Skasowałeś wpis', { confirm: true })
  expect(await mine()).toHaveLength(0)
})

test('nie da się zmienić notatki, której już nie ma', async ({ game }) => {
  const hero = await game.play({ gender: 'female' })
  const { notes } = game.schema
  await game.db.insert(notes).values({ playerId: hero.id, body: 'Ulotna myśl' })
  await hero.goto('/notatnik')
  await hero.page.getByRole('button', { name: 'Edytuj wpis' }).click()
  await game.db.delete(notes).where(eq(notes.playerId, hero.id))
  await hero.act('Zapisz', 'Nie ma takiego wpisu!')
  await expect(hero.page.getByText('Notatnik jest jeszcze pusty')).toBeVisible()
})

test('notatek przybywa, więc dzielą się na strony', async ({ game }) => {
  const hero = await game.play()
  await game.db
    .insert(game.schema.notes)
    .values(
      Array.from({ length: 26 }, (_, index) => ({ playerId: hero.id, body: `Wpis numer ${index + 1}.` })),
    )
  await hero.goto('/notatnik')
  const list = hero.page.getByRole('list', { name: 'Notatki' })
  await expect(list.getByRole('listitem')).toHaveCount(25)
  await hero.page.getByRole('button', { name: 'Strona 2' }).click()
  await expect(list.getByRole('listitem')).toHaveCount(1)
  await expect(list).toContainText('Wpis numer 1.')
})
