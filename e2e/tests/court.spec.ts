import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('hol sądu pokazuje skład i prowadzi do przepisów', async ({ game }) => {
  const judge = await game.createPlayer({ roles: [8] })
  const alderman = await game.createPlayer({ roles: [10] })
  const lawyer = await game.createPlayer({ roles: [9] })
  const hero = await game.play()
  await hero.goto('/sad')
  for (const [group, player] of [
    ['Sędziowie', judge],
    ['Ławnicy', alderman],
    ['Prawnicy', lawyer],
  ] as const) {
    await expect(hero.page.getByRole('list', { name: group })).toContainText(player.name)
  }
  await hero.page.getByRole('link', { name: 'Przepisy' }).click()
  await hero.page.getByRole('link', { name: /^Kodeks Orodlin/ }).click()
  await expect(hero.page.getByRole('heading', { level: 1 })).toContainText('Kodeks Orodlin')
  await expect(hero.page.getByRole('button', { name: 'Zmień tekst' })).toHaveCount(0)
})

test('do sądu wchodzi się z miasta albo z lochów', async ({ game }) => {
  const hero = await game.play({ location: 'forest' })
  await hero.goto('/sad')
  await expect(hero.page.getByRole('alert')).toBeVisible()
  await hero.set({ location: 'ardulith' })
  await hero.goto('/sad')
  await expect(hero.section('Skład Sądu')).toBeVisible()
})

test('sędzia prowadzi sprawę: dodaje tekst, wypowiedzi i poprawki', async ({ game }) => {
  const { courtTexts, courtStatements } = game.schema
  const judge = await game.play({ roles: [1], location: 'forest' })
  const title = `Sprawa kury ${judge.id}`
  await judge.goto('/sad/sprawy')
  await judge.act('Dodaj tekst', /Tytuł|Treść/)
  await judge.page.getByLabel('Tytuł').fill(title)
  await judge.page.getByRole('textbox', { name: 'Treść' }).fill('Skradziono kurę.')
  await judge.act('Dodaj tekst', 'Dodano tekst')
  await expect(judge.page).toHaveURL(/\/sad\/\d+$/)
  const [text] = await game.db.select().from(courtTexts).where(eq(courtTexts.title, title))

  await judge.page.getByRole('textbox', { name: 'Wypowiedź' }).fill('Kura zeznaje [b]jutro[/b].')
  await judge.act('Dodaj wypowiedź', 'Wypowiedź dodana!')
  await expect(judge.page.getByRole('list', { name: 'Wypowiedzi' })).toContainText('Kura zeznaje jutro.')

  await judge.page.getByRole('button', { name: 'Zmień tekst' }).click()
  await judge.page.getByRole('textbox', { name: 'Treść' }).fill('Kura się znalazła.')
  await judge.act('Zapisz', 'Zmieniono tekst')
  await expect(judge.page.getByText('Kura się znalazła.')).toBeVisible()

  const hero = await game.play()
  await hero.goto('/sad/sprawy')
  await hero.page.getByRole('link', { name: title }).click()
  await expect(hero.page.getByText('Kura zeznaje')).toBeVisible()
  await expect(hero.page.getByRole('textbox', { name: 'Wypowiedź' })).toHaveCount(0)

  await judge.act('Skasuj', 'Wypowiedź skasowana!', { confirm: true })
  expect(
    await game.db.select().from(courtStatements).where(eq(courtStatements.textId, text!.id)),
  ).toHaveLength(0)
})

test('w wyrokach nie ma rozprawy, a tekstów nie dodaje byle kto', async ({ game }) => {
  const { courtTexts, playerRoles } = game.schema
  const judge = await game.play({ roles: [1] })
  const [verdict] = await game.db
    .insert(courtTexts)
    .values({ kind: 'verdict', title: `Wyrok ${judge.id}`, body: 'Winny.' })
    .returning()
  await judge.goto(`/sad/${verdict!.id}`)
  await expect(judge.page.getByText('Winny.')).toBeVisible()
  await expect(judge.section('Rozprawa')).toHaveCount(0)

  await judge.goto('/sad/wyroki')
  await judge.page.getByLabel('Tytuł').fill('Samozwańczy wyrok')
  await judge.page.getByRole('textbox', { name: 'Treść' }).fill('Niewinny.')
  await game.db.delete(playerRoles).where(eq(playerRoles.playerId, judge.id))
  await judge.act('Dodaj tekst', 'Nie masz uprawnień')
  await judge.goto('/sad/999999')
  await expect(judge.page.getByRole('alert')).toContainText('Nie ma takiego tekstu')
})
