import type { LibraryText } from '@orodlin/server/modules/library/schema'
import { eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

async function shelve(game: Game, author: Session, fields: Partial<LibraryText> = {}): Promise<LibraryText> {
  const [row] = await game.db
    .insert(game.schema.libraryTexts)
    .values({
      kind: 'tale',
      title: `Baśń ${crypto.randomUUID()}`,
      body: 'Dawno, dawno temu…',
      authorId: author.id,
      authorName: author.name,
      acceptedAt: new Date(),
      ...fields,
    })
    .returning()
  return row!
}
const textRow = async (game: Game, id: number) => {
  const { libraryTexts } = game.schema
  const [row] = await game.db.select().from(libraryTexts).where(eq(libraryTexts.id, id))
  return row
}
async function logOf(game: Game, playerId: number): Promise<string> {
  const { logEntries } = game.schema
  const rows = await game.db.select().from(logEntries).where(eq(logEntries.playerId, playerId))
  return rows.map((row) => row.body).join('\n')
}

test('autor zaczyna serię, a potem dopisuje do niej kolejną część', async ({ game }) => {
  const { librarySeries, libraryTexts } = game.schema
  const librarian = await game.createPlayer({ roles: [15] })
  const hero = await game.play({ gender: 'female' })
  await hero.goto('/biblioteka')
  await hero.page.getByRole('link', { name: 'Dodaj tekst' }).click()
  await hero.act('Dodaj', /Wybierz typ|Tytuł|Treść/)

  const saga = `Saga ${hero.id}`
  const write = async (part: string) => {
    await hero.page.getByLabel('Typ', { exact: true }).selectOption('Poezja')
    await hero.page.getByLabel('Tytuł').fill(`${part} ${hero.id}`)
    await hero.page.getByRole('textbox', { name: 'Treść' }).fill('Szumi [i]las[/i], cholernie szumi.')
  }
  await write('Pieśń pierwsza')
  await hero.page.getByLabel('Seria').selectOption('nowa seria')
  await hero.page.getByLabel('Nazwa nowej serii').fill(saga)
  await hero.act('Dodaj', 'Dodałaś już tekst do listy oczekujących')
  await expect(hero.page).toHaveURL(/\/biblioteka$/)
  const [series] = await game.db.select().from(librarySeries).where(eq(librarySeries.authorId, hero.id))
  expect(series!.title).toBe(saga)
  expect(await logOf(game, librarian.id)).toContain('Nowy tekst pojawił się do zatwierdzenia')

  // Druga seria o tej samej nazwie tylko myliłaby czytelników.
  await hero.goto('/biblioteka/dodaj')
  await write('Pieśń druga')
  await hero.page.getByLabel('Seria').selectOption('nowa seria')
  await hero.page.getByLabel('Nazwa nowej serii').fill(saga.toUpperCase())
  await hero.act('Dodaj', 'Masz już serię o tej nazwie')

  await game.db.update(libraryTexts).set({ acceptedAt: new Date() }).where(eq(libraryTexts.authorId, hero.id))
  await hero.goto(`/biblioteka/seria/${series!.id}`)
  await expect(hero.page.getByRole('heading', { level: 1 })).toContainText(saga)
  await hero.page.getByRole('link', { name: 'Dopisz kolejną część' }).click()
  await write('Pieśń druga')
  await hero.act('Dodaj', 'do listy oczekujących')
  const mine = await game.db.select().from(libraryTexts).where(eq(libraryTexts.authorId, hero.id))
  expect(mine.map((text) => text.seriesId)).toEqual([series!.id, series!.id])
})

test('nie można dopisywać do cudzej serii', async ({ game }) => {
  const { librarySeries } = game.schema
  const hero = await game.play()
  const [series] = await game.db
    .insert(librarySeries)
    .values({ authorId: hero.id, title: `Moja ${hero.id}` })
    .returning()
  await hero.goto('/biblioteka/dodaj')
  await hero.page.getByLabel('Typ', { exact: true }).selectOption('Proza')
  await hero.page.getByLabel('Tytuł').fill('Ciąg dalszy')
  await hero.page.getByRole('textbox', { name: 'Treść' }).fill('I żyli długo.')
  await hero.page.getByLabel('Seria').selectOption(series!.title)
  const other = await game.createPlayer()
  await game.db.update(librarySeries).set({ authorId: other.id }).where(eq(librarySeries.id, series!.id))
  await hero.act('Dodaj', 'Możesz kontynuować tylko własne serie')
})

test('czytelnik filtruje półkę, czyta, ocenia i komentuje', async ({ game }) => {
  const author = await game.play()
  const { librarySeries, libraryRatings, libraryReads } = game.schema
  const [series] = await game.db
    .insert(librarySeries)
    .values({ authorId: author.id, title: `Cykl ${author.id}` })
    .returning()
  const text = await shelve(game, author, { kind: 'book', seriesId: series!.id })
  const hero = await game.play()
  const table = hero.page.getByRole('table')

  await hero.goto('/biblioteka/ksiegi')
  await hero.page.getByRole('radio', { name: 'autorów' }).check()
  await table.getByRole('link', { name: author.name }).click()
  await expect(table.getByRole('row').filter({ hasText: text.title })).toContainText('nowy')
  await hero.page.getByLabel('Pokaż', { exact: true }).selectOption('Przeczytane')
  await expect(hero.page.getByText('Nie ma tu takich tekstów.')).toBeVisible()

  await hero.goto('/biblioteka/ksiegi')
  await hero.page.getByRole('radio', { name: 'serii' }).check()
  await table.getByRole('link', { name: series!.title }).click()
  await expect(hero.page.getByRole('link', { name: 'Dopisz kolejną część' })).toHaveCount(0)
  await table.getByRole('link', { name: text.title }).click()
  await expect(hero.page.getByText('Dawno, dawno temu…')).toBeVisible()
  await expect(async () => {
    expect((await textRow(game, text.id))!.views).toBe(1)
    expect(await game.db.select().from(libraryReads).where(eq(libraryReads.textId, text.id))).toHaveLength(1)
  }).toPass()

  await hero.act('Oceń', 'Wybierz ocenę')
  await hero.page.getByLabel('Ocena od 1 do 10').selectOption('8')
  await hero.act('Oceń', 'Twoja ocena została zapisana')
  await expect(hero.section('Oceny')).toContainText(
    'Średnia czytelników: 8, bibliotekarzy: brak, Twoja ocena: 8',
  )
  await hero.page.getByLabel('Ocena od 1 do 10').selectOption('9')
  await hero.act('Oceń', 'Twoja ocena została zapisana')
  const ratings = await game.db.select().from(libraryRatings).where(eq(libraryRatings.textId, text.id))
  expect(ratings.map((rating) => rating.score)).toEqual([9])

  await hero.page.getByRole('textbox', { name: 'Twój komentarz' }).fill('Wzruszające.')
  await hero.act('Dodaj komentarz', 'Komentarz dodany!')

  await author.goto(`/biblioteka/tekst/${text.id}`)
  await expect(author.page.getByText('Własnych tekstów nie można oceniać.')).toBeVisible()
  await expect(author.section('Bibliotekarz')).toHaveCount(0)
})

test('oceny odrzucone po zmianie autora lub stanu tekstu', async ({ game }) => {
  const { libraryTexts } = game.schema
  const author = await game.play()
  const text = await shelve(game, author)
  const hero = await game.play()
  await hero.goto(`/biblioteka/tekst/${text.id}`)
  await expect(hero.page.getByText('czytań: 1')).toBeVisible()
  await hero.page.getByLabel('Ocena od 1 do 10').selectOption('5')
  const change = (fields: Partial<LibraryText>) =>
    game.db.update(libraryTexts).set(fields).where(eq(libraryTexts.id, text.id))
  await change({ acceptedAt: null })
  await hero.act('Oceń', 'czeka jeszcze na decyzję bibliotekarza')
  await change({ acceptedAt: new Date(), authorId: hero.id })
  await hero.goto(`/biblioteka/tekst/${text.id}`)
  await expect(hero.page.getByRole('button', { name: 'Oceń' })).toHaveCount(0)
  await change({ acceptedAt: null })
  await hero.goto(`/biblioteka/tekst/${text.id}`)
  await expect(hero.page.getByRole('alert')).toContainText('Nie ma takiego tekstu')
})

test('bibliotekarz przyjmuje, poprawia, wycofuje i usuwa teksty', async ({ game }) => {
  const author = await game.play()
  const text = await shelve(game, author, { acceptedAt: null })
  const librarian = await game.play({ roles: [15] })
  const { page } = librarian
  await librarian.goto('/biblioteka')
  await page.getByRole('link', { name: 'Panel Bibliotekarza' }).click()
  await page.getByRole('link', { name: text.title }).click()

  await page.getByRole('button', { name: 'Modyfikuj' }).click()
  await page.getByLabel('Typ', { exact: true }).selectOption('Warsztaty Literackie')
  await page.getByRole('textbox', { name: 'Treść' }).fill('Dawno temu.')
  await librarian.act('Zapisz', 'Zmodyfikowano tekst')
  expect(await textRow(game, text.id)).toMatchObject({ kind: 'workshop', body: 'Dawno temu.' })

  await librarian.act('Zaakceptuj', 'Tekst dodany do biblioteki!')
  await expect(page).toHaveURL(/\/poczekalnia$/)
  expect((await textRow(game, text.id))!.acceptedAt).not.toBeNull()

  await librarian.goto(`/biblioteka/tekst/${text.id}`)
  await librarian.act('Przesuń do oczekujących', 'przeniesiony do oczekujących')
  expect((await textRow(game, text.id))!.acceptedAt).toBeNull()

  await librarian.goto(`/biblioteka/tekst/${text.id}`)
  await librarian.act('Usuń', 'Tekst wykasowany!', { confirm: true })
  expect(await textRow(game, text.id)).toBeUndefined()
  const log = await logOf(game, author.id)
  expect(log).toContain('postanowił go zaakceptować')
  expect(log).toContain('przeniesiony przez bibliotekarza')
  expect(log).toContain('postanowił go odrzucić')

  await author.goto('/biblioteka/poczekalnia')
  await expect(author.page.getByRole('alert')).toContainText('Nie masz uprawnień')
})

test('decyzji bibliotekarza nie podejmuje się dwa razy', async ({ game }) => {
  const { libraryTexts } = game.schema
  const author = await game.play()
  const text = await shelve(game, author, { acceptedAt: null })
  const librarian = await game.play({ roles: [15] })
  const accept = (acceptedAt: Date | null) =>
    game.db.update(libraryTexts).set({ acceptedAt }).where(eq(libraryTexts.id, text.id))
  await librarian.goto(`/biblioteka/tekst/${text.id}`)
  await expect(librarian.page.getByRole('button', { name: 'Zaakceptuj' })).toBeVisible()
  await accept(new Date())
  await librarian.act('Zaakceptuj', 'Ten tekst jest już w bibliotece')
  await expect(librarian.page.getByRole('button', { name: 'Przesuń do oczekujących' })).toBeVisible()
  await accept(null)
  await librarian.act('Przesuń do oczekujących', 'Ten tekst już czeka na zatwierdzenie')
})

test('cały dorobek autora można przypisać innemu graczowi', async ({ game }) => {
  const { librarySeries, libraryTexts } = game.schema
  const author = await game.play()
  const heir = await game.createPlayer()
  const [series] = await game.db
    .insert(librarySeries)
    .values({ authorId: author.id, title: 'Dziedzictwo' })
    .returning()
  const first = await shelve(game, author, { seriesId: series!.id })
  await shelve(game, author, { kind: 'poetry' })
  // Tekst po kimś, kto odszedł: zostało tylko imię.
  const orphan = await shelve(game, author, { authorId: null, authorName: `Dawny ${author.id}` })
  const librarian = await game.play({ roles: [15] })

  const reassign = async (id: number) => {
    await librarian.goto(`/biblioteka/tekst/${id}`)
    await librarian.page.getByText('Zmień autora tekstów').click()
    await librarian.pickPlayer('Nowy autor', heir)
    await librarian.act('Przypisz teksty', `przypisane do gracza ${heir.name}`, { confirm: true })
  }
  await reassign(first.id)
  await reassign(orphan.id)
  const texts = await game.db.select().from(libraryTexts).where(eq(libraryTexts.authorId, heir.id))
  expect(texts).toHaveLength(3)
  expect(new Set(texts.map((text) => text.authorName))).toEqual(new Set([heir.name]))
  const [moved] = await game.db.select().from(librarySeries).where(eq(librarySeries.id, series!.id))
  expect(moved!.authorId).toBe(heir.id)
})

test('regulamin biblioteki', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/biblioteka')
  await hero.page.getByRole('link', { name: 'Regulamin Biblioteki' }).click()
  await expect(hero.section('Zasady dodawania tekstów').getByRole('listitem').first()).toBeVisible()
  await expect(hero.section('Zasady komentowania tekstów').getByRole('listitem').first()).toBeVisible()
})
