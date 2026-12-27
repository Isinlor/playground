import { eq, isNull } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

// Redakcja przygotowuje jeden wspólny numer, więc testy idą po kolei.
test.describe.configure({ mode: 'default' })

test('gracz wysyła artykuł, redaktor go poprawia i wydaje numer', async ({ game }) => {
  const { articles } = game.schema
  await game.db.delete(articles).where(isNull(articles.issueId))
  const hero = await game.play()
  await hero.goto('/gazeta/poczta')
  await expect(hero.page.getByRole('option', { name: 'Serwis władców' })).toHaveCount(0)
  await hero.act('Wyślij', /Wybierz dział|Tytuł|Treść/)
  const title = `Kury drożeją ${hero.id}`
  await hero.page.getByLabel('Dział').selectOption('Nowości')
  await hero.page.getByLabel('Tytuł').fill(title)
  await hero.page.getByRole('textbox', { name: 'Treść' }).fill('Jajko kosztuje fortune.')
  await hero.act('Wyślij', 'Poczta została wysłana')
  await expect(hero.page).toHaveURL(/\/gazeta$/)
  await hero.goto('/gazeta/redakcja')
  await expect(hero.page.getByRole('alert')).toContainText('Nie masz uprawnień')

  const editor = await game.play({ roles: [14] })
  await editor.goto('/gazeta')
  await editor.page.getByRole('link', { name: 'Redakcja Głosu Orodlinu' }).click()
  await editor.section('Nowości').getByRole('link', { name: 'Popraw' }).click()
  await editor.page.getByRole('textbox', { name: 'Treść' }).fill('Jajko kosztuje fortunę.')
  await editor.page.getByLabel('Dział').selectOption('Sensacje')
  await editor.act('Zapisz', 'Artykuł został zmodyfikowany')
  await editor.section('Sensacje').getByRole('link', { name: title }).click()
  await expect(editor.page.getByText('Jajko kosztuje fortunę.')).toBeVisible()

  // Redaktor dorzuca własny artykuł i wyrzuca zbędny.
  await editor.goto('/gazeta/poczta')
  await editor.page.getByLabel('Dział').selectOption('Humor')
  await editor.page.getByLabel('Tytuł').fill(`Żart ${editor.id}`)
  await editor.page.getByRole('textbox', { name: 'Treść' }).fill('Wchodzi krasnolud do karczmy.')
  await editor.act('Wyślij', 'Artykuł został dodany')
  await expect(editor.page).toHaveURL(/\/gazeta\/redakcja$/)
  await game.db.insert(articles).values({ section: 'gossip', title: 'Zbędny', body: 'Nic.' })
  await editor.page.reload()
  await editor.act('Wyrzuć', 'Artykuł został wykasowany', {
    within: editor.section('Ploty'),
    confirm: true,
  })
  await editor.act('Publikuj najnowszy numer', 'Opublikowałeś najnowszy numer', { confirm: true })
  await expect(editor.page).toHaveURL(/\/gazeta\/numer\/\d+$/)
  const [published] = await game.db.select().from(articles).where(eq(articles.title, title))
  expect(published).toMatchObject({ section: 'sensations', editorId: editor.id })
  expect(published!.issueId).not.toBeNull()
  expect(await game.db.select().from(articles).where(isNull(articles.issueId))).toHaveLength(0)

  await editor.goto(`/gazeta/artykul/${published!.id}/edycja`)
  await expect(editor.page.getByText('Opublikowanego artykułu nie można już zmienić')).toBeVisible()
})

test('czytelnik przegląda numer, artykuły i komentarze', async ({ game }) => {
  const { articles, comments, newspaperIssues, newspaperVisits, unvisited } = game.schema
  const [old] = await game.db.insert(newspaperIssues).values({}).returning()
  const [issue] = await game.db.insert(newspaperIssues).values({}).returning()
  const [first, second] = await game.db
    .insert(articles)
    .values([
      { issueId: issue!.id, section: 'news', title: 'Otwarcie', body: 'Początek numeru.' },
      { issueId: issue!.id, section: 'humour', title: 'Zamknięcie', body: 'Koniec numeru.' },
    ])
    .returning()
  const hero = await game.play()
  await game.db.insert(unvisited).values({ playerId: hero.id, kind: 'newspaper' }).onConflictDoNothing()
  await game.db.insert(newspaperVisits).values({
    playerId: hero.id,
    visitedAt: new Date(Date.now() - 60 * 60 * 1000),
  })
  await game.db.insert(comments).values({ articleId: second!.id, body: 'Dobre!' })

  await hero.goto('/gazeta')
  await hero.page.getByRole('link', { name: 'Czytaj najnowszy numer' }).click()
  await expect(hero.page.getByRole('heading', { level: 1 })).toContainText(`numer ${issue!.id}`)
  // Komentarz powstał po poprzedniej wizycie, więc artykuł jest oznaczony.
  await expect(hero.section('Humor').getByText('nowe', { exact: true })).toBeVisible()
  await expect(hero.section('Nowości').getByText('nowe', { exact: true })).toHaveCount(0)
  await expect(async () => {
    const markers = await game.db.select().from(unvisited).where(eq(unvisited.playerId, hero.id))
    expect(markers.map((marker) => marker.kind)).not.toContain('newspaper')
  }).toPass()

  await hero.page.getByRole('link', { name: 'Otwarcie' }).click()
  await expect(hero.page.getByText('Początek numeru.')).toBeVisible()
  await expect(async () => {
    const [row] = await game.db.select().from(articles).where(eq(articles.id, first!.id))
    expect(row!.views).toBe(1)
  }).toPass()
  await hero.page.getByRole('textbox', { name: 'Twój komentarz' }).fill('Czekam na więcej.')
  await hero.act('Dodaj komentarz', 'Komentarz dodany!')
  await hero.page.getByRole('link', { name: 'Następna strona' }).click()
  await expect(hero.page.getByText('Koniec numeru.')).toBeVisible()

  await hero.goto('/gazeta/archiwum')
  await expect(hero.page.getByRole('link', { name: `Numer ${old!.id}`, exact: true })).toBeVisible()
  await expect(hero.page.getByRole('link', { name: `Numer ${issue!.id}`, exact: true })).toHaveCount(0)
})

test('serwis władców jest tylko dla władców, a nieopublikowane teksty dla redakcji', async ({ game }) => {
  const { articles, playerRoles } = game.schema
  const ruler = await game.play({ roles: [1] })
  await ruler.goto('/gazeta/poczta')
  await ruler.page.getByLabel('Dział').selectOption('Serwis władców')
  await ruler.page.getByLabel('Tytuł').fill('Orędzie')
  await ruler.page.getByRole('textbox', { name: 'Treść' }).fill('Mieszkańcy!')
  await game.db.delete(playerRoles).where(eq(playerRoles.playerId, ruler.id))
  await ruler.act('Wyślij', 'W tym dziale piszą tylko władcy')

  const [draft] = await game.db
    .insert(articles)
    .values({ section: 'news', title: 'Tajne', body: 'Szkic.' })
    .returning()
  await ruler.goto(`/gazeta/artykul/${draft!.id}`)
  await expect(ruler.page.getByRole('alert')).toContainText('nie został jeszcze opublikowany')
  await game.db.delete(articles).where(isNull(articles.issueId))

  const editor = await game.play({ roles: [14] })
  await editor.goto('/gazeta/redakcja')
  await expect(editor.page.getByRole('button', { name: 'Publikuj najnowszy numer' })).toBeDisabled()
})
