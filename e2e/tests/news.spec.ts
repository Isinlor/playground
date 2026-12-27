import type { Gossip } from '@orodlin/server/modules/news/schema'
import { eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const STORY = 'Podobno pod Meredith widziano smoka.'
async function publishGossip(game: Game, fields: Partial<Gossip> = {}): Promise<Gossip> {
  const now = new Date()
  const [row] = await game.db
    .insert(game.schema.gossip)
    .values({
      title: `Smok ${crypto.randomUUID()}`,
      body: STORY,
      acceptedAt: now,
      publishedAt: now,
      ...fields,
    })
    .returning()
  return row!
}
async function logOf(game: Game, hero: Session): Promise<string> {
  const { logEntries } = game.schema
  const rows = await game.db.select().from(logEntries).where(eq(logEntries.playerId, hero.id))
  return rows.map((row) => row.body).join('\n')
}

test.describe('plotki', () => {
  test('gracz wysyła plotkę do poczekalni', async ({ game }) => {
    const hero = await game.play()
    await hero.goto('/plotki')
    await hero.page.getByRole('link', { name: 'Dodaj nową plotkę' }).click()
    await expect(hero.page.getByLabel('Tekst fabularny')).toHaveCount(0)
    await hero.act('Dodaj plotkę', /Tytuł|Treść/)
    const title = `Smok ${hero.id}`
    await hero.page.getByLabel('Tytuł').fill(title)
    await hero.page.getByRole('textbox', { name: 'Treść' }).fill('Widziałem [b]smoka[/b], kurwa!')
    await hero.act('Dodaj plotkę', 'Dodałeś już plotkę do poczekalni')
    await expect(hero.page).toHaveURL(/\/plotki$/)
    await expect(hero.page.getByText(title)).toHaveCount(0)
    const { gossip } = game.schema
    const [row] = await game.db.select().from(gossip).where(eq(gossip.title, title))
    expect(row).toMatchObject({ authorId: hero.id, fable: false, acceptedAt: null })
    expect(row!.body).toBe('Widziałem [b]smoka[/b], [kwiatek]!')
  })

  test('plotki fabularne rozgłaszają tylko obywatele', async ({ game }) => {
    const { gossip, playerRoles } = game.schema
    const hero = await game.play({ roles: [3], gender: 'female' })
    const title = `Zjawa ${hero.id}`
    await hero.goto('/plotki/dodaj')
    await hero.page.getByLabel('Tytuł').fill(title)
    await hero.page.getByRole('textbox', { name: 'Treść' }).fill('Nocą po murach chodzi zjawa.')
    await hero.page.getByLabel('Tekst fabularny').check()
    await game.db.delete(playerRoles).where(eq(playerRoles.playerId, hero.id))
    await hero.act('Dodaj plotkę', 'Nie możesz rozgłaszać plotek fabularnych')

    await game.db.insert(playerRoles).values({ playerId: hero.id, roleId: 3 })
    await hero.act('Dodaj plotkę', 'Dodałaś już plotkę do poczekalni')
    const [row] = await game.db.select().from(gossip).where(eq(gossip.title, title))
    expect(row!.fable).toBe(true)
  })

  test('poczekalnia: poprawka, przyjęcie i odrzucenie', async ({ game }) => {
    const author = await game.play()
    const { gossip } = game.schema
    const waiting = { authorId: author.id, body: STORY }
    const good = `Dobra ${author.id}`
    const bad = `Zła ${author.id}`
    await game.db.insert(gossip).values([
      { ...waiting, title: good },
      { ...waiting, title: bad },
    ])
    const prince = await game.play({ roles: [5] })
    await prince.goto('/plotki')
    await prince.page.getByRole('link', { name: 'Sprawdź oczekujące plotki' }).click()

    await prince.section(good).getByRole('button', { name: 'Popraw' }).click()
    await prince.section(good).getByRole('textbox', { name: 'Treść' }).fill('Smok okazał się jaszczurką.')
    await prince.act('Zapisz', 'Zmodyfikowano tekst', { within: prince.section(good) })
    await expect(prince.section(good)).toContainText('jaszczurką')

    await prince.act('Zaakceptuj', 'Tekst dodany do Plotek!', { within: prince.section(good) })
    await expect(prince.section(good)).toHaveCount(0)
    await prince.act('Odrzuć', 'Tekst wykasowany!', { within: prince.section(bad), confirm: true })
    await expect(prince.section(bad)).toHaveCount(0)

    const rows = await game.db.select().from(gossip).where(eq(gossip.authorId, author.id))
    expect(rows).toHaveLength(1)
    expect(rows[0]).toMatchObject({ title: good, body: 'Smok okazał się jaszczurką.', publishedAt: null })
    expect(rows[0]!.acceptedAt).not.toBeNull()
    const log = await logOf(game, author)
    expect(log).toContain(`${good}[/b] została zaakceptowana`)
    expect(log).toContain(`${bad}[/b] została odrzucona`)

    await author.goto('/plotki/poczekalnia')
    await expect(author.page.getByRole('alert')).toContainText('Nie masz uprawnień')
  })

  test('tej samej plotki nie rozpatrzy dwóch moderatorów', async ({ game }) => {
    const { gossip } = game.schema
    const title = `Podwójna ${crypto.randomUUID()}`
    await game.db.insert(gossip).values({ title, body: STORY })
    const prince = await game.play({ roles: [5] })
    await prince.goto('/plotki/poczekalnia')
    await expect(prince.section(title)).toBeVisible()
    await game.db.update(gossip).set({ acceptedAt: new Date() }).where(eq(gossip.title, title))
    await prince.act('Zaakceptuj', 'Nie ma takiej plotki w poczekalni', { within: prince.section(title) })
    await expect(prince.section(title)).toHaveCount(0)
  })

  test('nieopublikowanej plotki nie da się podejrzeć', async ({ game }) => {
    const story = await publishGossip(game, { publishedAt: null })
    const hero = await game.play()
    await hero.goto(`/plotki/${story.id}`)
    await expect(hero.page.getByRole('alert')).toContainText('Nie ma takiej plotki')
  })
})

test.describe('wieści', () => {
  test('władca ogłasza i poprawia wieść, a goście czytają ją przed bramą', async ({ game }) => {
    const ruler = await game.play({ roles: [1] })
    await ruler.goto('/wiesci')
    await ruler.page.getByRole('link', { name: 'Dodaj wieść' }).click()
    await ruler.act('Dodaj wieść', /Tytuł|Treść/)
    const title = `Nowy most ${ruler.id}`
    await ruler.page.getByLabel('Tytuł').fill(title)
    await ruler.page.getByRole('textbox', { name: 'Treść' }).fill('Otwarto [b]most[/b] & bramę.')
    await ruler.act('Dodaj wieść', 'Wieść dodana')
    await expect(ruler.page).toHaveURL(/\/wiesci$/)
    const { updates } = game.schema
    const [row] = await game.db.select().from(updates).where(eq(updates.title, title))

    const guest = await game.guest()
    await guest.goto('/aktualnosci')
    await expect(guest.getByRole('article', { name: title })).toContainText('Otwarto most & bramę.')
    const rss = await guest.request.get('/rss.xml')
    expect(rss.headers()['content-type']).toContain('application/rss+xml')
    const feed = await rss.text()
    expect(feed).toContain(`<title>${title}</title>`)
    expect(feed).toContain('Otwarto most &amp; bramę.')
    expect(feed).toContain(`/aktualnosci#wiesc-${row!.id}`)

    await ruler.goto(`/wiesci/${row!.id}`)
    await ruler.page.getByRole('link', { name: 'Zmień' }).click()
    await ruler.page.getByRole('textbox', { name: 'Treść' }).fill('Most zamknięto do remontu.')
    await ruler.page.getByLabel('Tekst fabularny').check()
    await ruler.act('Zapisz', 'Wieść zmodyfikowana')
    await expect(ruler.page.getByRole('article', { name: title })).toContainText('Most zamknięto')
    await expect(ruler.page.getByText('Ostatnia zmiana')).toBeVisible()
    const [edited] = await game.db.select().from(updates).where(eq(updates.title, title))
    expect(edited).toMatchObject({ fable: true, editorId: ruler.id })
  })

  test('zwykły gracz tylko czyta wieści', async ({ game }) => {
    const hero = await game.play()
    await game.db
      .insert(game.schema.unvisited)
      .values({ playerId: hero.id, kind: 'updates' })
      .onConflictDoNothing()
    await hero.goto('/wiesci')
    await expect(hero.page.getByRole('heading', { name: 'Wieści', level: 1 })).toBeVisible()
    await expect(hero.page.getByRole('link', { name: 'Dodaj wieść' })).toHaveCount(0)
    await hero.goto('/wiesci/dodaj')
    await hero.page.getByLabel('Tytuł').fill('Jestem królem')
    await hero.page.getByRole('textbox', { name: 'Treść' }).fill('Od dziś rządzę ja.')
    await hero.act('Dodaj wieść', 'Nie masz uprawnień')
  })
})

test.describe('komentarze', () => {
  test('gracz komentuje plotkę, a książę sprząta', async ({ game }) => {
    const story = await publishGossip(game)
    const hero = await game.play()
    await hero.goto(`/plotki/${story.id}`)
    const section = hero.section('Komentarze')
    await hero.act('Dodaj komentarz', /Komentarz/)
    await section.getByRole('textbox', { name: 'Twój komentarz' }).fill('To był mój [i]pies[/i].')
    await hero.act('Dodaj komentarz', 'Komentarz dodany!')
    await expect(section.getByRole('list', { name: 'Lista komentarzy' })).toContainText('To był mój pies.')
    await expect(section.getByRole('button', { name: 'Skasuj' })).toHaveCount(0)

    const prince = await game.play({ roles: [5] })
    await prince.goto(`/plotki/${story.id}`)
    await prince.act('Skasuj', 'Komentarz skasowany!', { confirm: true })
    const { comments } = game.schema
    expect(await game.db.select().from(comments).where(eq(comments.gossipId, story.id))).toHaveLength(0)
    await expect(prince.page.getByText('Nikt jeszcze niczego nie skomentował')).toBeVisible()
  })

  test('mistrz gry pilnuje tylko komentarzy pod tekstami fabularnymi', async ({ game }) => {
    const { comments, gossip } = game.schema
    const story = await publishGossip(game, { fable: true })
    const [comment] = await game.db
      .insert(comments)
      .values({ gossipId: story.id, body: 'Niefabularnie: lol.' })
      .returning()
    const master = await game.play({ roles: [13] })
    await master.goto(`/plotki/${story.id}`)
    await expect(master.page.getByRole('button', { name: 'Skasuj' })).toBeVisible()
    await expect(master.section('Komentarze')).toContainText('Martwa dusza')
    // Zanim mistrz zdąży kliknąć, plotka przestaje być fabularna.
    await game.db.update(gossip).set({ fable: false }).where(eq(gossip.id, story.id))
    await master.act('Skasuj', 'Nie masz prawa usuwać komentarzy', { confirm: true })
    await game.db.update(gossip).set({ fable: true }).where(eq(gossip.id, story.id))
    await master.page.reload()
    await master.act('Skasuj', 'Komentarz skasowany!', { confirm: true })
    expect(await game.db.select().from(comments).where(eq(comments.id, comment!.id))).toHaveLength(0)
  })

  test('długa dyskusja dzieli się na strony', async ({ game }) => {
    const story = await publishGossip(game)
    const hero = await game.play()
    await game.db.insert(game.schema.comments).values(
      Array.from({ length: 27 }, (_, index) => ({
        gossipId: story.id,
        authorId: hero.id,
        body: `Głos nr ${index + 1}.`,
      })),
    )
    await hero.goto(`/plotki/${story.id}`)
    const list = hero.page.getByRole('list', { name: 'Lista komentarzy' })
    await expect(list.getByRole('listitem')).toHaveCount(25)
    await expect(list.getByRole('listitem').first()).toContainText('Głos nr 27.')
    await hero.page.getByRole('button', { name: 'Strona 2' }).click()
    await expect(list.getByRole('listitem')).toHaveCount(2)
  })
})
