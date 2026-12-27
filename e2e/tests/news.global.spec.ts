import { eq, isNull } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('codziennie w obieg trafia jedna, najstarsza zaakceptowana plotka', async ({ game }) => {
  const { gossip, unvisited } = game.schema
  await game.db.delete(gossip).where(isNull(gossip.publishedAt))
  const hero = await game.play()
  const accepted = { body: 'Szeptem.', authorId: hero.id, acceptedAt: new Date() }
  const [first] = await game.db
    .insert(gossip)
    .values([
      { ...accepted, title: `Pierwsza ${hero.id}` },
      { ...accepted, title: `Druga ${hero.id}` },
      { title: `Niesprawdzona ${hero.id}`, body: 'Bzdura.', authorId: hero.id },
    ])
    .returning()

  await game.reset('main')
  const published = await game.db.select().from(gossip).where(eq(gossip.authorId, hero.id))
  expect(published.filter((row) => row.publishedAt).map((row) => row.id)).toEqual([first!.id])

  await hero.goto('/plotki')
  await expect(hero.section(`Pierwsza ${hero.id}`)).toContainText('Szeptem.')
  await expect(hero.page.getByText('oczekujące: 1, zaakceptowane: 1')).toBeVisible()
  // Otwarcie strony gasi znacznik nowej plotki.
  await expect(async () => {
    const markers = await game.db.select().from(unvisited).where(eq(unvisited.playerId, hero.id))
    expect(markers.map((marker) => marker.kind)).not.toContain('news')
  }).toPass()

  await game.reset('main')
  await hero.page.reload()
  await expect(hero.section(`Druga ${hero.id}`)).toBeVisible()
  await hero.section('Wcześniejsze plotki').getByText(`Pierwsza ${hero.id}`).click()
  await expect(
    hero.section('Wcześniejsze plotki').getByRole('article', { name: `Pierwsza ${hero.id}` }),
  ).toBeVisible()
  // Nie ma już zaakceptowanych plotek, więc kolejny dzień mija w ciszy.
  await game.reset('main')
  expect(await game.db.select().from(gossip).where(isNull(gossip.publishedAt))).toHaveLength(1)
})
