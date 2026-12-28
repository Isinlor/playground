import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'
import { RANK } from '../support/staff.ts'

test('mistrz gry przejmuje zgłoszenie, rezygnuje i rozpatruje je', async ({ game }) => {
  const master = await game.play({ roles: [RANK.gameMaster] })
  const rival = await game.play({ roles: [RANK.gameMaster] })
  const hero = await game.createPlayer()
  const { characterVerifications } = game.schema
  await game.db.insert(characterVerifications).values({ playerId: hero.id })
  const request = async () =>
    (
      await game.db.select().from(characterVerifications).where(eq(characterVerifications.playerId, hero.id))
    )[0]!
  await master.goto('/panel/mistrza-gry')
  await rival.goto('/panel/mistrza-gry')
  const row = master.page.getByRole('row').filter({ hasText: hero.name })
  const rivalRow = rival.page.getByRole('row').filter({ hasText: hero.name })
  await expect(rivalRow.getByRole('button', { name: 'Przejmij' })).toBeVisible()
  await master.act('Przejmij', 'Zgłoszenie przejęte.', { within: row })
  expect((await request()).verifierId).toBe(master.id)
  await rival.act('Przejmij', 'Zgłoszenie nie mogło zostać przejęte.', { within: rivalRow })
  const dropped = await rival.page.request.post('/api/trpc/admin.dropVerification', {
    data: { id: (await request()).id },
  })
  expect(await dropped.text()).toContain('Rezygnacja nie mogła zostać przeprowadzona.')
  await master.act('Zrezygnuj', 'Rezygnacja przebiegła pomyślnie.', { within: row })
  expect((await request()).verifierId).toBeNull()

  await row.getByRole('link', { name: hero.name }).click()
  await expect(master.page).toHaveURL(`/gracz/${hero.id}`)
  await master.page.getByLabel('Komentarz').fill('Imię z innej bajki.')
  await master.act('Aktualizuj', 'z powodzeniem', { confirm: true })
  await master.goto('/panel/mistrza-gry')
  await expect(master.page.getByText('Oczekujące')).toBeAttached()
  await master.page.getByLabel('Lista zgłoszeń').selectOption('Odrzucone')
  await expect(master.page.getByRole('row').filter({ hasText: hero.name })).toContainText(
    'Imię z innej bajki.',
  )
})

test('strona „Start” skraca najnowszą wieść i plotkę', async ({ game }) => {
  const hero = await game.play({ location: 'forest' })
  const { gossip } = game.schema
  const now = Date.now()
  const long = `[b]Smok[/b] ${'ryczy '.repeat(120)}`
  const [rumour] = await game.db
    .insert(gossip)
    .values({
      title: `Smok ${hero.id}`,
      body: long,
      authorId: hero.id,
      acceptedAt: new Date(now),
      // Z przyszłości, żeby plotki innych testów jej nie wyprzedziły.
      publishedAt: new Date(now + 3600_000 + hero.id),
    })
    .returning()
  await hero.goto('/start')
  await expect(hero.section('Wieści')).toBeVisible()
  const news = hero.section('Plotki')
  await expect(news).toContainText(`Smok ${hero.id}`)
  await expect(news.locator('p').first()).toHaveText(/^Smok ryczy .{470,490}…$/)
  await expect(hero.page.getByRole('link', { name: 'Krasnoludzki Bank' })).toHaveAttribute(
    'href',
    '/krasnoludzki-bank',
  )
  await news.getByRole('link', { name: 'Czytaj dalej' }).click()
  await expect(hero.page).toHaveURL(`/plotki/${rumour!.id}`)
  await game.db.delete(gossip).where(eq(gossip.id, rumour!.id))
})
