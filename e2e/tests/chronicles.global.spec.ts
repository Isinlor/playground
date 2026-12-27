import { expect, test } from '../support/fixtures.ts'

/** Lista propozycji jest wspólna, więc jej czyszczenie nie może biec obok innych testów. */
test('kronikarz odrzuca propozycje: jedną, zaznaczone i wszystkie', async ({ game }) => {
  const { chronicleProposals, worldEvents } = game.schema
  await game.db.delete(chronicleProposals)
  await game.db
    .insert(chronicleProposals)
    .values(['A', 'B', 'C', 'D', 'E'].map((title) => ({ title: `Wieść ${title}`, body: 'Nuda.', days: '3' })))
  const annalist = await game.play({ roles: [16] })
  await annalist.goto('/kroniki/propozycje')
  await annalist.act('Odrzuć', 'Usunięto wybrane propozycje', {
    within: annalist.section('Wieść A'),
    confirm: true,
  })
  await expect(annalist.section('Wieść A')).toHaveCount(0)
  await annalist.page.getByLabel('Zaznacz „Wieść B”').check()
  await annalist.page.getByLabel('Zaznacz „Wieść C”').check()
  await annalist.act('Odrzuć zaznaczone', 'Usunięto wybrane propozycje', { confirm: true })
  expect(await game.db.select().from(chronicleProposals)).toHaveLength(2)

  // Dwóch kronikarzy naraz: drugi dowiaduje się, że propozycji już nie ma.
  await annalist.section('Wieść D').getByRole('button', { name: 'Akceptuj' }).click()
  await expect(annalist.page.getByLabel('Dzień', { exact: true })).toHaveValue('3')
  await game.db.delete(chronicleProposals)
  await annalist.act('Zapisz w Kronikach', 'Nie ma takiej propozycji')

  await game.db.insert(chronicleProposals).values({ title: 'Ostatnia', body: 'Nuda.', days: '9' })
  await annalist.page.reload()
  await annalist.act('Odrzuć wszystkie', 'Usunięto wszystkie propozycje', { confirm: true })
  await expect(annalist.page.getByText('Nikt nie nadesłał żadnej propozycji.')).toBeVisible()

  await game.db.insert(worldEvents).values({ name: 'eclipse', good: false, mainResets: 2, afterResets: 1 })
  await annalist.goto('/kroniki/zdarzenia')
  await expect(annalist.section('Aktywne').getByRole('row').filter({ hasText: 'Zaćmienie' })).toBeVisible()
  await game.db.delete(worldEvents)
})
