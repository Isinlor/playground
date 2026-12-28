import { eq } from 'drizzle-orm'
import { expect, test, uniqueName } from '../support/fixtures.ts'
import { foundClan, freezeQuery, journalOf, membershipOf, uniqueTag } from '../support/tribes.ts'

test('założenie klanu', async ({ game }) => {
  const hero = await game.play({ gold: 1_000_000_000 })
  await hero.goto('/klany')
  await hero.page.getByRole('link', { name: 'Stwórz nowy klan' }).click()
  const name = uniqueName('Klan')
  const tag = uniqueTag()
  await hero.page.getByLabel('Nazwa klanu').fill(name)
  await hero.act('Załóż klan', 'Tag klanowy')
  await hero.page.getByLabel('Tag klanowy').fill(tag)
  await hero.act('Załóż klan', `Założyłeś klan ${name}`)
  await expect(hero.page).toHaveURL('/moj-klan')
  await expect(hero.page.getByText('Jesteś przywódcą tego klanu.')).toBeVisible()
  const buildings = hero.page.getByRole('list', { name: 'Budynki klanu' })
  for (const building of ['Skarbiec', 'Magazyn', 'Zielnik']) {
    await expect(buildings.getByRole('link', { name: building, exact: true })).toBeVisible()
  }
  for (const picture of await buildings.locator('img').all()) {
    await picture.scrollIntoViewIfNeeded()
    await expect(picture).toHaveJSProperty('complete', true)
    expect(await picture.evaluate((image: HTMLImageElement) => image.naturalWidth)).toBeGreaterThan(100)
  }
  expect((await hero.row()).gold).toBeLessThanOrEqual(1_000_000_000 - 2_500_000)
  expect(await membershipOf(game, hero.id)).toMatchObject({ active: true })

  await hero.goto('/klany')
  await expect(hero.page.getByRole('link', { name: 'Wejdź do swojego klanu' })).toBeVisible()
  await hero.goto('/klany/zaloz')
  await expect(hero.page.getByText('jesteś już w innym')).toBeVisible()
})

test('nazwa i tag klanu muszą być wolne, a założyciel bogaty', async ({ game }) => {
  const clan = await foundClan(game)
  const hero = await game.play({ gold: 1000 })
  await hero.goto('/klany/zaloz')
  await hero.page.getByLabel('Nazwa klanu').fill(clan.name.toUpperCase())
  await hero.page.getByLabel('Tag klanowy').fill(clan.tribe.tag)
  await hero.act('Załóż klan', 'Nie masz wystarczającej ilości pieniędzy.')
  await hero.set({ gold: 1_000_000_000 })
  await hero.act('Załóż klan', 'Podana nazwa klanu jest już zajęta.')
  await hero.page.getByLabel('Nazwa klanu').fill(uniqueName('Klan'))
  await hero.act('Załóż klan', 'Ten tag jest już używany przez inny klan!')
  expect((await hero.row()).gold).toBe(1_000_000_000)
  // Podanie złożone w międzyczasie w innym oknie blokuje założenie klanu.
  await freezeQuery(hero, 'tribes.list')
  await hero.page.getByLabel('Nazwa klanu').fill(uniqueName('Klan'))
  await hero.page.getByLabel('Tag klanowy').fill(uniqueTag())
  await game.db.insert(game.schema.tribeMembers).values({ playerId: hero.id, tribeId: clan.id })
  await hero.act('Załóż klan', 'Najpierw wycofaj swoje podanie do klanu.')
})

test('strona klanu, złożenie i wycofanie podania', async ({ game }) => {
  const clan = await foundClan(game, {
    publicMessage: 'Witajcie w [b]naszej[/b] siedzibie!',
    website: 'https://example.test/klan',
    wins: 3,
    losses: 2,
  })
  const hero = await game.play()
  await hero.goto('/klany')
  const list = hero.page.getByRole('table', { name: 'Lista klanów' })
  await expect(list.getByRole('row').filter({ hasText: clan.name })).toContainText(clan.tribe.tag)
  await list.getByRole('link', { name: clan.name }).click()
  const main = hero.page.getByRole('main')
  await expect(main.getByText('Witajcie w naszej siedzibie!')).toBeVisible()
  await expect(main.getByRole('link', { name: 'https://example.test/klan' })).toBeVisible()
  await expect(hero.section('Członkowie').getByRole('link')).toContainText(clan.leader.name)

  await hero.page.getByLabel('Treść podania').fill('Umiem piec [b]chleb[/b].')
  await hero.act('Dołącz', `Wysłałeś zgłoszenie do klanu ${clan.name}.`)
  expect(await membershipOf(game, hero.id)).toMatchObject({
    tribeId: clan.id,
    active: false,
    petition: 'Umiem piec [b]chleb[/b].',
  })
  expect(await journalOf(game, clan.leader.id)).toContain('wysłał zgłoszenie do Twojego klanu')

  await hero.act('Wycofaj podanie', 'Wycofałeś swoje podanie do klanu')
  expect(await membershipOf(game, hero.id)).toBeNull()
  await expect(hero.page.getByRole('button', { name: 'Dołącz' })).toBeVisible()
  await game.db.insert(game.schema.tribeMembers).values({ playerId: hero.id, tribeId: clan.id })
  await hero.act('Dołącz', 'złożyłeś wcześniej podanie')

  await hero.goto('/klany')
  await expect(hero.page.getByText('Czekasz na rozpatrzenie podania')).toBeVisible()
  await game.db.delete(game.schema.tribeMembers).where(eq(game.schema.tribeMembers.playerId, hero.id))
  await hero.act('Wycofaj podanie', 'Nie złożyłeś podania do żadnego klanu.')
})

test('klany są tylko w miastach i trzeba do nich należeć', async ({ game }) => {
  const hero = await game.play()
  const alert = hero.page.getByRole('main').getByRole('alert')
  await hero.goto('/klany/999999')
  await expect(alert).toContainText('Nie ma takiego klanu.')
  await hero.goto('/moj-klan')
  await expect(alert).toContainText('Nie należysz')
  await hero.set({ location: 'forest' })
  await hero.goto('/klany')
  await expect(alert).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

test('odejście z klanu i przekazanie przywództwa', async ({ game }) => {
  const clan = await foundClan(game)
  const member = await clan.join()
  const { leader } = clan
  await leader.goto('/moj-klan/akcje')
  await leader.act('Przekaż przywództwo', 'To pole nie może być puste', { confirm: true })
  await leader.page.getByLabel('Nowy przywódca').selectOption({ label: member.name })
  await leader.act('Przekaż przywództwo', 'Nowym przywódcą klanu został', { confirm: true })
  expect((await clan.row()).ownerId).toBe(member.id)
  expect(await journalOf(game, member.id)).toContain('Nowym przywódcą klanu został')

  await leader.act('Opuść klan', 'Opuściłeś swój klan', { confirm: true })
  await expect(leader.page).toHaveURL('/klany')
  expect(await membershipOf(game, leader.id)).toBeNull()

  await member.goto('/moj-klan/akcje')
  await expect(member.section('Przekaż przywództwo')).toBeVisible()
  await expect(member.section('Opuść klan')).toBeHidden()
})

test('przywódcy nie da się opuścić klanu ani oddać go obcemu', async ({ game }) => {
  const clan = await foundClan(game)
  const member = await clan.join()
  const { tribeMembers } = game.schema
  await member.goto('/moj-klan/akcje')
  await expect(member.section('Opuść klan')).toBeVisible()
  await clan.set({ ownerId: member.id })
  await member.act('Opuść klan', 'Przywódca nie może opuścić klanu', { confirm: true })

  await clan.set({ ownerId: clan.leader.id })
  await clan.leader.goto('/moj-klan/akcje')
  await clan.leader.page.getByLabel('Nowy przywódca').selectOption({ label: member.name })
  await game.db.delete(tribeMembers).where(eq(tribeMembers.playerId, member.id))
  await clan.leader.act('Przekaż przywództwo', 'nie', { confirm: true })
  expect((await clan.row()).ownerId).toBe(clan.leader.id)
})

test('usunięcie konta przywódcy oddaje klan następcy, a pusty klan znika', async ({ game }) => {
  const { leaveTribe } = await import('@orodlin/server/modules/tribes/service')
  const clan = await foundClan(game)
  const heir = await clan.join()
  await game.db.transaction((tx) => leaveTribe(tx, clan.leader.id))
  await heir.goto('/moj-klan')
  await expect(heir.page.getByText('Jesteś przywódcą tego klanu.')).toBeVisible()
  expect(await journalOf(game, heir.id)).toContain('Od tej chwili Ty dowodzisz klanem')
  await game.db.transaction((tx) => leaveTribe(tx, heir.id))
  await heir.goto(`/klany/${clan.id}`)
  await expect(heir.page.getByRole('main').getByRole('alert')).toContainText('Nie ma takiego klanu.')
})
