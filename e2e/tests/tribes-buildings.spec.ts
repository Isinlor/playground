import { TRIBE_BUILDINGS } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'
import { foundClan, journalOf, membershipOf } from '../support/tribes.ts'

test('warsztat: rozpoczęcie i dokończenie budowy', async ({ game }) => {
  const clan = await foundClan(game, { leader: { energy: 100 } })
  const { leader } = clan
  const { tribeBuildings } = game.schema
  await leader.goto('/moj-klan/warsztat')
  const offer = leader
    .section('Dostępne budynki')
    .getByRole('listitem')
    .filter({ has: leader.page.getByRole('heading', { name: 'Apteka' }) })
  const start = (message: string) =>
    leader.act('Rozpocznij budowę', message, { within: offer, confirm: true })
  await start('Nie można rozpocząć budowy, ponieważ brakuje surowców.')
  const { gold, resources, energy } = TRIBE_BUILDINGS.drugstore
  await clan.give('gold', gold)
  await clan.give('mithril', resources.mithril!)
  await clan.give('pine', resources.pine!)
  await start('Rozpocząłeś budowę: Apteka.')
  expect(await clan.stock()).toMatchObject({ gold: 0, mithril: 0, pine: 0 })
  await expect(offer).toBeHidden()

  // Pracować może każdy klanowicz, nawet bez uprawnień.
  const worker = await clan.join({ energy: 30, level: 3 })
  await worker.goto('/moj-klan/warsztat')
  await expect(worker.page.getByRole('button', { name: 'Rozpocznij budowę' })).toHaveCount(0)
  await worker.page.getByLabel('Ile energii', { exact: true }).fill('31')
  await worker.act('Buduj', 'Nie masz wystarczającej ilości energii.')
  await worker.page.getByLabel('Ile energii', { exact: true }).fill('30')
  await worker.act('Buduj', 'Przeznaczyłeś 30 energii na budowę: Apteka. Zdobywasz 30 PD.')
  expect(await journalOf(game, leader.id)).toContain('przeznaczył 30 energii na budowę budynku (Apteka)')

  // Nadmiar energii zostaje przy budowniczym.
  await leader.page.reload()
  await leader.page.getByLabel('Ile energii', { exact: true }).fill('100')
  await leader.act('Buduj', 'Budowa została ukończona!')
  expect((await leader.row()).energy).toBe(100 - (energy - 30))
  const [built] = await game.db
    .select()
    .from(tribeBuildings)
    .where(and(eq(tribeBuildings.tribeId, clan.id), eq(tribeBuildings.type, 'drugstore')))
  expect(built).toMatchObject({ amount: 1, finished: true, energyNeeded: 0 })
  await leader.goto('/moj-klan')
  await expect(leader.page.getByRole('main').getByRole('link', { name: 'Apteka', exact: true })).toBeVisible()
})

test('warsztat: wymagania, limity i ukończone budowy', async ({ game }) => {
  const clan = await foundClan(game, {
    buildings: [['barracks', 9]],
    goods: { gold: 1e9, mithril: 1e6, pine: 1e6 },
  })
  const { leader } = clan
  const { tribeBuildings } = game.schema
  await leader.goto('/moj-klan/warsztat')
  const offers = leader.section('Dostępne budynki')
  const offer = (name: string) =>
    offers.getByRole('listitem').filter({ has: leader.page.getByRole('heading', { name }) })
  await expect(offer('Drewniany fort')).toBeVisible()
  await expect(offer('Palisada')).toHaveCount(0)
  await expect(offer('Koszary')).toContainText('9 / 10')
  await game.db
    .update(tribeBuildings)
    .set({ amount: 10 })
    .where(and(eq(tribeBuildings.tribeId, clan.id), eq(tribeBuildings.type, 'barracks')))
  await leader.act('Rozpocznij budowę', 'Nie można zbudować więcej poziomów tego budynku!', {
    within: offer('Koszary'),
    confirm: true,
  })
  await expect(offer('Koszary')).toHaveCount(0)

  await leader.act('Rozpocznij budowę', 'Rozpocząłeś budowę: Drewniany fort.', {
    within: offer('Drewniany fort'),
    confirm: true,
  })
  const fort = and(eq(tribeBuildings.tribeId, clan.id), eq(tribeBuildings.type, 'fort'))
  await expect(leader.page.getByLabel('Ile energii', { exact: true })).toBeVisible()
  await game.db.update(tribeBuildings).set({ finished: true, amount: 1, energyNeeded: 0 }).where(fort)
  await leader.page.getByLabel('Ile energii', { exact: true }).fill('1')
  await leader.act('Buduj', 'Ten budynek nie jest w trakcie budowy.')
  await expect(offer('Palisada')).toContainText('Wymagania: Drewniany fort')
  await game.db.update(tribeBuildings).set({ amount: 0 }).where(fort)
  await leader.act('Rozpocznij budowę', 'Warunki budowy nie są spełnione!', {
    within: offer('Palisada'),
    confirm: true,
  })
})

test('świątynia klanowa przywraca manę raz dziennie', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['temple'] })
  const member = await clan.join({ class: 'mage', intelligence: 20, willpower: 20, mana: 0 })
  const { unvisited } = game.schema
  await member.goto('/moj-klan/swiatynia')
  await expect(member.page.getByText('tylko raz dziennie!')).toBeVisible()
  await game.db.insert(unvisited).values({ playerId: member.id, kind: 'clanTemple' })
  await member.page.reload()
  await member.act('Przywróć punkty many', 'Przywróciłeś połowę swoich punktów many.')
  expect((await member.row()).mana).toBe(20)
  await expect(member.page.getByRole('button', { name: 'Przywróć punkty many' })).toBeHidden()

  await game.db.insert(unvisited).values({ playerId: member.id, kind: 'clanTemple' })
  await member.page.reload()
  const button = member.page.getByRole('button', { name: 'Przywróć punkty many' })
  await expect(button).toBeVisible()
  await member.set({ mana: 40 })
  await member.act(button, 'Masz już maksymalną ilość punktów many!')
})

test('koszary: kierowanie klanowiczów do walki', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['barracks'] })
  const { leader } = clan
  const fighter = await clan.enlist({ level: 10, strength: 20, endurance: 10, agility: 6 })
  await leader.goto('/moj-klan/koszary')
  const row = leader.page.getByRole('row').filter({ hasText: fighter.name })
  await expect(row).toContainText('230')
  await expect(row).toContainText('130')
  await leader.act('Skoszaruj', 'Zaznacz')
  await row.getByRole('checkbox').check()
  await leader.act('Skoszaruj', 'Skierowałeś do koszar 1 klanowicza.')
  expect(await membershipOf(game, fighter.id)).toMatchObject({ inBarracks: true })
  await expect(row).toContainText('tak')
  await row.getByRole('checkbox').check()
  await leader.act('Skoszaruj', 'Zaznaczeni klanowicze są już w koszarach.')

  await leader.page.getByRole('button', { name: 'Odwróć zaznaczenie' }).click()
  await expect(row.getByRole('checkbox')).not.toBeChecked()
  await leader.act('Usuń z koszar', 'Zaznaczonych klanowiczów nie ma w koszarach.')
  await leader.page.getByRole('button', { name: 'Zaznacz wszystkie' }).click()
  await leader.act('Usuń z koszar', 'Zwolniłeś z koszar 1 klanowicza.')
  expect(await membershipOf(game, fighter.id)).toMatchObject({ inBarracks: false })
})

test('koszary mają ograniczoną liczbę miejsc', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['barracks'] })
  for (let i = 0; i < 10; i++) await clan.enlist()
  const { leader } = clan
  await leader.goto('/moj-klan/koszary')
  await leader.page.getByRole('button', { name: 'Zaznacz wszystkie' }).click()
  await leader.act('Skoszaruj', 'Koszary nie pomieszczą więcej graczy.')
  await leader.page.getByRole('button', { name: 'Odznacz wszystkie' }).click()
  await leader.page.getByRole('row').nth(2).getByRole('checkbox').check()
  await leader.act('Skoszaruj', 'Skierowałeś do koszar 1 klanowicza.')
  const viewer = await clan.join()
  await viewer.goto('/moj-klan/koszary')
  await expect(viewer.page.getByText('Zajęte miejsca: 1 z 10.')).toBeVisible()
  await expect(viewer.page.getByRole('checkbox')).toHaveCount(0)
})

test('magazyn wojskowy: uzbrojenie dla najemników', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['storage'] })
  const donor = await clan.join()
  const gear = { durability: 10, maxDurability: 10, power: 5 }
  await donor.giveItem({ ...gear, name: 'Topór', type: 'weapon', minLevel: 7 }, { amount: 4 })
  await donor.giveItem({ ...gear, name: 'Kask', type: 'helmet', minLevel: 3 }, { amount: 2 })
  await donor.giveItem({ ...gear, name: 'Obrączka', type: 'ring' })
  await donor.goto('/moj-klan/magazyn-wojskowy')
  await expect(donor.page.getByText('Obrączka')).toHaveCount(0)
  const give = (message: string) => donor.act('Przekaż najemnikom', message, { confirm: true })
  await give('Wybierz przynajmniej jeden przedmiot.')
  await donor.page.getByLabel('Topór', { exact: true }).fill('5')
  await give('Nie masz tylu sztuk tego przedmiotu.')
  await donor.page.getByRole('button', { name: 'Zaznacz wszystkie' }).click()
  await expect(donor.page.getByLabel('Topór', { exact: true })).toHaveValue('4')
  await donor.page.getByRole('button', { name: 'Odwróć zaznaczenie' }).click()
  await expect(donor.page.getByLabel('Topór', { exact: true })).toHaveValue('')
  await donor.page.getByLabel('Topór', { exact: true }).fill('3')
  await give('Przekazałeś najemnikom 3 sztuki uzbrojenia.')
  const stored = donor.page.getByRole('table', { name: 'Uzbrojenie najemników' })
  await expect(stored.getByRole('row').nth(1)).toContainText(/Broń\s*7\s*3/)
  await donor.page.getByRole('button', { name: 'Zaznacz wszystkie' }).click()
  await donor.page.getByRole('button', { name: 'Odznacz wszystkie' }).click()
  await expect(donor.page.getByLabel('Kask', { exact: true })).toHaveValue('')
  await donor.page.getByRole('button', { name: 'Zaznacz wszystkie' }).click()
  await give('Przekazałeś najemnikom 3 sztuki uzbrojenia.')
  await expect(donor.page.getByText('Nie masz w plecaku nic, co przydałoby się najemnikom.')).toBeVisible()
})
