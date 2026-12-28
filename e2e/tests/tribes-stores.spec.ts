import { addAstral, addAstralPlan, addItem } from '@orodlin/server/core/inventory'
import { ASTRAL, ASTRAL_COMPONENT_KINDS, ASTRAL_MACHINE } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { expect, type Session, test } from '../support/fixtures.ts'
import { choose, foundClan, journalOf } from '../support/tribes.ts'

const SWORD = {
  name: 'Miecz klanowy',
  type: 'weapon',
  power: 12,
  minLevel: 5,
  durability: 40,
  maxDurability: 40,
} as const
const HELMET = { name: 'Hełm próbny', type: 'helmet', power: 4, durability: 20, maxDurability: 20 } as const
const POTION = { name: 'Mikstura próbna', type: 'healing', effect: 'leczy rany', power: 30 } as const

const amountIn = (session: Session, section: string) =>
  session.section(section).getByLabel('Ilość', { exact: true })

/** Naciska przycisk w sekcji; w menu bocznym jest drugi taki sam. */
const within = (session: Session, section: string, button: string, message: string) =>
  session.act(button, message, { within: session.section(section) })

test('skarbiec: wpłata i wypłata złota', async ({ game }) => {
  const clan = await foundClan(game)
  const donor = await clan.join({ gold: 1000 })
  await donor.goto('/moj-klan/skarbiec')
  await amountIn(donor, 'Wpłata').fill('1001')
  await within(donor, 'Wpłata', 'Wpłać', 'Nie masz')
  await amountIn(donor, 'Wpłata').fill('600')
  await within(donor, 'Wpłata', 'Wpłać', 'Dodałeś do skarbca klanowego: 600 sztuk złota.')
  expect((await donor.row()).gold).toBe(400)
  expect((await clan.row()).gold).toBe(600)
  expect(await journalOf(game, clan.leader.id)).toContain('dodał do skarbca klanowego: 600')

  const { leader } = clan
  await leader.set({ gold: 0 })
  const outsider = await game.createPlayer({ gold: 0 })
  await leader.goto('/moj-klan/skarbiec')
  await expect(leader.section('Wpłata')).toContainText('Nie masz nic, co mógłbyś tu wpłacić.')
  await leader.pickPlayer('Dla gracza', outsider)
  await amountIn(leader, 'Wypłata').fill('601')
  await within(leader, 'Wypłata', 'Wypłać', 'Klan nie ma tyle złota.')
  await amountIn(leader, 'Wypłata').fill('250')
  await within(leader, 'Wypłata', 'Wypłać', `Przekazałeś graczowi ${outsider.name}`)
  expect((await clan.row()).gold).toBe(350)
  expect(await journalOf(game, outsider.id)).toContain('przekazał ci z klanowych zasobów: 250')
})

test('magazyn i zielnik: wpłaty i wypłaty', async ({ game }) => {
  const clan = await foundClan(game, { leader: { resources: { mithril: 80, illani: 20 } } })
  const { leader } = clan
  const friend = await clan.enlist({ resources: { mithril: 50 } })
  const store = async (path: string, resource: RegExp, into: string, missing: string) => {
    await leader.goto(path)
    await choose(leader, 'Co', resource, leader.section('Wpłata'))
    await amountIn(leader, 'Wpłata').fill('15')
    await within(leader, 'Wpłata', 'Wpłać', into)
    await choose(leader, 'Co', resource, leader.section('Wypłata'))
    await leader.pickPlayer('Dla gracza', friend)
    await amountIn(leader, 'Wypłata').fill('16')
    await within(leader, 'Wypłata', 'Wypłać', missing)
    await amountIn(leader, 'Wypłata').fill('5')
    await within(leader, 'Wypłata', 'Wypłać', `Przekazałeś graczowi ${friend.name}`)
  }
  await store('/moj-klan/magazyn', /mithril/i, 'Dodałeś do magazynu klanowego', 'Klan nie ma tyle')
  await store('/moj-klan/zielnik', /illani/i, 'Dodałeś do zielnika klanowego', 'Klan nie ma tyle')
  expect(await leader.resources()).toMatchObject({ mithril: 65, illani: 5 })
  expect(await clan.stock()).toMatchObject({ mithril: 10, illani: 10 })
  const { resourcesOf } = await import('@orodlin/server/core/actor')
  expect(await resourcesOf(game.db, friend.id)).toMatchObject({ mithril: 55, illani: 5 })
})

test('zbrojownia: darowizna, filtry i wydawanie przedmiotów', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['armory'] })
  const { leader } = clan
  const friend = await clan.enlist()
  await leader.giveItem(SWORD, { amount: 3 })
  await addItem(game.db, { tribeId: clan.id }, HELMET)
  await leader.goto('/moj-klan/zbrojownia')
  await choose(leader, 'Przedmiot', /Miecz klanowy/)
  await amountIn(leader, 'Dotuj przedmiot').fill('4')
  await leader.act('Dotuj', 'Nie masz tylu sztuk tego przedmiotu.')
  await amountIn(leader, 'Dotuj przedmiot').fill('2')
  await leader.act('Dotuj', 'Dodałeś do zbrojowni klanu: 2 szt.')

  const table = leader.page.getByRole('table', { name: 'Przedmioty klanu' })
  await expect(table.getByRole('row')).toHaveCount(3)
  await leader.page.getByLabel('Rodzaj').selectOption({ label: 'Hełm' })
  await expect(table.getByRole('row')).toHaveCount(2)
  await leader.page.getByLabel('Rodzaj').selectOption({ label: 'Wszystko' })
  await leader.page.getByLabel('Poziom od').fill('2')
  await leader.page.getByLabel('Poziom do').fill('5')
  await expect(table.getByRole('row')).toHaveCount(2)

  await table.getByRole('button', { name: 'Przekaż: Miecz klanowy' }).click()
  await table.getByLabel('Klanowicz').selectOption({ label: `${friend.name} (${friend.id})` })
  await table.getByLabel('Ilość', { exact: true }).fill('3')
  await leader.act('Przekaż', 'Klan nie ma tylu przedmiotów!', { within: table })
  await table.getByLabel('Ilość', { exact: true }).fill('2')
  await leader.act('Przekaż', `Przekazałeś graczowi ${friend.name}: 2 szt.`, { within: table })
  await expect(leader.page.getByText('Nie ma takich przedmiotów w zbrojowni klanu!')).toBeVisible()
  const { items } = game.schema
  const received = await game.db.select().from(items).where(eq(items.ownerId, friend.id))
  expect(received).toMatchObject([{ name: 'Miecz klanowy', amount: 2, place: 'backpack' }])
  expect(await journalOf(game, friend.id)).toContain('Dostałeś od klanu: 2 szt.')
})

test('zbrojownia: zwykły klanowicz tylko ogląda, a odbiorca musi być w klanie', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['armory'] })
  const friend = await clan.enlist()
  await addItem(game.db, { tribeId: clan.id }, SWORD)
  const viewer = await clan.join()
  await viewer.goto('/moj-klan/zbrojownia')
  await expect(viewer.page.getByRole('cell', { name: /Miecz klanowy/ })).toBeVisible()
  await expect(viewer.page.getByRole('button', { name: /Przekaż/ })).toHaveCount(0)
  await expect(viewer.section('Dotuj przedmiot')).toContainText('Nie masz w plecaku nic')

  const { leader } = clan
  await leader.goto('/moj-klan/zbrojownia')
  await leader.page.getByRole('button', { name: 'Przekaż: Miecz klanowy' }).click()
  await leader.page.getByLabel('Klanowicz').selectOption({ label: `${friend.name} (${friend.id})` })
  await game.db.delete(game.schema.tribeMembers).where(eq(game.schema.tribeMembers.playerId, friend.id))
  await leader.act('Przekaż', 'Ten gracz nie jest w twoim klanie!')
})

test('apteka: darowizna i wydawanie mikstur', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['drugstore'] })
  const { leader } = clan
  const friend = await clan.enlist()
  await leader.givePotion(POTION, 5)
  await leader.goto('/moj-klan/apteka')
  await expect(leader.page.getByText('Nie ma mikstur w aptece klanu!')).toBeVisible()
  await choose(leader, 'Mikstura', /Mikstura próbna/)
  await amountIn(leader, 'Dotuj miksturę').fill('6')
  await leader.act('Dotuj', 'Nie masz tylu mikstur.')
  await amountIn(leader, 'Dotuj miksturę').fill('4')
  await leader.act('Dotuj', 'Dodałeś do apteki klanu: 4 szt. Mikstura próbna (moc: 30).')
  const table = leader.page.getByRole('table', { name: 'Mikstury klanu' })
  await table.getByRole('button', { name: 'Przekaż: Mikstura próbna' }).click()
  await table.getByLabel('Klanowicz').selectOption({ label: `${friend.name} (${friend.id})` })
  await table.getByLabel('Ilość', { exact: true }).fill('5')
  await leader.act('Przekaż', 'Klan nie ma tylu mikstur tego typu!', { within: table })
  await table.getByLabel('Ilość', { exact: true }).fill('1')
  await leader.act('Przekaż', `Przekazałeś graczowi ${friend.name}`, { within: table })
  const { potions } = game.schema
  const received = await game.db.select().from(potions).where(eq(potions.ownerId, friend.id))
  expect(received).toMatchObject([{ name: 'Mikstura próbna', amount: 1 }])
  const left = await game.db.select().from(potions).where(eq(potions.tribeId, clan.id))
  expect(left).toMatchObject([{ amount: 3 }])
})

test('budynek trzeba najpierw postawić', async ({ game }) => {
  const clan = await foundClan(game)
  await clan.leader.goto('/moj-klan/apteka')
  await expect(clan.leader.page.getByRole('main').getByRole('alert')).toContainText(
    'Twój klan nie wybudował jeszcze tego budynku: Apteka.',
  )
})

test('magazyn astralny: darowizny', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['astralwarehouse'] })
  const donor = await clan.join()
  const mine = { ownerId: donor.id }
  await addAstral(game.db, mine, { kind: 'M', tier: 1, piece: 2 }, 3)
  await addAstral(game.db, mine, { kind: 'C', tier: 0, piece: 0 }, 4)
  await addAstral(game.db, mine, { kind: 'P', tier: 0, piece: 0 }, 1)
  await addAstralPlan(game.db, mine, { kind: 'R', tier: 2 }, 2)
  await donor.goto('/moj-klan/magazyn-astralny')
  const form = donor.section('Dotuj klan')
  const donate = async (option: RegExp, amount: string, message: string) => {
    await choose(donor, 'Element', option, form)
    await form.getByLabel('Ilość', { exact: true }).fill(amount)
    await donor.act('Dotuj', message, { within: form })
  }
  await donate(/Plan ognisty, fragment 3/, '4', 'Nie posiadasz takiej ilości!')
  await donate(/Plan ognisty, fragment 3/, '2', 'fragment Plan ognisty, fragment 3, 2 szt.')
  await donate(/Eliksir Illuminati/, '3', 'Nie posiadasz takiej ilości!')
  await donate(/Eliksir Illuminati/, '1', 'kompletny plan Eliksir Illuminati, 1 szt.')
  expect(await journalOf(game, clan.leader.id)).toContain('dodał do astralnego skarbca klanu')

  for (const name of ['fragmenty', 'komponenty', 'kompletne plany']) {
    await donor.act(`Przekaż wszystkie ${name}`, 'Dodałeś do astralnego skarbca klanu: wszystkie swoje', {
      confirm: true,
    })
    await expect(donor.page.getByRole('button', { name: `Przekaż wszystkie ${name}` })).toBeHidden()
  }
  await expect(form).toContainText('Nie ma nic do przekazania.')
  const { astralPieces, astralPlans } = game.schema
  const pieces = await game.db.select().from(astralPieces).where(eq(astralPieces.tribeId, clan.id))
  expect(pieces).toHaveLength(3)
  expect(pieces.find((piece) => piece.kind === 'M')).toMatchObject({ tier: 1, piece: 2, amount: 3 })
  const plans = await game.db.select().from(astralPlans).where(eq(astralPlans.tribeId, clan.id))
  expect(plans).toMatchObject([{ kind: 'R', tier: 2, amount: 2 }])
  // Zwykły klanowicz nie może nic wydać ani połączyć.
  await expect(donor.section('Daj przedmiot graczowi')).toBeHidden()
})

test('magazyn astralny: darowizna z nieaktualnej strony nic nie daje', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['astralwarehouse'] })
  const donor = await clan.join()
  await addAstral(game.db, { ownerId: donor.id }, { kind: 'C', tier: 0, piece: 0 })
  await donor.goto('/moj-klan/magazyn-astralny')
  await expect(donor.section('Dotuj klan').getByLabel('Element')).toBeVisible()
  await game.db.delete(game.schema.astralPieces).where(eq(game.schema.astralPieces.ownerId, donor.id))
  await donor.act('Przekaż wszystkie komponenty', 'Nie masz nic do przekazania!', { confirm: true })
})

test('magazyn astralny: łączenie i wydawanie', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['astralwarehouse'] })
  const { leader } = clan
  const friend = await game.createPlayer()
  const ours = { tribeId: clan.id }
  const { astralPieces, astralPlans } = game.schema
  for (let piece = 0; piece < ASTRAL.M.pieces; piece++) {
    await addAstral(game.db, ours, { kind: 'M', tier: 0, piece }, piece ? 1 : 2)
  }
  await leader.goto('/moj-klan/magazyn-astralny')
  const plans = leader.page.getByRole('table', { name: 'Mapy, plany, przepisy i wzory' })
  await expect(plans.getByRole('row').filter({ hasText: 'Plan ognisty' })).toContainText('0 / 5')
  await leader.act('Połącz', 'Skompletowałeś plan: Plan demoniczny.', { within: plans })
  expect(await game.db.select().from(astralPlans).where(eq(astralPlans.tribeId, clan.id))).toMatchObject([
    { kind: 'M', tier: 0, amount: 1 },
  ])

  const form = leader.section('Daj przedmiot graczowi')
  const give = async (option: RegExp, amount: string, message: string) => {
    await choose(leader, 'Element', option, form)
    await form.getByLabel('Ilość', { exact: true }).fill(amount)
    await leader.pickPlayer('Odbiorca', friend, form)
    await leader.act('Przekaż', message, { within: form })
  }
  await give(/fragment 1/, '2', 'Klan nie posiada takiej ilości!')
  await give(/fragment 1/, '1', `Przekazałeś graczowi ${friend.name}: fragment`)
  await give(/^Plan demoniczny × 1/, '2', 'Klan nie posiada takiej ilości!')
  await give(/^Plan demoniczny × 1/, '1', `Przekazałeś graczowi ${friend.name}: kompletny plan`)
  expect(await game.db.select().from(astralPieces).where(eq(astralPieces.ownerId, friend.id))).toMatchObject([
    { kind: 'M', tier: 0, piece: 0, amount: 1 },
  ])
  expect(await game.db.select().from(astralPlans).where(eq(astralPlans.ownerId, friend.id))).toHaveLength(1)
  expect(await journalOf(game, friend.id)).toContain('Dostałeś z klanu: kompletny plan')
})

test('magazyn astralny: brak fragmentu nie pozwala połączyć planu', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['astralwarehouse'] })
  for (let piece = 0; piece < ASTRAL.M.pieces; piece++) {
    await addAstral(game.db, { tribeId: clan.id }, { kind: 'M', tier: 0, piece })
  }
  const { leader } = clan
  await leader.goto('/moj-klan/magazyn-astralny')
  await expect(leader.page.getByRole('button', { name: 'Połącz' })).toBeVisible()
  const { astralPieces } = game.schema
  await game.db.delete(astralPieces).where(and(eq(astralPieces.tribeId, clan.id), eq(astralPieces.piece, 4)))
  await leader.act('Połącz', 'Klan nie ma wszystkich fragmentów.')
  expect(await game.db.select().from(astralPieces).where(eq(astralPieces.tribeId, clan.id))).toHaveLength(4)
})

test('rozbudowa sejfu astralnego', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['astralwarehouse'] })
  const { leader } = clan
  await leader.goto('/moj-klan/magazyn-astralny')
  await leader.act('Rozbuduj sejf', 'Klan nie ma dość złota lub surowców')
  for (const goods of ['gold', 'mithril', 'adamantium', 'crystal', 'meteor'] as const) {
    await clan.give(goods, 100_000_000)
  }
  for (const level of [1, 2, 3]) await leader.act('Rozbuduj sejf', `do poziomu ${level}.`)
  await expect(leader.page.getByRole('button', { name: 'Rozbuduj sejf' })).toBeHidden()
  expect((await clan.stock()).gold).toBeLessThan(100_000_000)
})

test('budowa astralnej machiny', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['astralwarehouse'], leader: { energy: 60 } })
  const { leader } = clan
  await leader.goto('/moj-klan/magazyn-astralny')
  await expect(leader.section('Budowa astralnej machiny')).toContainText('brakuje mu komponentów')
  for (const kind of ASTRAL_COMPONENT_KINDS) {
    for (const [tier, amount] of ASTRAL_MACHINE.components[kind].entries()) {
      await addAstral(game.db, { ownerId: leader.id }, { kind, tier, piece: 0 }, amount)
    }
  }
  await leader.page.reload()
  await leader.act('Przekaż wszystkie komponenty', 'Dodałeś do astralnego skarbca klanu', { confirm: true })
  const energy = leader.page.getByLabel('Ile energii', { exact: true })
  await energy.fill('61')
  await leader.act('Buduj machinę', 'Nie masz tyle energii!')
  await energy.fill('1001')
  await leader.act('Buduj machinę', 'więcej niż 1000 energii w ciągu jednego dnia')
  await energy.fill('40')
  await leader.act('Buduj machinę', 'Przeznaczyłeś na budowę astralnej machiny 40 energii.')
  await expect(leader.section('Budowa astralnej machiny')).toContainText('przeznaczono już 40 z')
  expect((await leader.row()).energy).toBe(20)
  const { tribeAstral } = game.schema
  const machine = async (fields: Partial<typeof tribeAstral.$inferInsert> = {}) => {
    if (Object.keys(fields).length) {
      await game.db.update(tribeAstral).set(fields).where(eq(tribeAstral.tribeId, clan.id))
    }
    const [row] = await game.db.select().from(tribeAstral).where(eq(tribeAstral.tribeId, clan.id))
    return row!
  }
  expect(await machine()).toMatchObject({ machineUsed: 0, machineDirected: 40 })
  await machine({ machineUsed: ASTRAL_MACHINE.energy - 45 })
  await energy.fill('10')
  await leader.act('Buduj machinę', 'Nie możesz przeznaczyć więcej energii niż potrzeba!')
})
