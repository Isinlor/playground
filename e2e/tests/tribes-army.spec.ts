import { addAstral } from '@orodlin/server/core/inventory'
import { and, eq } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'
import { type Clan, type ClanSetup, foundClan, journalOf } from '../support/tribes.ts'

const HQ = '/moj-klan/kwatera-glowna'
const HOUR = 3_600_000
const ago = (ms: number) => new Date(Date.now() - ms)
/** Do bitwy wlicza się siła klanowiczów, więc przywódca bez cech nie zmienia rachunków. */
const POWERLESS = { leader: { strength: 0, endurance: 0, agility: 0 } } as const satisfies ClanSetup

const militaryClan = (game: Game, setup: ClanSetup = {}) =>
  foundClan(game, { buildings: ['headquarters', 'storage', 'barracks'], ...setup })

async function arm(
  clan: Clan,
  type: 'weapon' | 'armor' | 'helmet' | 'shield' | 'legs',
  power: number,
  amount: number,
) {
  await clan.game.db.insert(clan.game.schema.tribeGear).values({ tribeId: clan.id, type, power, amount })
}
/** Armia stojąca już pod murami celu. */
async function deploy(
  clan: Clan,
  target: Clan,
  fields: Partial<typeof clan.game.schema.tribeArmies.$inferInsert> = {},
) {
  const [army] = await clan.game.db
    .insert(clan.game.schema.tribeArmies)
    .values({
      tribeId: clan.id,
      targetTribeId: target.id,
      name: 'Czarna Gwardia',
      password: `hasło${clan.id}`,
      mission: 'attack',
      mercenaries: 100,
      attack: 1000,
      defence: 200,
      arrivesAt: ago(1000),
      ...fields,
    })
    .returning()
  return army!
}
const armiesOf = (clan: Clan) => {
  const { tribeArmies } = clan.game.schema
  return clan.game.db.select().from(tribeArmies).where(eq(tribeArmies.tribeId, clan.id))
}
const gearOf = (clan: Clan) => {
  const { tribeGear } = clan.game.schema
  return clan.game.db.select().from(tribeGear).where(eq(tribeGear.tribeId, clan.id))
}

test('zaciąg dowódców i najemników', async ({ game }) => {
  const clan = await militaryClan(game)
  const { leader } = clan
  await leader.goto(HQ)
  const generals = leader.page.getByLabel('Ilu dowódców')
  const mercenaries = leader.page.getByLabel('Ilu najemników', { exact: true })
  await generals.fill('1')
  await leader.act('Zaciągnij dowódców', 'Klan nie ma dość złota i mithrilu, by zaciągnąć dowódcę.')
  await mercenaries.fill('1')
  await leader.act('Zaciągnij najemników', 'Klan nie ma dość złota i mithrilu, by zaciągnąć najemnika.')
  // 10 tysięcy za pierwszego i 20 za drugiego dowódcę; na trzeciego już nie starczy.
  await clan.give('gold', 45_000)
  await clan.give('mithril', 1000)
  await generals.fill('5')
  await leader.act('Zaciągnij dowódców', 'Zaciągnąłeś dowódców: 2.')
  expect(await clan.row()).toMatchObject({ generals: 2, gold: 15_000 })
  expect((await clan.stock()).mithril).toBe(970)
  await mercenaries.fill('10')
  await leader.act('Zaciągnij najemników', 'Zaciągnąłeś najemników: 10.')
  await mercenaries.fill('10')
  await leader.act('Zaciągnij najemników', 'Zaciągnąłeś najemników: 5.')
  expect(await clan.row()).toMatchObject({ mercenaries: 15, gold: 0 })
  await expect(leader.section('Najemnicy')).toContainText('Posiadasz 15 najemników.')
  expect(await journalOf(game, leader.id)).toContain('zaciągnął do klanu dowódców: 2')
})

test('przegląd obronności klanu', async ({ game }) => {
  const clan = await militaryClan(game, {
    buildings: ['headquarters', 'storage', 'barracks', 'fort', 'palisade', 'moat', ['watchtower', 2]],
    mercenaries: 5,
  })
  const ally = await militaryClan(game, { leader: { level: 1, strength: 6, endurance: 2, agility: 2 } })
  await deploy(ally, clan, { mission: 'defence', name: 'Odsiecz', attack: 50, defence: 60 })
  await arm(clan, 'weapon', 10, 3)
  await arm(clan, 'weapon', 2, 1)
  await arm(clan, 'armor', 7, 9)
  await clan.leader.set({ level: 10, strength: 20, endurance: 10, agility: 6 })
  await clan.leader.goto(`${HQ}/obronnosc`)
  const row = (name: RegExp) => clan.leader.page.getByRole('row').filter({ hasText: name })
  await expect(row(/Klanowicze \(1\)/)).toContainText(/230\s*130/)
  // Czterech najemników ma broń; tylko oni walczą i biorą najlepszy sprzęt.
  await expect(row(/Najemnicy zdolni do walki \(4\)/)).toBeVisible()
  await expect(row(/Broń, sztuk 4/)).toContainText('64')
  await expect(row(/Pancerze, sztuk 4/)).toContainText('28')
  // Klanowicze sojusznika atakiem wzmacniają obronę, a obroną atak.
  await expect(row(/Odsiecz/)).toContainText(/53\s*67/)
  await expect(row(/Budynki obronne/)).toContainText('+10%')
  await expect(row(/Obwarowania/)).toContainText('+2%')
  await expect(row(/Wieże obronne/)).toContainText('+2%')
  await expect(row(/Inne fortyfikacje/)).toContainText('+2%')
  await expect(row(/Razem/)).toContainText(String(230 + 64 + 53))
  await expect(row(/Razem/)).toContainText(String((130 + 28 + 67) * 1.16))
})

test('wysłanie armii', async ({ game }) => {
  const target = await foundClan(game)
  const clan = await militaryClan(game)
  const { leader } = clan
  await leader.goto(`${HQ}/nowa-armia`)
  const order = async (name: string, mercenaries: number) => {
    await leader.page.getByLabel('Nazwa armii').fill(name)
    await leader.page.getByLabel('Ilość najemników', { exact: true }).fill(String(mercenaries))
  }
  await order('Zgraja', 12)
  await leader.page.getByLabel('Cel misji').selectOption({ label: target.name })
  const send = (message: string) => leader.act('Wyślij armię', message)
  await send('Nie posiadasz odpowiedniej liczby generałów.')
  await clan.set({ generals: 2, mercenaries: 12 })
  await send('Nie posiadasz broni, aby stworzyć armię.')
  await arm(clan, 'weapon', 10, 8)
  await arm(clan, 'weapon', 3, 40)
  await arm(clan, 'legs', 5, 6)
  // Bez złota albo mithrilu rusza sam zwiadowca, choć i on zajmuje dowódcę.
  const { tribeArmies } = game.schema
  const scoutOnly = async (lacking: string) => {
    await send(`Nie posiadasz wystarczającej ilości ${lacking}, aby wysłać armię!`)
    expect(await armiesOf(clan)).toMatchObject([{ mercenaries: 1, attack: 1, defence: 1 }])
    await game.db.delete(tribeArmies).where(eq(tribeArmies.tribeId, clan.id))
    await order('Zgraja', 12)
  }
  await scoutOnly('złota')
  await clan.give('gold', 1024)
  await scoutOnly('mithrilu')
  await clan.give('mithril', 1000)
  await leader.roll(42)
  await send('Stworzyłeś nową armię: Zgraja')
  const [army] = await armiesOf(clan)
  expect(army).toMatchObject({
    targetTribeId: target.id,
    password: 'Zgraja42',
    mission: 'attack',
    mercenaries: 12,
    // Liczy się cały wolny sprzęt, choć najemnicy zabierają tylko najlepsze sztuki.
    attack: 12 + 8 * 10 + 40 * 3,
    defence: 12 + 6 * 5,
    returning: false,
  })
  expect(army!.arrivesAt.getTime()).toBeGreaterThan(Date.now() + HOUR - 60_000)
  expect((await clan.row()).gold).toBe(1000 - 24)
  expect((await clan.stock()).mithril).toBeLessThan(1000)
  const stored = (await gearOf(clan)).filter((pile) => pile.armyId === null)
  expect(stored).toMatchObject([{ type: 'weapon', power: 3, amount: 36 }])

  await order('Druga', 1)
  await send('Tylko jedna twoja armia może stacjonować w tym klanie lub go atakować.')
  // Obrona to osobna misja, a najemnicy z drugiej armii nadal liczą się klanowi.
  await leader.page.getByLabel('Obrona klanu').check()
  await leader.page.getByLabel('Hasło').fill('sezam')
  await send('Stworzyłeś nową armię: Druga')
  expect((await armiesOf(clan)).find((one) => one.name === 'Druga')).toMatchObject({
    password: 'sezam',
    mission: 'defence',
    mercenaries: 1,
  })
})

test('odwrót armii i powrót do domu', async ({ game }) => {
  const target = await foundClan(game)
  const clan = await militaryClan(game, { generals: 1, mercenaries: 10 })
  const { leader } = clan
  const { tribeArmies, tribeGear } = game.schema
  await leader.goto(`${HQ}/armie`)
  await expect(leader.page.getByText('Nie ma żadnych aktualnie operujących armii.')).toBeVisible()
  const army = await deploy(clan, target, { mercenaries: 10, arrivesAt: new Date(Date.now() + HOUR / 2) })
  await game.db
    .insert(tribeGear)
    .values({ tribeId: clan.id, armyId: army.id, type: 'weapon', power: 4, amount: 10 })
  await arm(clan, 'weapon', 4, 5)
  await leader.page.reload()
  const card = leader.page.getByRole('article', { name: 'Armia: Czarna Gwardia' })
  await expect(card).toContainText('Na miejscu')
  await expect(card.getByRole('button', { name: 'Zaatakuj' })).toHaveCount(0)
  await leader.act('Wycofaj', 'Wycofałeś swoją armię.', { within: card, confirm: true })
  await expect(card.getByRole('button', { name: 'Wycofaj' })).toHaveCount(0)
  // Szła pół godziny, więc tyle samo wraca.
  const [returning] = await armiesOf(clan)
  expect(returning!.returning).toBe(true)
  expect(Math.abs(returning!.arrivesAt.getTime() - Date.now() - HOUR / 2)).toBeLessThan(30_000)

  await game.db
    .update(tribeArmies)
    .set({ arrivesAt: ago(1000) })
    .where(eq(tribeArmies.id, army.id))
  await leader.goto(`${HQ}/nowa-armia`)
  const free = leader.page.getByLabel('Wolne siły')
  await expect(free).toContainText('15')
  // Pierwszy rozkaz po powrocie odkłada sprzęt do magazynu.
  await clan.give('gold', 1000)
  await clan.give('mithril', 10)
  await leader.goto(HQ)
  await leader.page.getByLabel('Ilu najemników', { exact: true }).fill('1')
  await leader.act('Zaciągnij najemników', 'Zaciągnąłeś najemników: 1.')
  expect(await armiesOf(clan)).toHaveLength(0)
  expect(await gearOf(clan)).toMatchObject([{ armyId: null, power: 4, amount: 15 }])
})

test('nieaktualny rozkaz odwrotu i ataku', async ({ game }) => {
  const target = await foundClan(game)
  const clan = await militaryClan(game, { generals: 1, mercenaries: 100 })
  const { leader } = clan
  const { tribeArmies } = game.schema
  const army = await deploy(clan, target)
  await leader.goto(`${HQ}/armie`)
  await expect(leader.page.getByRole('button', { name: 'Zaatakuj' })).toBeVisible()
  const update = (fields: Partial<typeof army>) =>
    game.db.update(tribeArmies).set(fields).where(eq(tribeArmies.id, army.id))
  await update({ returning: true, arrivesAt: new Date(Date.now() + HOUR) })
  await leader.act('Wycofaj', 'Ta armia już wraca do domu.', { confirm: true })
  await update({ returning: false, arrivesAt: ago(1000) })
  await leader.page.reload()
  await expect(leader.page.getByRole('button', { name: 'Zaatakuj' })).toBeVisible()
  await update({ arrivesAt: new Date(Date.now() + HOUR) })
  await leader.act('Zaatakuj', 'Ta armia nie dotarła jeszcze pod wrogi klan.', { confirm: true })
  await update({ arrivesAt: ago(1000) })
  await leader.page.reload()
  await expect(leader.page.getByRole('button', { name: 'Zaatakuj' })).toBeVisible()
  await game.db.delete(tribeArmies).where(eq(tribeArmies.id, army.id))
  await leader.act('Zaatakuj', 'Nie ma takiej armii.', { confirm: true })
})

test('zwycięski szturm z sojusznikiem: łupy, straty i dzienniki', async ({ game }) => {
  const victim = await militaryClan(game, {
    ...POWERLESS,
    goods: { gold: 1000, mithril: 200, pine: 10 },
    mercenaries: 10,
  })
  await arm(victim, 'weapon', 5, 4)
  await arm(victim, 'helmet', 3, 2)
  await addAstral(game.db, { tribeId: victim.id }, { kind: 'M', tier: 0, piece: 1 }, 2)
  await addAstral(game.db, { tribeId: victim.id }, { kind: 'O', tier: 3, piece: 0 }, 1)
  const { tribeAstral, astralPieces } = game.schema
  await game.db.insert(tribeAstral).values({ tribeId: victim.id, machineUsed: 500, machineDirected: 80 })
  const defenders = await militaryClan(game, { ...POWERLESS, mercenaries: 7 })
  await deploy(defenders, victim, { mission: 'defence', mercenaries: 7, attack: 7, defence: 7 })

  const clan = await militaryClan(game, { ...POWERLESS, mercenaries: 100 })
  const ally = await militaryClan(game, { ...POWERLESS, mercenaries: 100 })
  await deploy(clan, victim, { password: 'razem', attack: 750, arrivesAt: ago(5000) })
  await deploy(ally, victim, { password: 'razem', attack: 250, name: 'Sojusznicy' })
  // Sojusznik dotarł później, więc nie on wydaje rozkaz.
  await ally.leader.goto(`${HQ}/armie`)
  await expect(ally.leader.page.getByText('Armie sprzymierzone')).toBeVisible()
  await expect(ally.leader.page.getByRole('button', { name: 'Zaatakuj' })).toHaveCount(0)

  const { leader } = clan
  await leader.goto(`${HQ}/armie`)
  await expect(leader.page.getByRole('main')).toContainText('Razem na miejscu: 200 najemników, atak 1 000')
  // Siły 100% i 100%, łupy po 10%, cały stos fragmentów i komponent zdobyte, bez szczęśliwego trafu, 50 energii.
  await leader.roll(100, 100, 10, 10, 51, 15, 4, 0, 0, 50)
  await leader.act('Zaatakuj', 'i wygrał. Zebrane łupy:', { confirm: true })
  await expect(leader.flash).toContainText('Złoto: 75, Mithril: 15, 2 fragmenty astralne')
  await expect(leader.flash).toContainText('1 komponent astralny')

  expect(await victim.stock()).toMatchObject({ gold: 900, mithril: 180, pine: 10 })
  expect(await clan.stock()).toMatchObject({ gold: 75, mithril: 15 })
  expect(await ally.stock()).toMatchObject({ gold: 25, mithril: 5 })
  expect(await victim.row()).toMatchObject({ mercenaries: 6 })
  expect(await clan.row()).toMatchObject({ mercenaries: 100 })
  // Armia obrońców przepadła, ale najęci ludzie nadal liczą się klanowi.
  expect(await defenders.row()).toMatchObject({ mercenaries: 7 })
  expect(await armiesOf(defenders)).toHaveLength(0)
  expect(await gearOf(victim)).toHaveLength(0)
  expect(await armiesOf(clan)).toMatchObject([{ returning: true }])
  expect(await armiesOf(ally)).toMatchObject([{ returning: true }])
  const loot = await game.db.select().from(astralPieces).where(eq(astralPieces.tribeId, clan.id))
  expect(loot.map(({ kind, tier, amount }) => `${kind}${tier}x${amount}`).sort()).toEqual(['M0x2', 'O3x1'])
  const [machine] = await game.db.select().from(tribeAstral).where(eq(tribeAstral.tribeId, victim.id))
  expect(machine).toMatchObject({ machineUsed: 500, machineDirected: 30 })

  expect(await journalOf(game, victim.leader.id, 'fight')).toMatch(/i przegrał\. Tracicie: .*50 energii/)
})

test('szczęśliwy zwycięzca przetrząsa cały magazyn astralny', async ({ game }) => {
  const victim = await militaryClan(game)
  for (const piece of [0, 1, 2]) {
    await addAstral(game.db, { tribeId: victim.id }, { kind: 'P', tier: 0, piece })
  }
  const clan = await militaryClan(game, { mercenaries: 100 })
  await deploy(clan, victim)
  const { leader } = clan
  await leader.goto(`${HQ}/armie`)
  await leader.roll(100, 100, 50, 16, 3, 5, 6, 1)
  await leader.act('Zaatakuj', 'Zebrane łupy: 2 fragmenty astralne.', { confirm: true })
})

test('odparty szturm niszczy armię, a remis rozchodzi się bez strat', async ({ game }) => {
  const victim = await militaryClan(game, POWERLESS)
  await arm(victim, 'armor', 1000, 10)
  await arm(victim, 'weapon', 1, 10)
  await victim.set({ mercenaries: 10 })
  const clan = await militaryClan(game, { ...POWERLESS, mercenaries: 150 })
  const { leader } = clan
  await deploy(clan, victim, { attack: 9000 })
  await leader.goto(`${HQ}/armie`)
  await leader.roll(100, 90)
  await leader.act('Zaatakuj', 'Walka nie została rozstrzygnięta', { confirm: true })
  expect(await armiesOf(clan)).toMatchObject([{ returning: true }])
  const { tribeArmies } = game.schema
  await game.db.delete(tribeArmies).where(eq(tribeArmies.tribeId, clan.id))

  // Rozbita armia nie pomniejsza liczby najętych ludzi.
  await deploy(clan, victim, { attack: 9000 })
  await leader.page.reload()
  await leader.roll(100, 100)
  await leader.act('Zaatakuj', 'i przegrał. Wasze wojska rozpierzchły się', { confirm: true })
  expect(await armiesOf(clan)).toHaveLength(0)
  expect(await clan.row()).toMatchObject({ mercenaries: 150 })
  expect(await victim.row()).toMatchObject({ mercenaries: 10 })
  expect(await journalOf(game, victim.leader.id, 'fight')).toContain('i wygrał.')
})

test('rozkaz do wspólnego ataku wydaje pierwsza armia', async ({ game }) => {
  const victim = await foundClan(game)
  const first = await militaryClan(game)
  const second = await militaryClan(game)
  await deploy(second, victim, { password: 'razem' })
  await second.leader.goto(`${HQ}/armie`)
  await expect(second.leader.page.getByRole('button', { name: 'Zaatakuj' })).toBeVisible()
  const army = await deploy(first, victim, { password: 'razem', arrivesAt: ago(HOUR) })
  await second.leader.act('Zaatakuj', 'armia dotarła na miejsce jako pierwsza', { confirm: true })
  const { tribeArmies } = game.schema
  const [untouched] = await game.db
    .select()
    .from(tribeArmies)
    .where(and(eq(tribeArmies.id, army.id), eq(tribeArmies.returning, false)))
  expect(untouched).toBeDefined()
})
