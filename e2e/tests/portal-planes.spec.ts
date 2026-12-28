import { eq } from 'drizzle-orm'
import { BOW, changeFight, missed, move, punch, SWORD, strike } from '../support/combat.ts'
import {
  astralOf,
  changeBehind,
  encounterOf,
  giveMap,
  leaveFight,
  MIGHT,
  mapsOf,
  TITAN,
} from '../support/exploration.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const GLABREZU = [0, 800]

/** Przechodzi przez portal w stajni i rozpoczyna walkę ze strażnikiem pierwszego planu. */
async function charge(game: Game, hero: Session): Promise<void> {
  await hero.set({ hp: 5000, energy: 100 })
  await giveMap(game, hero, 0)
  await hero.goto('/stajnia')
  await hero.act('Plan demoniczny', 'Przekraczasz portal.', { confirm: true })
  await expect(hero.page).toHaveURL('/astralny-plan')
  await hero.roll(...GLABREZU)
  await hero.act('Walcz', 'Rozpoczyna się walka!')
}
const KILL = punch(MIGHT)

test('portale w stajni prowadzą na plany, do których gracz ma mapy', async ({ game }) => {
  const hero = await game.play({ ...TITAN, location: 'altara' })
  await hero.goto('/stajnia')
  await expect(hero.section('Magiczne portale')).toHaveCount(0)
  await giveMap(game, hero, 0)
  await giveMap(game, hero, 6, 2)
  await hero.goto('/stajnia')
  const portals = hero.section('Magiczne portale')
  await expect(portals.getByRole('button', { name: 'Plan śmiertelny (2)' })).toBeVisible()

  await hero.set({ energy: 0.5 })
  await hero.act('Plan demoniczny', 'Nie masz energii, aby podróżować!', { confirm: true })
  const door = portals.getByRole('button', { name: 'Plan demoniczny' })
  await changeBehind(hero, '/stajnia', door, { energy: 100, hp: 0 })
  await hero.act('Plan demoniczny', 'Nie możesz podróżować, ponieważ jesteś martwy!', { confirm: true })
  await hero.set({ hp: 5000 })
  await hero.goto('/stajnia')
  await hero.act('Plan śmiertelny (2)', 'Przekraczasz portal.', { confirm: true })
  await expect(hero.page.getByText('wprost na ciebie Szkarłatny Lich!')).toBeVisible()
  await expect(hero.page.getByText('do 51 energii')).toBeVisible()
  expect(await hero.row()).toMatchObject({ location: 'astral_plane' })
  expect(await mapsOf(game, hero)).toBe(2)

  const other = await game.play({ ...TITAN, location: 'altara' })
  await giveMap(game, other, 0)
  await other.goto('/stajnia')
  await expect(other.section('Magiczne portale')).toBeVisible()
  await game.db.delete(game.schema.astralPlans).where(eq(game.schema.astralPlans.ownerId, other.id))
  await other.act('Plan demoniczny', 'Nie masz mapy do tego planu!', { confirm: true })
  expect(await other.row()).toMatchObject({ location: 'altara' })
})

test('zwycięstwo nad strażnikiem: komponent, umiejętność i powrót do Meredith', async ({ game }) => {
  const hero = await game.play({ ...TITAN, location: 'altara' })
  await charge(game, hero)

  // W trakcie walki strona planu odsyła do niej.
  await hero.goto('/astralny-plan')
  await hero.page.getByRole('link', { name: 'Wróć do walki' }).click()
  await hero.roll(...KILL)
  await hero.act('Normalny atak', 'Zwycięstwo!')
  const { exp } = await hero.row()
  expect(exp).toBeGreaterThan(0)
  await hero.roll(90)
  await leaveFight(hero, '/miasto', 'Z cielska wyciągasz astralny komponent: Ząb Glabrezu!')
  // Bez broni ani łuku w ręku rozwija się magia; energia to 1 + 40 / 5.
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: 91, magic: 1, attack: 0, shooting: 0 })
  expect(await astralOf(game, hero)).toEqual([{ kind: 'C', tier: 0, piece: 0, amount: 1 }])
  expect(await mapsOf(game, hero)).toBe(0)
  const { playerStatistics } = game.schema
  const [statistics] = await game.db
    .select()
    .from(playerStatistics)
    .where(eq(playerStatistics.playerId, hero.id))
  expect(statistics).toMatchObject({ key: 'astralMonstersKilled', value: 1 })
  expect(await encounterOf(game, hero)).toBeUndefined()

  // Broń i łuk ćwiczą własne umiejętności, a rzut powyżej 90 zostawia gracza z pustymi rękami.
  await hero.giveItem(SWORD, { place: 'equipped' })
  await charge(game, hero)
  await hero.roll(...strike())
  await hero.act('Normalny atak', 'Zwycięstwo!')
  await hero.roll(91)
  const { attack } = await hero.row()
  await leaveFight(hero, '/miasto', 'ta poczwara nic przy sobie nie miała!')
  expect((await hero.row()).attack).toBeCloseTo(attack + 1)
  expect(await astralOf(game, hero)).toHaveLength(1)
})

test('łucznik ćwiczy strzelanie', async ({ game }) => {
  const hero = await game.play({ ...TITAN, location: 'altara', exp: 0 })
  await hero.giveItem(BOW, { place: 'equipped' })
  await charge(game, hero)
  await changeFight(game, hero, { round: 24 })
  await hero.roll(...missed)
  await hero.act('Odpocznij', 'Walka nie została rozstrzygnięta!')
  await leaveFight(hero, '/miasto', 'Udajesz się do portalu, a bestia odprowadza cię spokojnie wzrokiem.')
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: 91, shooting: 0 })
  expect(await mapsOf(game, hero)).toBe(0)
})

test('ucieczka z planu i śmierć na nim', async ({ game }) => {
  const hero = await game.play({ ...TITAN, location: 'altara' })
  await charge(game, hero)
  await hero.roll(1, 1)
  await hero.act('Uciekaj', 'Udało ci się uciec!')
  await leaveFight(hero, '/miasto', 'wpadasz na zdumionego przechodnia')
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: 91 })

  await charge(game, hero)
  await hero.set({ hp: 0, energy: 3 })
  await move(hero, 'Normalny atak')
  await leaveFight(hero, '/uzdrowiciel', 'Po pewnym czasie budzisz się w szpitalu w Meredith.')
  // Wyprawa kosztuje 9 punktów, nawet jeśli gracz tylu nie ma.
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: -6, hp: 0 })
  expect(await mapsOf(game, hero)).toBe(0)

  // Zabity przez kogoś innego, zanim ruszył do walki, też trafia do szpitala.
  await hero.set({ hp: 5000, energy: 100 })
  await giveMap(game, hero, 1)
  await hero.goto('/stajnia')
  await hero.act('Plan ognisty', 'Przekraczasz portal.', { confirm: true })
  await hero.set({ hp: 0 })
  await hero.act('Walcz', 'Po pewnym czasie budzisz się w szpitalu w Meredith.')
  await expect(hero.page).toHaveURL('/uzdrowiciel')
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: 87 })
  expect(await encounterOf(game, hero)).toBeUndefined()
})
