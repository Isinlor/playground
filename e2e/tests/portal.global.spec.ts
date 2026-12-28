import { and, desc, eq } from 'drizzle-orm'
import { changeFight, move, punch } from '../support/combat.ts'
import { changeBehind, encounterOf, leaveFight, MIGHT, TITAN } from '../support/exploration.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const KILL = punch(MIGHT)
/** Złoto i doświadczenie Strażnika; jego cechy nie podlegają losowaniu. */
const GUARDIAN = [5_000_000, 1_000_000]
const SEEKER = { ...TITAN, location: 'altara', mapPieces: 12 } as const

test.beforeEach(async ({ game }) => {
  await game.setSetting('heroId', null)
  await game.setSetting('portalPrize', null)
})

async function followOldMan(hero: Session): Promise<void> {
  await hero.goto('/stajnia')
  const oldMan = hero.section('Dziwny starzec')
  await hero.act('Tak', 'Niepewnie przechodzisz przez portal.', { within: oldMan })
  await expect(hero.page).toHaveURL('/portal')
}
async function defeatGuardian(hero: Session): Promise<void> {
  await hero.roll(...GUARDIAN)
  await hero.act('Walczę', 'szybko przygotowujesz się do walki.')
  await expect(hero.page).toHaveURL('/walka')
  await hero.roll(...KILL)
  await hero.act('Normalny atak', 'Zwycięstwo!')
  await leaveFight(hero, '/portal')
  await expect(hero.section('Skarby Pierwszych')).toBeVisible()
}
const isHero = async (game: Game, hero: Session): Promise<boolean> => {
  const { playerRoles } = game.schema
  const rows = await game.db
    .select()
    .from(playerRoles)
    .where(and(eq(playerRoles.playerId, hero.id), eq(playerRoles.roleId, 19)))
  return rows.length === 1
}

test('starzec w stajni czeka na tego, kto złożył mapę skarbów', async ({ game }) => {
  const hero = await game.play({ ...SEEKER, mapPieces: 9 })
  await hero.goto('/stajnia')
  await expect(hero.section('Dokąd jedziesz?')).toBeVisible()
  await expect(hero.section('Dziwny starzec')).toHaveCount(0)
  await hero.set({ mapPieces: 12 })
  await hero.goto('/stajnia')
  const oldMan = hero.section('Dziwny starzec')
  await expect(oldMan).toContainText('Czy chcesz wyruszyć w to miejsce?')
  await oldMan.getByRole('button', { name: 'Nie' }).click()
  await expect(oldMan).toContainText('Po tych słowach odchodzi.')

  const yes = oldMan.getByRole('button', { name: 'Tak' })
  await changeBehind(hero, '/stajnia', yes, { hp: 0 })
  await hero.act('Tak', 'Nie możesz podróżować, ponieważ jesteś martwy!', { within: oldMan })
  await hero.set({ hp: 5000 })
  await changeBehind(hero, '/stajnia', yes, { mapPieces: 9 })
  await hero.act('Tak', 'Nikt na ciebie nie czeka.', { within: oldMan })
  await hero.set({ mapPieces: 12 })
  await followOldMan(hero)
  await expect(hero.page.getByText('Przed sobą widzisz przerzucony nad przepaścią most')).toBeVisible()
  expect(await hero.row()).toMatchObject({ mapPieces: 2, location: 'portal' })

  // Gdy era ma już bohatera, starzec nie przychodzi do nikogo.
  await game.setSetting('heroId', hero.id)
  const late = await game.play(SEEKER)
  await late.goto('/stajnia')
  await expect(late.section('Dokąd jedziesz?')).toBeVisible()
  await expect(late.section('Dziwny starzec')).toHaveCount(0)
})

test('odwrót spod zamku kosztuje całą energię', async ({ game }) => {
  const hero = await game.play({ ...SEEKER, location: 'portal' })
  await hero.goto('/portal')
  await hero.set({ energy: 0 })
  await hero.act('Walczę', 'Nie masz wystarczająco dużo energii, aby walczyć.')
  await hero.set({ energy: 10 })
  await hero.act('Uciekam', 'Dlatego na razie musisz odpocząć.', { confirm: true })
  await expect(hero.page).toHaveURL('/miasto')
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: 0 })

  // Zabitego przed zamkiem droga powrotna już nie męczy.
  await hero.set({ location: 'portal', energy: 10 })
  await changeBehind(hero, '/portal', hero.page.getByRole('button', { name: 'Walczę' }), { hp: 0 })
  await hero.act('Walczę', 'Nie masz wystarczająco dużo życia, aby walczyć.')
  await hero.act('Wróć do Meredith', 'twa dusza podąża z powrotem do szpitala w Meredith.')
  await expect(hero.page).toHaveURL('/uzdrowiciel')
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: 10 })
})

test('ucieczka z walki i porażka ze Strażnikiem', async ({ game }) => {
  const hero = await game.play({ ...SEEKER, location: 'portal' })
  await hero.goto('/portal')
  await hero.roll(...GUARDIAN)
  await hero.act('Walczę', 'szybko przygotowujesz się do walki.')
  // Ta walka nie kończy się remisem po 24 rundach.
  await changeFight(game, hero, { round: 30 })
  await hero.roll(1, 1)
  await hero.act('Uciekaj', 'Udało ci się uciec!')
  await hero.page.getByRole('button', { name: 'Dalej' }).click()
  // Kto wymknął się z walki, wciąż stoi przed zamkiem i może od razu spróbować znowu.
  await expect(hero.page).toHaveURL('/portal')
  const { energy } = await hero.row()
  expect(energy).toBeGreaterThan(0)
  await hero.act('Walczę', 'szybko przygotowujesz się do walki.')
  await hero.set({ hp: 0 })
  await move(hero, 'Normalny atak')
  await leaveFight(hero, '/uzdrowiciel', 'miecz Strażnika spadający na twą głowę')
  expect(await hero.row()).toMatchObject({ location: 'altara', energy: 0, hp: 0 })
  expect(await encounterOf(game, hero)).toBeUndefined()
})

test('pierwszy pogromca Strażnika wybiera artefakt i zostaje bohaterem', async ({ game }) => {
  const hero = await game.play({ ...SEEKER, gender: 'female', location: 'portal' })
  const rival = await game.play({ ...SEEKER, location: 'portal' })
  await hero.goto('/portal')
  await defeatGuardian(hero)
  expect(await hero.row()).toMatchObject({ energy: 0, location: 'portal' })
  await rival.goto('/portal')
  await defeatGuardian(rival)

  await hero.act('Miecz Orodlinu', 'Twoim oczom ukazuje się Miecz Orodlinu.', { confirm: true })
  await expect(hero.section('Powrót z zamku')).toContainText('dostrzegasz obok siebie zawiniątko')
  expect(await hero.row()).toMatchObject({ location: 'altara' })
  expect(await isHero(game, hero)).toBe(true)
  expect(await game.getSetting('heroId')).toBe(hero.id)
  expect(await game.getSetting('portalPrize')).toBe('sword')
  const { items, famousHeroes, updates } = game.schema
  const [sword] = await game.db.select().from(items).where(eq(items.ownerId, hero.id))
  expect(sword).toMatchObject({
    name: 'Miecz Orodlinu',
    type: 'weapon',
    power: 500,
    twoHanded: true,
    durability: 5000,
  })
  const [monument] = await game.db.select().from(famousHeroes).where(eq(famousHeroes.playerId, hero.id))
  expect(monument).toMatchObject({ name: hero.name, fame: 'Człowiek Wojownik' })
  const [announcement] = await game.db.select().from(updates).orderBy(desc(updates.id)).limit(1)
  expect(announcement).toMatchObject({ title: 'Nowa Bohaterka' })
  await hero.page.getByRole('link', { name: 'Zajrzyj do ekwipunku' }).click()
  await expect(hero.page).toHaveURL('/ekwipunek')
  await hero.act('Załóż', 'Założyłaś przedmiot: Miecz Orodlinu')

  // Spóźniony zwycięzca zostaje z niczym przed zamkiem i sam musi z niego wrócić.
  await rival.act('Zbroja Światła', 'Już ktoś wziął przedmiot!', { confirm: true })
  expect(await isHero(game, rival)).toBe(false)
  expect(await rival.row()).toMatchObject({ location: 'portal' })
  expect(await encounterOf(game, rival)).toBeUndefined()
  await rival.act('Uciekam', 'jesteś z powrotem w Meredith', { confirm: true })
  await expect(rival.page).toHaveURL('/miasto')

  // Bohaterka nie szuka już kawałków mapy, a starzec nie przychodzi do niej nawet w nowej erze.
  await game.setSetting('heroId', null)
  await hero.set({ mapPieces: 20 })
  await hero.goto('/stajnia')
  await expect(hero.section('Dokąd jedziesz?')).toBeVisible()
  await expect(hero.section('Dziwny starzec')).toHaveCount(0)
})

test('pozostałe artefakty Pierwszych', async ({ game }) => {
  const { items } = game.schema
  for (const [name, type] of [
    ['Zbroja Światła', 'armor'],
    ['Różdżka Potęgi', 'staff'],
    ['Szata Pierwszych', 'cape'],
  ] as const) {
    await game.setSetting('heroId', null)
    const hero = await game.play({ ...SEEKER, location: 'portal' })
    await hero.goto('/portal')
    await defeatGuardian(hero)
    await hero.act(name, `Twoim oczom ukazuje się ${name}.`, { confirm: true })
    const [relic] = await game.db.select().from(items).where(eq(items.ownerId, hero.id))
    expect(relic).toMatchObject({ name, type, magic: true })
  }
})
