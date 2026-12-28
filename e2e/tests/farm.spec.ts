import { and, eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

type FarmTown = 'altara' | 'ardulith'
const farmOf = async (game: Game, hero: Session, town: FarmTown = 'altara') => {
  const { farms } = game.schema
  const [farm] = await game.db
    .select()
    .from(farms)
    .where(and(eq(farms.playerId, hero.id), eq(farms.town, town)))
  return farm
}
const fieldsOf = (game: Game, hero: Session) => {
  const { farmFields } = game.schema
  return game.db.select().from(farmFields).where(eq(farmFields.playerId, hero.id)).orderBy(farmFields.id)
}
async function found(
  game: Game,
  hero: Session,
  farm: Partial<typeof game.schema.farms.$inferInsert> = {},
): Promise<void> {
  await game.db.insert(game.schema.farms).values({ playerId: hero.id, town: 'altara', ...farm })
}
const plant = (game: Game, hero: Session, field: Partial<typeof game.schema.farmFields.$inferInsert> = {}) =>
  game.db
    .insert(game.schema.farmFields)
    .values({ playerId: hero.id, town: 'altara', herb: 'illani', amount: 10, age: 19, ...field })

/** Nowa postać ma 50 mithrilu i sosny; niektóre scenariusze potrzebują pustych kieszeni. */
const emptyPockets = (game: Game, hero: Session) =>
  game.db.delete(game.schema.playerResources).where(eq(game.schema.playerResources.playerId, hero.id))
const cropRow = (hero: Session, herb: RegExp) =>
  hero.section('Zbieranie ziół').getByRole('row', { name: herb })

test('zakup ziemi: pierwszy obszar i coraz droższe kolejne', async ({ game }) => {
  const hero = await game.play()
  await emptyPockets(game, hero)
  await hero.give('mithril', 14)
  await hero.goto('/farma')
  const plantation = hero.section('Plantacja')
  await expect(plantation).toContainText('Nie masz jeszcze plantacji w Meredith')
  await hero.act('Kup ziemię pod plantację', 'Brak wystarczającej ilości mithrilu!')
  await hero.give('mithril', 86)
  await hero.act('Kup ziemię pod plantację', 'Dokupiłeś nowy obszar ziemi do swojej farmy.')
  expect(await farmOf(game, hero)).toMatchObject({ lands: 1, glasshouses: 0 })
  expect((await hero.resources()).mithril).toBe(85)

  const upgrade = hero.section('Rozbudowa plantacji')
  await upgrade.getByRole('textbox', { name: 'Ile obszarów ziemi' }).fill('3')
  await expect(upgrade).toContainText('Koszt: 90 sztuk mithrilu')
  await hero.act('Kup ziemię', 'Brak wystarczającej ilości mithrilu!')
  await upgrade.getByRole('textbox', { name: 'Ile obszarów ziemi' }).fill('2')
  await hero.act('Kup ziemię', 'Dokupiłeś nowe obszary ziemi do swojej farmy. Zapłaciłeś 45 sztuk mithrilu.')
  expect(await farmOf(game, hero)).toMatchObject({ lands: 3 })
  expect((await hero.resources()).mithril).toBe(40)
  await upgrade.getByRole('textbox', { name: 'Ile obszarów ziemi' }).fill('0')
  await hero.act('Kup ziemię', 'Podaj liczbę większą od zera')
})

test('w każdym mieście gracz ma osobną farmę, a w Pirackiej Przystani żadnej', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith', resources: { mithril: 15 } })
  await found(game, hero, { lands: 5 })
  await hero.goto('/farma')
  await expect(hero.page.getByText('Przekraczając Bramy Miasta')).toBeVisible()
  await hero.act('Kup ziemię pod plantację', 'Dokupiłeś nowy obszar ziemi')
  expect(await farmOf(game, hero, 'ardulith')).toMatchObject({ lands: 1 })
  expect(await farmOf(game, hero)).toMatchObject({ lands: 5 })
  await hero.set({ location: 'town3' })
  await hero.goto('/farma')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
})

test('wyposażenie farmy', async ({ game }) => {
  const hero = await game.play({ gold: 3500 })
  await emptyPockets(game, hero)
  await hero.give('pine', 25)
  await found(game, hero, { lands: 3 })
  await hero.goto('/farma')
  const upgrade = hero.section('Rozbudowa plantacji')
  const buy = async (kind: string, amount: number, message: string) => {
    await upgrade.getByLabel('Wyposażenie').selectOption(kind)
    await upgrade.getByRole('textbox', { name: 'Ile sztuk' }).fill(String(amount))
    await hero.act('Kup wyposażenie', message)
  }
  await hero.act('Kup wyposażenie', 'Wybierz wyposażenie.')
  await buy('glasshouses', 4, 'Nie masz miejsca, aby dokupić kolejne ulepszenia do farmy.')
  await buy('glasshouses', 3, 'Nie masz tyle drewna sosnowego')
  await buy('glasshouses', 1, 'Dokupiłeś szklarnię do swojej farmy. Zapłaciłeś 1 000 sztuk złota i 10 sosny.')
  await hero.give('pine', 100)
  await buy('irrigation', 3, 'Nie masz tylu pieniędzy przy sobie')
  await buy('irrigation', 2, 'Dokupiłeś 2 systemy nawadniające do swojej farmy.')
  await hero.set({ gold: 3000 })
  await buy('creepers', 3, 'Dokupiłeś 3 konstrukcje na pnącza do swojej farmy.')
  expect(await farmOf(game, hero)).toMatchObject({ glasshouses: 1, irrigation: 2, creepers: 3 })
  expect((await hero.row()).gold).toBe(0)
  expect((await hero.resources()).pine).toBe(65)
  await expect(upgrade.getByRole('option', { name: 'konstrukcja na pnącza' })).toBeDisabled()
})

test('suszenie ziół na nasiona', async ({ game }) => {
  const hero = await game.play({ level: 10, energy: 50, resources: { illani: 23, nutari: 4 } })
  await hero.goto('/farma')
  const hut = hero.section('Chatka ogrodnika')
  await expect(hut.getByRole('option', { name: /Nutari/ })).toHaveCount(0)
  await hut.getByLabel('Zioło do suszenia').selectOption('illani')
  await hut.getByRole('textbox', { name: 'Ile paczek nasion' }).fill('10')
  // Z 23 ziół wychodzą cztery paczki; druga się nie udaje.
  await hero.roll(20, 1, 2, 7)
  await hero.act('Wysusz', 'Wysuszyłeś 20 sztuk ziół i otrzymałeś w zamian 3 paczki nasion.')
  await expect(hero.flash).toContainText('0,03 do umiejętności zielarstwo oraz 8 punktów doświadczenia')
  expect(await hero.row()).toMatchObject({ energy: 49.2, herbalism: 0.04, exp: 8 })
  expect(await hero.resources()).toMatchObject({ illani: 3, illani_seeds: 3 })
  await expect(hut).toContainText('Nie masz ziół do suszenia!')
})

test('suszenia odmawia bez energii, ziół i życia', async ({ game }) => {
  const hero = await game.play({ energy: 0.1, resources: { illani: 10 } })
  await hero.goto('/farma')
  const hut = hero.section('Chatka ogrodnika')
  await hut.getByLabel('Zioło do suszenia').selectOption('illani')
  await hut.getByRole('textbox', { name: 'Ile paczek nasion' }).fill('1')
  await hero.act('Wysusz', 'Nie masz tyle energii!')
  await hero.set({ energy: 10, hp: 0 })
  await hero.act('Wysusz', 'Nie możesz suszyć ziół, ponieważ jesteś martwy!')
  await hero.set({ hp: 5 })
  await hero.goto('/farma')
  await hut.getByLabel('Zioło do suszenia').selectOption('illani')
  await hut.getByRole('textbox', { name: 'Ile paczek nasion' }).fill('1')
  await emptyPockets(game, hero)
  await hero.act('Wysusz', 'Nie masz takiej ilości ziół!')
})

test('zasiewanie: energia, umiejętność i dokładanie do świeżej uprawy', async ({ game }) => {
  const hero = await game.play({ level: 5, energy: 10, resources: { illani_seeds: 20 } })
  await found(game, hero, { lands: 12 })
  await hero.goto('/farma')
  const sowing = hero.section('Zasiewanie')
  await sowing.getByLabel('Zioło', { exact: true }).selectOption('illani')
  await sowing.getByRole('textbox', { name: 'Ile obszarów' }).fill('5')
  await hero.act('Zasiej', 'Zasiałeś 5 obszarów farmy ziołem illani.')
  await expect(hero.flash).toContainText(
    'Zdobyłeś 1 do umiejętności zielarstwo oraz 5 punktów doświadczenia.',
  )
  expect(await hero.row()).toMatchObject({ energy: 9, herbalism: 1.01, exp: 5 })
  await sowing.getByRole('textbox', { name: 'Ile obszarów' }).fill('3')
  await hero.act('Zasiej', 'Zasiałeś 3 obszary')
  expect(await fieldsOf(game, hero)).toMatchObject([{ herb: 'illani', amount: 8, age: 0 }])
  expect((await hero.resources()).illani_seeds).toBe(12)
  await expect(hero.section('Zbieranie ziół')).toContainText('jeszcze nie wyrosły')

  await sowing.getByRole('textbox', { name: 'Ile obszarów' }).fill('5')
  await hero.act('Zasiej', 'Nie masz tyle wolnych obszarów!')
  await sowing.getByRole('textbox', { name: 'Ile obszarów' }).fill('4')
  await hero.act('Zasiej', 'Zasiałeś 4 obszary')
  await expect(sowing).toContainText('Nie masz wolnych obszarów na farmie!')
})

test('zasiewanie: wyposażenie liczy się dla wszystkich upraw razem', async ({ game }) => {
  const hero = await game.play({ resources: { dynallca_seeds: 5, illanias_seeds: 5 } })
  await found(game, hero, { lands: 20, glasshouses: 5, irrigation: 3, creepers: 2 })
  await plant(game, hero, { herb: 'nutari', amount: 2, age: 3 })
  await hero.goto('/farma')
  const sowing = hero.section('Zasiewanie')
  const attempt = async (herb: string, amount: number, message: string) => {
    await sowing.getByLabel('Zioło', { exact: true }).selectOption(herb)
    await sowing.getByRole('textbox', { name: 'Ile obszarów' }).fill(String(amount))
    await hero.act('Zasiej', message)
  }
  // Nutari zajmuje dwa z trzech systemów nawadniających.
  await attempt('dynallca', 2, 'Nie masz odpowiedniego wyposażenia na farmie')
  await attempt('dynallca', 1, 'Zasiałeś 1 obszar farmy ziołem dynallca.')
  await attempt('illanias', 3, 'Nie masz odpowiedniego wyposażenia na farmie')
  await attempt('illanias', 2, 'Zasiałeś 2 obszary farmy ziołem illanias.')
  expect((await fieldsOf(game, hero)).map(({ herb, amount }) => [herb, amount])).toEqual([
    ['nutari', 2],
    ['dynallca', 1],
    ['illanias', 2],
  ])
})

test('zasiewania odmawia bez energii, nasion, życia i farmy', async ({ game }) => {
  const hero = await game.play({ energy: 0.1, resources: { illani_seeds: 1 } })
  await found(game, hero, { lands: 5 })
  await hero.goto('/farma')
  const sowing = hero.section('Zasiewanie')
  await sowing.getByLabel('Zioło', { exact: true }).selectOption('illani')
  await sowing.getByRole('textbox', { name: 'Ile obszarów' }).fill('2')
  await hero.act('Zasiej', 'Nie masz tyle energii!')
  await hero.set({ energy: 5 })
  await hero.act('Zasiej', 'Nie masz takiej ilości nasion!')
  await hero.set({ hp: 0 })
  await hero.act('Zasiej', 'Nie możesz zasiać ziół, ponieważ jesteś martwy!')
  expect(await fieldsOf(game, hero)).toHaveLength(0)
  await hero.set({ hp: 5 })
  await hero.goto('/farma')
  await sowing.getByLabel('Zioło', { exact: true }).selectOption('illani')
  await sowing.getByRole('textbox', { name: 'Ile obszarów' }).fill('1')
  await game.db.delete(game.schema.farms).where(eq(game.schema.farms.playerId, hero.id))
  await hero.act('Zasiej', 'Nie masz farmy, aby siać zioła.')
})

test('zbiory zależą od wieku, umiejętności, szczęścia i dnia urodzaju', async ({ game }) => {
  const hero = await game.play({ level: 2, energy: 10 })
  await found(game, hero, { lands: 30 })
  await plant(game, hero, { richFields: 4 })
  await plant(game, hero, { herb: 'nutari', amount: 5, age: 3 })
  await hero.goto('/farma')
  const ripe = cropRow(hero, /^Illani/)
  await expect(ripe).toContainText('100%')
  await ripe.getByRole('textbox', { name: 'Z ilu obszarów' }).fill('6')
  // 10 × 6 × (1 + 0,51/400) = 60 ziół, +10% szczęścia, a cztery bujne pola dają drugie tyle.
  await hero.roll(10)
  await hero.act('Zbieraj', 'Zebrałeś 110 sztuk illani z farmy.', { within: ripe })
  await expect(hero.flash).toContainText(
    'Zdobyłeś 1,2 do umiejętności zielarstwo oraz 2 punkty doświadczenia.',
  )
  expect(await hero.row()).toMatchObject({ energy: 8.8, herbalism: 1.21, exp: 2 })
  expect((await fieldsOf(game, hero))[0]).toMatchObject({ amount: 4, richFields: 0 })

  await hero.roll(-15)
  await hero.act('Zbieraj', 'Zebrałeś 34 sztuki illani z farmy.', { within: ripe })
  await expect(ripe).toHaveCount(0)
  expect((await hero.resources()).illani).toBe(144)

  // Młode zioła dają plon, ale niczego nie uczą.
  const skill = (await hero.row()).herbalism
  await hero.roll(0)
  await hero.act('Zbieraj', 'Zebrałeś 2 sztuki nutari z farmy. Zdobyłeś 0 do umiejętności zielarstwo', {
    within: cropRow(hero, /^Nutari/),
  })
  expect((await hero.row()).herbalism).toBe(skill)
  expect(await fieldsOf(game, hero)).toHaveLength(0)
  await expect(hero.section('Zbieranie ziół')).toContainText('Nie hodujesz jakichkolwiek ziół!')
})

test('zbiorów odmawia przy błędnej liczbie obszarów, bez energii i życia', async ({ game }) => {
  const hero = await game.play({ energy: 1 })
  await found(game, hero, { lands: 30 })
  await plant(game, hero)
  await hero.goto('/farma')
  const crop = cropRow(hero, /^Illani/)
  await crop.getByRole('textbox', { name: 'Z ilu obszarów' }).fill('11')
  await hero.act('Zbieraj', 'Nie możesz zbierać ziół z większej ilości obszarów niż zasiałeś!', {
    within: crop,
  })
  await crop.getByRole('textbox', { name: 'Z ilu obszarów' }).fill('10')
  await hero.act('Zbieraj', 'Nie masz tyle energii!', { within: crop })
  await hero.set({ energy: 10, hp: 0 })
  await hero.act('Zbieraj', 'Nie możesz zbierać ziół, ponieważ jesteś martwy!', { within: crop })
  await game.db
    .update(game.schema.farmFields)
    .set({ age: 0 })
    .where(eq(game.schema.farmFields.playerId, hero.id))
  await hero.goto('/farma')
  await expect(crop).toContainText('jeszcze nie wyrosły')
  await expect(crop.getByRole('button')).toHaveCount(0)
})

test('nie da się zebrać ziół z nieaktualnej strony', async ({ game }) => {
  const hero = await game.play()
  await found(game, hero, { lands: 30 })
  await plant(game, hero)
  await hero.goto('/farma')
  const harvest = hero.page.getByRole('button', { name: 'Zbieraj', exact: true })
  await expect(harvest).toBeVisible()
  await hero.set({ location: 'ardulith' })
  await hero.act(harvest, 'Te zioła rosną na farmie w innym mieście.')

  await hero.set({ location: 'altara' })
  await hero.goto('/farma')
  await expect(harvest).toBeVisible()
  await game.db
    .update(game.schema.farmFields)
    .set({ age: 0 })
    .where(eq(game.schema.farmFields.playerId, hero.id))
  await hero.act(harvest, 'Te zioła jeszcze nie wyrosły!')

  await game.db
    .update(game.schema.farmFields)
    .set({ age: 5 })
    .where(eq(game.schema.farmFields.playerId, hero.id))
  await hero.goto('/farma')
  await expect(harvest).toBeVisible()
  await game.db.delete(game.schema.farmFields).where(eq(game.schema.farmFields.playerId, hero.id))
  await hero.act(harvest, 'Nie możesz zbierać cudzych ziół!')
})
