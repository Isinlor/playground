import { PLACES, STATS } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { lastLog } from '../support/cores.ts'
import { expect, type Game, type PlayerSetup, type Session, test } from '../support/fixtures.ts'
import { lockUp, offencesOf, ROGUE, sentenceOf } from '../support/rogue.ts'

/** Ofiara na poziomie 10: kradzież kieszonkowa kosztuje 4 energii, włamanie 6, wywiad 1,5, a zamach 6. */
const VICTIM = { level: 10, age: 10, gold: 1000, bank: 0 } as const satisfies PlayerSetup
const BLESSED = { blessing: 'agility', blessingValue: 5 } as const

const visit = (rogue: Session, victim: { id: number }) => rogue.goto(`/gracz/${victim.id}`)
const crimes = (rogue: Session) => rogue.section('Łotrzykowskie sztuczki')
const crimeRow = (rogue: Session, crime: string) =>
  crimes(rogue)
    .getByRole('row')
    .filter({ has: rogue.page.getByRole('cell', { name: crime, exact: true }) })
async function rowOf(game: Game, player: { id: number }) {
  const { players } = game.schema
  const [row] = await game.db.select().from(players).where(eq(players.id, player.id))
  return row!
}

const PICKPOCKET = 'Sięgnij do sakiewki'
const BURGLE = 'Włam się do skrytki'
const SPY = 'Szpieguj'
const KILL = 'Zabij'
const CRIMES = [
  { button: PICKPOCKET, crime: 'Kradzież kieszonkowa', harm: 'okradać', confirm: false },
  { button: BURGLE, crime: 'Kradzież z włamaniem', harm: 'okradać', confirm: false },
  { button: SPY, crime: 'Wywiad', harm: 'szpiegować', confirm: false },
  { button: KILL, crime: 'Skrytobójstwo', harm: 'zabijać', confirm: true },
] as const

test('kieszonkowiec zabiera część złota z sakiewki', async ({ game }) => {
  const victim = await game.createPlayer(VICTIM)
  const rogue = await game.play({ ...ROGUE, ...BLESSED, gold: 10 })
  await visit(rogue, victim)
  await expect(crimeRow(rogue, 'Kradzież kieszonkowa')).toContainText('4')
  // Trafiony rzut na szansę, a potem najwyższy możliwy łup: 4%.
  await rogue.roll(1, 4)
  await rogue.act(PICKPOCKET, 'to 40 sztuk złota')
  await expect(rogue.flash).toContainText(
    'Na kradzież zużyłeś energii: 4, otrzymałeś 100 PD, a umiejętność złodziejstwo wzrosła o 1,6.',
  )
  expect(await rogue.row()).toMatchObject({ gold: 50, energy: 96, exp: 100, robbery: 21.6, blessing: null })
  expect((await rowOf(game, victim)).gold).toBe(960)
  expect(await offencesOf(game, rogue, victim)).toEqual([['player_theft', 1]])
  const notice = await lastLog(game, victim)
  expect(notice).toContain('brakuje Ci sakiewki wraz z [b]40[/b] sztukami złota')
  expect(notice).not.toContain(rogue.name)
})

test('pusta sakiewka daje tylko trochę nauki', async ({ game }) => {
  const victim = await game.createPlayer({ ...VICTIM, gold: 0 })
  const rogue = await game.play({ ...ROGUE, gold: 10 })
  await visit(rogue, victim)
  await rogue.roll(1)
  await rogue.act(PICKPOCKET, 'okazało się, że była pusta')
  expect(await rogue.row()).toMatchObject({ gold: 10, exp: 20, robbery: 21.6 })
  expect(await lastLog(game, victim)).toContain('na co mu była pusta sakiewka')
})

test('schwytany kieszonkowiec trafia do lochów i poznaje cenę powtórek', async ({ game }) => {
  const victim = await game.createPlayer(VICTIM)
  const rogue = await game.play({ ...ROGUE, ...BLESSED })
  await visit(rogue, victim)
  await rogue.roll(100)
  await rogue.act(PICKPOCKET, 'I tak oto znalazłeś się w lochach!')
  await expect(rogue.page).toHaveURL(/\/lochy$/)
  await expect(rogue.section('Twój wyrok')).toContainText('Próba okradzenia mieszkańca Orodlinu')
  expect(await sentenceOf(game, rogue)).toMatchObject({
    duration: 2,
    bail: 60_000,
    canEscape: true,
    returnTo: 'altara',
  })
  // Porażka uczy niewiele, a błogosławieństwo czeka na lepszą okazję.
  expect(await rogue.row()).toMatchObject({
    location: 'jail',
    energy: 96,
    robbery: 20.02,
    exp: 0,
    blessing: 'agility',
  })
  expect((await rowOf(game, victim)).gold).toBe(1000)
  expect(await offencesOf(game, rogue, victim)).toEqual([['player_theft', 1]])
  expect(await lastLog(game, rogue)).toContain(
    'na 2 resety za próbę okradzenia gracza. Możesz wyjść z więzienia za kaucją: 60000.',
  )
  expect(await lastLog(game, victim)).toContain(`ktoś grzebie Ci przy sakiewce. To [player=${rogue.id}]`)
})

test('w pirackiej wiosce nikt nie ściga kieszonkowców, a w celi rządzi prawo pięści', async ({ game }) => {
  const victim = await game.createPlayer({ ...VICTIM, location: 'town3' })
  const rogue = await game.play({ ...ROGUE, location: 'town3' })
  await visit(rogue, victim)
  await rogue.roll(100)
  await rogue.act(PICKPOCKET, 'żaden strażnik nie zainteresował się tym faktem')
  expect(await rogue.row()).toMatchObject({ location: 'town3', energy: 96 })
  expect(await sentenceOf(game, rogue)).toBeUndefined()
  expect(await lastLog(game, victim)).toBe('')

  await lockUp(game, rogue)
  await lockUp(game, victim)
  await visit(rogue, victim)
  await rogue.roll(100)
  await rogue.act(PICKPOCKET, 'Próbowałeś okraść współwięźnia')
  expect(await rogue.row()).toMatchObject({ location: 'jail', hp: 0, robbery: 20.021 })
  // Wyrok się nie zmienia: straż nie wtrąca się w sprawy więźniów.
  expect(await sentenceOf(game, rogue)).toMatchObject({ duration: 4, bail: 1001 })
  expect(await lastLog(game, victim)).toContain('Twój współokator grzebie Ci przy sakiewce')

  await rogue.set({ hp: 10 })
  await visit(rogue, victim)
  await rogue.roll(1, 4)
  await rogue.act(PICKPOCKET, 'to 40 sztuk złota')
})

const SWORD = {
  name: 'Miecz <próbny>',
  type: 'weapon',
  power: 7,
  value: 5000,
  minLevel: 3,
  durability: 40,
  maxDurability: 40,
} as const
const ARROWS = {
  name: 'Strzały',
  type: 'arrows',
  power: 2,
  value: 10,
  durability: 35,
  maxDurability: 35,
} as const
const HEALING = { name: 'Mikstura życia', type: 'healing', effect: 'Leczy rany', power: 5 } as const

/** Rozstawienie rzutów: trafienie, wybór rodzaju łupu (kolejność z serwera), a potem sam łup. */
const LOOT_ORDER = [
  'astral',
  'equipment',
  'bank',
  'mithril',
  'bars',
  'ores',
  'herbs',
  'seeds',
  'woods',
  'potions',
]
const lootRolls = (kind: string, ...rest: number[]) => [1, LOOT_ORDER.indexOf(kind), ...rest]

test('włamywacz bez doświadczenia bierze to, na co trafi', async ({ game }) => {
  const { items, astralPieces } = game.schema
  const victim = await game.play({
    ...VICTIM,
    bank: 1000,
    resources: { mithril: 150, coal: 100, steel: 1, illani: 99, pine: 50, nutari_seeds: 10 },
  })
  await victim.giveItem(SWORD, { amount: 2, place: 'house', town: 'altara' })
  await victim.givePotion(HEALING, 3)
  await game.db.insert(astralPieces).values([
    { ownerId: victim.id, kind: 'M', tier: 1, piece: 2, amount: 2 },
    { ownerId: victim.id, kind: 'C', tier: 0, piece: 0, amount: 1 },
  ])
  const rogue = await game.play({ ...ROGUE, bank: 0, energy: 100 })
  const steal = async (rolls: number[], message: string) => {
    // Każda udana kradzież zaczyna się od czystego konta, więc nie wpływa na następną.
    await game.db.delete(game.schema.rogueOffences).where(eq(game.schema.rogueOffences.rogueId, rogue.id))
    await rogue.set({ robbery: 20, exp: 0, level: 20 })
    await visit(rogue, victim)
    await expect(crimes(rogue).getByLabel('Co ukraść')).toHaveCount(0)
    await rogue.roll(...rolls)
    await rogue.act(BURGLE, message)
  }
  // Przy złodziejstwie 20 z pełnych skrzyń znika od 1% do 2%.
  await steal(lootRolls('bank', 2), 'zabrałeś stamtąd 20 sztuk złota')
  await expect(rogue.flash).toContainText(
    'zużyłeś energii: 6, otrzymałeś 200 PD, a umiejętność złodziejstwo wzrosła o 3,2.',
  )
  expect(await rogue.row()).toMatchObject({ bank: 20, energy: 94, robbery: 23.2 })
  expect((await victim.row()).bank).toBe(980)
  expect(await lastLog(game, victim)).toContain('Zniknęło [b]20[/b] sztuk złota.')

  await steal(lootRolls('mithril', 0, 2), 'zabrałeś stamtąd 3 mithrilu')
  // Pierwsza skrzynia ze sztabkami jest pusta, w drugiej (stal) leży jedna sztuka.
  await steal(lootRolls('bars', 0, 4, 1), 'zabrałeś stamtąd 1 sztabek stali')
  await steal(lootRolls('ores', 0, 1), 'zabrałeś stamtąd 1 brył węgla')
  await steal(lootRolls('herbs', 0, 1), 'zabrałeś stamtąd 1 illani')
  await steal(lootRolls('seeds', 2, 1), 'zabrałeś stamtąd 1 nasion nutari')
  await steal(lootRolls('woods', 0, 1), 'zabrałeś stamtąd 1 drewna sosnowego')
  // Sam miał na początku 50 mithrilu i 50 drewna sosnowego.
  expect(await rogue.resources()).toMatchObject({
    mithril: 53,
    steel: 1,
    coal: 1,
    illani: 1,
    nutari_seeds: 1,
    pine: 51,
  })
  expect(await victim.resources()).toMatchObject({
    mithril: 147,
    steel: 0,
    coal: 99,
    illani: 98,
    nutari_seeds: 9,
    pine: 49,
  })
  // Trzy puste skrzynie z rudami: zostaje nauczka i złość.
  await steal(lootRolls('ores', 1, 2, 3), 'spoglądając na pustą skrzynkę!')
  expect(await rogue.row()).toMatchObject({ exp: 20, robbery: 23.2 })
  expect(await lastLog(game, victim)).toContain('zauważyłeś rozwalony zamek')

  await steal(lootRolls('potions', 0), 'Ukradłeś: Mikstura życia.')
  expect(await rogue.row()).toMatchObject({ robbery: 20.5, exp: 400 })
  await steal(lootRolls('equipment', 0), 'Ukradłeś: Miecz <próbny>.')
  const owned = async (player: { id: number }) =>
    (await game.db.select().from(items).where(eq(items.ownerId, player.id))).map((item) => [
      item.place,
      item.amount,
      item.value,
    ])
  expect(await owned(rogue)).toEqual([['backpack', 1, 1]])
  expect(await owned(victim)).toEqual([['house', 1, 5000]])

  await steal(lootRolls('astral', 50, 0), 'Ukradłeś kawałek mapy lub planu: Plan ognisty, fragment 3.')
  await steal(lootRolls('astral', 1, 0), 'Ukradłeś kompletny komponent: Ząb Glabrezu.')
  const astral = async (player: { id: number }) =>
    (await game.db.select().from(astralPieces).where(eq(astralPieces.ownerId, player.id)))
      .map(({ kind, amount }) => `${kind}${amount}`)
      .sort()
  expect(await astral(rogue)).toEqual(['C1', 'M1'])
  expect(await astral(victim)).toEqual(['M1'])
  expect(await offencesOf(game, rogue, victim)).toEqual([['player_theft', 1]])
})

test('w ogołoconej skrytce nie ma nawet czego się nauczyć', async ({ game }) => {
  const victim = await game.play(VICTIM)
  const rogue = await game.play(ROGUE)
  const empty = [
    ['astral', 'Nic tutaj nie ma!'],
    ['equipment', 'przedmiot rozpadł się na drobne kawałki'],
    ['potions', 'Nic tutaj nie ma!'],
  ] as const
  for (const [kind, message] of empty) {
    await visit(rogue, victim)
    await rogue.roll(...lootRolls(kind))
    await rogue.act(BURGLE, message)
    await expect(rogue.flash).toContainText('otrzymałeś 0 PD, a umiejętność złodziejstwo wzrosła o 0.')
    expect(await lastLog(game, victim)).toContain('na szczęście nic w niej nie miałeś')
  }
  expect(await rogue.row()).toMatchObject({ exp: 0, robbery: 20 })
})

test('mistrz włamywaczy sam wybiera łup, a strzały trafiają do jego kołczanów', async ({ game }) => {
  const victim = await game.play({ ...VICTIM, level: 1 })
  await victim.giveItem(ARROWS)
  const rogue = await game.play({ ...ROGUE, robbery: 60 })
  await rogue.giveItem({ ...ARROWS, value: 1, durability: 5 })
  await visit(rogue, victim)
  await crimes(rogue).getByLabel('Co ukraść').selectOption('Przedmiot z ekwipunku')
  await rogue.roll(1, 0)
  await rogue.act(BURGLE, 'Ukradłeś: Strzały.')
  const { items } = game.schema
  const quivers = await game.db.select().from(items).where(eq(items.ownerId, rogue.id))
  expect(quivers.map((quiver) => quiver.durability).sort()).toEqual([35, 5])

  await victim.set({ level: 2 })
  await rogue.act(BURGLE, 'Za słabo znasz się na złodziejskim fachu, by wybierać sobie łup.')
  await expect(crimes(rogue).getByLabel('Co ukraść')).toHaveCount(0)
})

test('schwytany włamywacz trafia do lochów', async ({ game }) => {
  const victim = await game.createPlayer(VICTIM)
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  await rogue.roll(100)
  await rogue.act(BURGLE, 'zauważyli Cię strażnicy')
  await expect(rogue.page).toHaveURL(/\/lochy$/)
  expect(await sentenceOf(game, rogue)).toMatchObject({
    verdict: 'Próba kradzieży z włamaniem',
    duration: 4,
    bail: 45_000,
  })
  expect(await rogue.row()).toMatchObject({ location: 'jail', energy: 94, robbery: 20.04 })
  expect(await lastLog(game, victim)).toContain('próbował okraść Twoją skrytkę')
})

// --- wywiad -------------------------------------------------------------------------
test('szpieg poznaje tym więcej, im bardziej góruje nad ofiarą', async ({ game }) => {
  const stats = Object.fromEntries(STATS.map((stat, i) => [stat, 11 + i]))
  const victim = await game.play({
    ...VICTIM,
    level: 1,
    ...stats,
    smithing: 7.5,
    gold: 1234,
    mapPieces: 3,
    resources: { coal: 77 },
  })
  await victim.giveItem(SWORD, { place: 'equipped' })
  await victim.giveItem({ ...SWORD, name: 'Topór', minLevel: 1 }, { amount: 3 })
  await victim.giveItem(
    { name: 'Wisior', type: 'ring', power: 0, value: 1, durability: 1, maxDurability: 1 },
    { place: 'house', town: 'altara' },
  )
  const rogue = await game.play({ ...ROGUE, ...BLESSED, espionage: 10 })
  const report = rogue.section('Raport szpiega')
  const spy = async (espionage: number, ...rolls: number[]) => {
    await rogue.set({ espionage, exp: 0, level: 20 })
    await game.db.delete(game.schema.rogueOffences).where(eq(game.schema.rogueOffences.rogueId, rogue.id))
    await visit(rogue, victim)
    await rogue.roll(1, ...rolls)
    await rogue.act(SPY, 'Twoje obserwacje nie poszły na marne!')
    await expect(report).toContainText(`Mieszkaniec: ${victim.name}`)
  }
  // Nowicjusz dowiaduje się jednej rzeczy z losowej dziedziny.
  await spy(10, 0, 5)
  await expect(report).toContainText('Wytrzymałość: 16')
  await expect(rogue.flash).toContainText(
    'Podczas szpiegowania zużyłeś energii: 1,05, otrzymałeś 5 PD, a umiejętność szpiegostwa wzrosła o 0,01.',
  )
  expect(await rogue.row()).toMatchObject({ energy: 98.95, espionage: 10.01, exp: 5, blessing: null })
  expect(await lastLog(game, rogue)).toContain('Wytrzymałość: 16')
  expect(await lastLog(game, victim)).toBe('')

  await spy(10, 3, 0)
  await expect(report).toContainText('Miecz <próbny> (atak +7')
  await expect(report).not.toContainText('Topór')

  const learnt = async (espionage: number, topic: string) => {
    await rogue.set({ espionage })
    await game.db.delete(game.schema.rogueOffences).where(eq(game.schema.rogueOffences.rogueId, rogue.id))
    await visit(rogue, victim)
    await crimes(rogue).getByLabel('Czego się dowiedzieć').selectOption(topic)
    await rogue.roll(1)
    await rogue.act(SPY, 'Twoje obserwacje nie poszły na marne!')
    // Pierwszy wiersz raportu to imię, a każdy kolejny jest jednym faktem.
    return (await lastLog(game, rogue)).split('\n').length - 1
  }
  expect(await learnt(25, 'Cechy')).toBe(2)
  expect(await learnt(40, 'Cechy')).toBe(3)
  expect(await learnt(51, 'Cechy')).toBe(6)
  await expect(report).toContainText('Siła: 11')
  expect(await learnt(51, 'Umiejętności')).toBe(16)
  await expect(report).toContainText('Kowalstwo: 7,5')
  expect(await learnt(51, 'Zasoby')).toBe(29)
  await expect(report).toContainText('Bryły węgla: 77')
  await expect(report).toContainText('Sztuki złota: 1 234')
  await expect(report).toContainText('Fragmenty map: 3')
  expect(await learnt(25, 'Ekwipunek')).toBe(1)
  expect(await learnt(40, 'Ekwipunek')).toBe(2)
  await expect(report).toContainText('× 3')
  expect(await learnt(51, 'Ekwipunek')).toBe(3)
  await expect(report).toContainText('Wisior')

  await victim.set({ level: 30 })
  await rogue.act(SPY, 'Za słabo znasz się na szpiegostwie, by wybierać, czego się dowiesz.')
})

test('przy pustym ekwipunku szpieg nie ma o czym pisać', async ({ game }) => {
  const victim = await game.createPlayer(VICTIM)
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  await rogue.roll(1, 3)
  await rogue.act(SPY, 'Twoje obserwacje nie poszły na marne!')
  await expect(rogue.section('Raport szpiega')).toContainText('Brak przedmiotów w ekwipunku')
})

test('schwytany szpieg trafia do lochów, a trzy próby na reset to granica', async ({ game }) => {
  const victim = await game.createPlayer(VICTIM)
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  await rogue.roll(100)
  await rogue.act(SPY, 'niestety wylądowałeś w lochach!')
  await expect(rogue.page).toHaveURL(/\/lochy$/)
  expect(await sentenceOf(game, rogue)).toMatchObject({ verdict: 'Szpiegostwo', duration: 2, bail: 15_000 })
  expect(await rogue.row()).toMatchObject({ espionage: 20.01, energy: 98.5, exp: 0 })
  expect(await lastLog(game, victim)).toContain('stara się dowiedzieć rzeczy, których nie powinien wiedzieć')

  await visit(rogue, victim)
  await expect(crimeRow(rogue, 'Wywiad')).toContainText('Nie możesz szpiegować, kiedy siedzisz za kratkami!')
  await rogue.set({ location: 'altara' })
  for (let attempt = 2; attempt <= 3; attempt++) {
    await visit(rogue, victim)
    await rogue.roll(1, 0, 0)
    await rogue.act(SPY, 'Twoje obserwacje nie poszły na marne!')
  }
  expect(await offencesOf(game, rogue, victim)).toEqual([['player_espionage', 3]])
  await expect(crimeRow(rogue, 'Wywiad')).toContainText('więcej niż 3 razy na reset')
})

// --- skrytobójstwo ------------------------------------------------------------------
test('ofiary zamachu nie wskrzesi żaden uzdrowiciel', async ({ game }) => {
  const victim = await game.play({
    ...VICTIM,
    level: 20,
    hp: 50,
    maxHp: 50,
    speed: 30,
    smithing: 9,
    dodge: 3,
    gender: 'female',
  })
  const rogue = await game.play({ ...ROGUE, ...BLESSED })
  await visit(rogue, victim)
  // Trafienie, piąta cecha (szybkość) i pech, przez który ofiara traci też najlepszą umiejętność.
  await rogue.roll(1, STATS.indexOf('speed'), 2)
  await rogue.act(KILL, 'zwinnym ruchem podciąłeś ofierze gardło', { confirm: true })
  await expect(rogue.flash).toContainText('straciła 1 szybkości oraz 0,2 umiejętności „Kowalstwo”.')
  await expect(rogue.flash).toContainText('Na skrytobójstwo zużyłeś energii: 11 i otrzymałeś 2 000 PD.')
  expect(await rogue.row()).toMatchObject({ energy: 89, blessing: null })
  expect(await victim.row()).toMatchObject({ hp: 0, speed: 29, smithing: 8.8, dodge: 3 })
  const notice = await lastLog(game, victim)
  expect(notice).toContain('Straciłeś 1 szybkości oraz 0,2 umiejętności „Kowalstwo”.')
  expect(notice).not.toContain(rogue.name)
  await expect(crimeRow(rogue, 'Skrytobójstwo')).toContainText('Nie możesz zabić martwego!')

  await victim.set({ gold: 100_000 })
  await victim.goto(PLACES.hospital.path)
  await victim.act('Wskrześ mnie', 'Dokonano na tobie udanego zamachu')
  expect(await victim.row()).toMatchObject({ hp: 0, gold: 100_000 })
})

test('cechy ofiary nie spadają poniżej minimum', async ({ game }) => {
  const victim = await game.play({ ...VICTIM, level: 20, strength: 3.5, agility: 2 })
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  await rogue.roll(1, STATS.indexOf('strength'), 5)
  await rogue.act(KILL, 'stracił 0,5 siły.', { confirm: true })
  expect(await victim.row()).toMatchObject({ strength: 3 })
  await game.db.delete(game.schema.rogueOffences).where(eq(game.schema.rogueOffences.rogueId, rogue.id))
  await victim.set({ hp: 5 })
  await visit(rogue, victim)
  await rogue.roll(1, STATS.indexOf('agility'), 5)
  await rogue.act(KILL, 'stracił 0 zręczności.', { confirm: true })
  expect(await victim.row()).toMatchObject({ agility: 2, hp: 0 })
})

test('schwytany skrytobójca trafia do lochów', async ({ game }) => {
  const victim = await game.createPlayer({ ...VICTIM, level: 11 })
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  await rogue.roll(100)
  await rogue.act(KILL, 'I tak oto znalazłeś się w lochach!', { confirm: true })
  await expect(rogue.page).toHaveURL(/\/lochy$/)
  expect(await sentenceOf(game, rogue)).toMatchObject({
    verdict: 'Próba skrytobójstwa',
    duration: 4,
    bail: 11_000_000,
  })
  expect(await rogue.row()).toMatchObject({ energy: 93.5, exp: 0 })
  expect((await rowOf(game, victim)).hp).toBeGreaterThan(0)
  expect(await offencesOf(game, rogue, victim)).toEqual([])
  expect(await lastLog(game, victim)).toContain('próbuje wbić Ci nóż w plecy')
})

test('ofiary pochłoniętej walką nie da się zajść od tyłu', async ({ game }) => {
  const victim = await game.play({ ...VICTIM, level: 11 })
  const { encounters } = game.schema
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  await game.db.insert(encounters).values({
    playerId: victim.id,
    kind: 'fight',
    path: '/walka',
    state: { result: null, activeAt: new Date().toISOString() },
  })
  await rogue.act(KILL, 'właśnie walczy z potworem', { confirm: true })
  expect((await rogue.row()).energy).toBe(100)
})

// --- odmowy -------------------------------------------------------------------------
const HEALTHY = {
  rogue: { hp: 15, energy: 100, immune: false, location: 'altara', class: 'rogue' },
  victim: { hp: 15, age: 10, frozenDays: 0, location: 'altara', asleep: false, level: 12 },
} as const satisfies { rogue: PlayerSetup; victim: PlayerSetup }
interface Obstacle {
  rogue?: PlayerSetup
  victim?: PlayerSetup
  refusal: string
}
/** Przeszkody, które stoją na drodze każdemu przestępstwu. */
const common = (harm: string): Obstacle[] => [
  { rogue: { hp: 0 }, refusal: 'Nie możesz wykonać tej czynności, jesteś martwy!' },
  { rogue: { immune: true }, refusal: 'Nie możesz wykonać tej czynności, posiadasz immunitet!' },
  { rogue: { energy: 1.5 }, refusal: 'Jesteś zbyt zmęczony, odpocznij!' },
  {
    victim: { frozenDays: 2 },
    refusal: `Nie możesz ${harm} tego gracza, ponieważ jego konto jest zablokowane.`,
  },
  { victim: { age: 3 }, refusal: `Nie możesz ${harm} mieszkańców młodszych niż 4 dni.` },
]
const OWN: Record<(typeof CRIMES)[number]['button'], Obstacle[]> = {
  [PICKPOCKET]: [
    {
      victim: { location: 'ardulith' },
      refusal: 'Nie możesz okradać gracza, który nie jest w tej samej lokacji co Ty!',
    },
  ],
  [BURGLE]: [{ rogue: { location: 'forest' }, refusal: 'Do cudzej skrytki włamiesz się tylko w mieście.' }],
  [SPY]: [],
  [KILL]: [
    { victim: { location: 'ardulith' }, refusal: 'nie jest w tej samej lokacji co Ty' },
    { victim: { asleep: true }, refusal: 'Nie możesz zabić gracza, który śpi' },
    { victim: { hp: 0 }, refusal: 'Nie możesz zabić martwego!' },
    { victim: { level: 10 }, refusal: 'Nie możesz zabijać niedoświadczonych mieszkańców.' },
  ],
}

for (const { button, crime, harm, confirm } of CRIMES) {
  test(`${crime}: nie każdego i nie zawsze wolno skrzywdzić`, async ({ game }) => {
    const victim = await game.play({ ...VICTIM, ...HEALTHY.victim })
    const rogue = await game.play({ ...ROGUE, ...HEALTHY.rogue })
    const offer = crimes(rogue).getByRole('button', { name: button })
    for (const obstacle of [...common(harm), ...OWN[button]]) {
      await visit(rogue, victim)
      await expect(offer).toBeVisible()
      // Okoliczności zmieniają się już po otwarciu strony, więc odmawia sama akcja, a zaraz potem także strona.
      if (obstacle.rogue) await rogue.set(obstacle.rogue)
      if (obstacle.victim) await victim.set(obstacle.victim)
      await rogue.act(button, obstacle.refusal, { confirm })
      await expect(crimeRow(rogue, crime)).toContainText(obstacle.refusal)
      await expect(offer).toHaveCount(0)
      await rogue.set(HEALTHY.rogue)
      await victim.set(HEALTHY.victim)
    }

    const { tribes, tribeMembers } = game.schema
    await visit(rogue, victim)
    await expect(offer).toBeVisible()
    const [tribe] = await game.db
      .insert(tribes)
      .values({ name: `Klan ${victim.name}`, tag: '', ownerId: victim.id })
      .returning()
    await game.db
      .insert(tribeMembers)
      .values([rogue, victim].map(({ id }) => ({ playerId: id, tribeId: tribe!.id, active: true })))
    await rogue.act(button, `Nie możesz ${harm} członków swojego klanu!`, { confirm })
    await expect(crimeRow(rogue, crime)).toContainText('członków swojego klanu')
    await game.db.delete(tribeMembers).where(eq(tribeMembers.tribeId, tribe!.id))

    await visit(rogue, victim)
    await expect(offer).toBeVisible()
    await rogue.set({ class: 'mage' })
    await rogue.act(button, 'Tylko łotrzyk potrafi takie rzeczy.', { confirm })
    await expect(crimes(rogue)).toHaveCount(0)
    // Żadna odmowa nie kosztowała ani energii, ani wolności.
    expect(await rogue.row()).toMatchObject({ energy: 100, location: 'altara' })
    expect(await offencesOf(game, rogue, victim)).toEqual([])
  })
}

test('na samego siebie nie da się napaść', async ({ game }) => {
  const victim = await game.createPlayer({ ...VICTIM, level: 11 })
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  // Strona nie pokazuje łotrzykowi jego własnych kieszeni, więc podmieniamy numer w drodze na serwer.
  await rogue.page.route(/trpc\/rogue\./, async (route) => {
    const body = route.request().postData()
    if (!body) return route.continue()
    await route.continue({ postData: body.replaceAll(`"playerId":${victim.id}`, `"playerId":${rogue.id}`) })
  })
  await rogue.act(PICKPOCKET, 'To Twoja druga ręka złapała Cię za pierwszą!')
  await rogue.act(BURGLE, 'nie włamywać się do własnej skrytki')
  await rogue.act(SPY, 'przez parę godzin wpatrywałeś się w lustro!')
  await rogue.act(KILL, 'jesteś skrytobójcą, nie samobójcą!', { confirm: true })
  expect((await rogue.row()).energy).toBe(100)
})

test('uczciwi mieszkańcy nie widzą łotrzykowskich sztuczek', async ({ game }) => {
  const victim = await game.createPlayer(VICTIM)
  const warrior = await game.play({ class: 'warrior' })
  await visit(warrior, victim)
  await expect(warrior.section('Opcje')).toBeVisible()
  await expect(crimes(warrior)).toHaveCount(0)
})
