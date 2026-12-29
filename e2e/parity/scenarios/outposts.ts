import type { OutpostBonus, OutpostImprovement, Resource } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { companion, journal, place, together, watch } from '../company.ts'
import { reset } from '../events.ts'
import { type LegacyPlayer, legacyRows } from '../legacy.ts'
import { type ModernPlayer, modernDb, schema } from '../modern.ts'
import { clearOutpost, type OutpostState, putCore, putOutpost, type Twin, takeOutpost } from '../outpost.ts'
import { type Pair, type Scenario, scenario } from '../scenario.ts'
import { tribeOf } from '../tribe.ts'

/** Strażnice: `outposts.php`, `class/outpost.php` i ich część resetów. */

const own =
  (state: Partial<OutpostState> = {}) =>
  (pair: Pair) =>
    putOutpost(pair, state)
const mine = (pair: Pair) => takeOutpost('moja', pair)
const act = (path: string, input?: unknown) => (player: ModernPlayer) => player.act(`outposts.${path}`, input)
const post = (view: string, form: Record<string, string | number>) => (player: LegacyPlayer) =>
  player.open(`outposts.php?view=${view}`, form)

// --- kupno, skarbiec, premie -------------------------------------------------------------------------

const buying: Pick<Scenario, 'before' | 'legacy' | 'modern' | 'extra'> = {
  before: clearOutpost,
  legacy: (player) => player.open('outposts.php', { x: 1 }),
  modern: act('buy'),
  extra: mine,
}
for (const characterClass of ['warrior', 'barbarian', 'rogue', 'mage', 'artisan'] as const) {
  scenario({
    name: `strażnica: kupno, ${characterClass}`,
    state: { player: { class: characterClass, gold: 500 } },
    ...buying,
  })
}
scenario({
  name: 'strażnica: kupno, brakuje sztuki złota',
  state: { player: { gold: 499 } },
  refused: true,
  ...buying,
})
scenario({ name: 'strażnica: kupno drugiej', state: {}, refused: true, ...buying, before: own() })
scenario({
  name: 'strażnica: kupno poza miastem',
  state: { player: { location: 'forest' } },
  refused: true,
  ...buying,
})

for (const [label, gold, amount] of [
  ['część', 500, 201],
  ['więcej, niż jest w skarbcu', 500, 900],
  ['jedna sztuka', 500, 1],
  ['pusty skarbiec', 0, 10],
] as const) {
  scenario({
    name: `strażnica: wypłata, ${label}`,
    state: {},
    before: own({ gold }),
    legacy: post('gold', { zeton: amount }),
    modern: act('withdraw', { amount }),
    extra: mine,
    refused: gold === 0,
  })
}
for (const [label, gold, amount] of [
  ['część', 1000, 300],
  ['więcej, niż jest w sakiewce', 1000, 5000],
  ['pusta sakiewka', 0, 10],
] as const) {
  scenario({
    name: `strażnica: wpłata, ${label}`,
    state: { player: { gold } },
    before: own({ gold: 100 }),
    legacy: post('gold', { sztuki: amount }),
    modern: act('deposit', { amount }),
    extra: mine,
    refused: gold === 0,
  })
}

const BONUS_COLUMN: Record<OutpostBonus, string> = {
  attack: 'battack',
  defence: 'bdefense',
  tax: 'btax',
  losses: 'blost',
  upkeep: 'bcost',
}
for (const [label, bonus, by, leadership, state, refused] of [
  ['atak ponad pięćdziesiąt', 'attack', 10, 60, { attackBonus: 45 }, false],
  ['obrona', 'defence', 3, 10, { defenceBonus: 2, attackBonus: 3 }, false],
  ['cały zapas co do punktu', 'tax', 7, 7.99, { taxBonus: 5 }, false],
  ['o punkt za dużo', 'tax', 8, 7.99, { taxBonus: 5 }, true],
  ['nadmiar przycięty do pięćdziesięciu', 'losses', 9, 60, { lossesBonus: 45 }, false],
  ['już pięćdziesiąt', 'upkeep', 1, 90, { upkeepBonus: 50 }, true],
  ['przycięcie nie obniża wymagań', 'upkeep', 20, 50, { upkeepBonus: 40 }, true],
] as const) {
  scenario({
    name: `strażnica: premia, ${label}`,
    state: { player: { leadership } },
    before: own(state),
    legacy: (player) => player.open(`outposts.php?view=my&type=${BONUS_COLUMN[bonus]}&bonus=${by}`),
    modern: act('addBonus', { bonus, by }),
    extra: mine,
    refused,
  })
}

// --- podatki -----------------------------------------------------------------------------------------

for (const [label, times, state, trials] of [
  ['raz, mała strażnica', 1, { turns: 3, warriors: 10, archers: 7 }, 300],
  ['trzy razy z premią', 3, { size: 12, turns: 8.4, warriors: 100, archers: 33, taxBonus: 17 }, 300],
  ['więcej razy, niż jest punktów, z ułamkiem', 9, { size: 60, turns: 3.57, warriors: 41 }, 300],
  ['równo jeden punkt', 5, { turns: 1, archers: 3 }, 300],
] as const) {
  scenario({
    name: `strażnica: podatki, ${label}`,
    state: { player: { leadership: 4.37 } },
    trials,
    before: own(state),
    legacy: post('taxes', { amount: times }),
    modern: act('collectTaxes', { times }),
    extra: mine,
  })
}
for (const [label, state] of [
  ['bez pełnego punktu', { turns: 0.99, warriors: 10 }],
  ['bez żołnierzy', { turns: 3, catapults: 5, barricades: 5 }],
] as const) {
  scenario({
    name: `strażnica: podatki, ${label}`,
    state: {},
    before: own(state),
    legacy: post('taxes', { amount: 1 }),
    modern: act('collectTaxes', { times: 1 }),
    extra: mine,
    refused: true,
  })
}

// --- komnata zbrojeń ---------------------------------------------------------------------------------

const PLENTY: Partial<Record<Resource, number>> = {
  mithril: 500,
  pine: 5000,
  meteor: 500,
  crystal: 5000,
  adamantium: 5000,
}
const improve = (
  label: string,
  kind: OutpostImprovement,
  by: number,
  state: Partial<OutpostState>,
  options: { resources?: Partial<Record<Resource, number>>; refused?: boolean } = {},
) =>
  scenario({
    name: `strażnica: rozbudowa, ${label}`,
    state: { resources: options.resources ?? PLENTY },
    before: own(state),
    legacy: post('shop', { [kind === 'size' ? 'level' : kind]: by }),
    modern: act('improve', { kind, by }),
    extra: mine,
    refused: !!options.refused,
  })
improve('z pierwszego poziomu', 'size', 1, { size: 1, gold: 10_000 })
improve('o siedem poziomów', 'size', 7, { size: 14, gold: 100_000 })
improve('koszt co do sztuki', 'size', 2, { size: 3, gold: 2750 }, { resources: { mithril: 20, pine: 7 } })
improve('brakuje złota', 'size', 2, { size: 3, gold: 2749 }, { refused: true })
improve(
  'brakuje sosny',
  'size',
  2,
  { size: 3, gold: 2750 },
  { resources: { mithril: 20, pine: 6 }, refused: true },
)
improve(
  'brakuje mithrilu',
  'size',
  2,
  { size: 3, gold: 2750 },
  { resources: { mithril: 19, pine: 7 }, refused: true },
)
improve('legowiska', 'lairs', 2, { size: 47, gold: 10_000, lairs: 1, barracks: 1 })
improve('legowisk więcej niż miejsc', 'lairs', 9, { size: 47, gold: 10_000, lairs: 1, barracks: 1 })
improve('kwatery', 'barracks', 3, { size: 47, gold: 10_000, barracks: 1 })
improve('brak miejsca na kwatery', 'barracks', 1, { size: 29, gold: 10_000, lairs: 2 }, { refused: true })
improve(
  'brakuje kryształów',
  'lairs',
  2,
  { size: 47, gold: 10_000 },
  { resources: { meteor: 3, crystal: 14 }, refused: true },
)
improve(
  'brakuje meteoru',
  'barracks',
  2,
  { size: 47, gold: 10_000 },
  { resources: { meteor: 2, adamantium: 500 }, refused: true },
)

const order = (warriors: number, archers: number, barricades: number, catapults: number) => ({
  warriors,
  archers,
  barricades,
  catapults,
})
for (const [label, wanted, state, refused] of [
  ['wszystkiego po trochu', order(5, 4, 3, 2), { size: 1, gold: 5000 }, false],
  ['więcej niż miejsc', order(15, 15, 8, 8), { size: 1, gold: 5000 }, false],
  ['tyle, na ile starcza złota', order(3, 3, 3, 3), { size: 5, gold: 170 }, false],
  ['obok stojących wojsk', order(30, 5, 30, 5), { size: 2, gold: 9000, archers: 12, barricades: 15 }, false],
  ['nadmiar machin wraca do kupca', order(1, 0, 0, 4), { size: 2, gold: 100, barricades: 28 }, false],
  ['bez złota', order(5, 5, 5, 5), { size: 1, gold: 24 }, true],
  ['bez miejsca', order(5, 5, 5, 5), { size: 1, gold: 900, warriors: 20, catapults: 10 }, true],
] as const) {
  scenario({
    name: `strażnica: najem, ${label}`,
    state: {},
    before: own(state),
    legacy: post('shop', { buy: 1, ...wanted }),
    modern: act('hire', wanted),
    extra: mine,
    refused,
  })
}

// --- bestie i weterani -------------------------------------------------------------------------------

const chosen = new WeakMap<Pair, Twin>()
/** Zapamiętuje, o co chodzi w próbie: którego chowańca, bestię albo weterana. */
const choose = async (pair: Pair, twin: Twin | Promise<Twin>) => {
  chosen.set(pair, await twin)
}
const choice = (pair: Pair) => chosen.get(pair)!

const addBeast: Pick<Scenario, 'legacy' | 'modern' | 'extra'> = {
  legacy: (player, pair) => player.open(`outposts.php?view=beasts&add=${choice(pair).legacy}`),
  modern: (player, pair) => player.act('outposts.addBeast', { coreId: choice(pair).modern }),
  extra: mine,
}
const FAMILIAR = { species: 7, name: 'Burek', attack: 91.5, defence: 154.25, speed: 251 }
for (const [label, state, core, refused] of [
  ['wolne legowisko', { gold: 700, lairs: 1, size: 10 }, FAMILIAR, false],
  ['ranny chowaniec', { gold: 700, lairs: 1, size: 10 }, { ...FAMILIAR, hp: 0 }, false],
  ['brakuje sztuki złota', { gold: 699, lairs: 1, size: 10 }, FAMILIAR, true],
  ['bez legowiska', { gold: 700, size: 10 }, FAMILIAR, true],
  ['chowaniec na sprzedaż', { gold: 700, lairs: 1, size: 10 }, { ...FAMILIAR, onSale: true }, true],
] as const) {
  scenario({
    name: `strażnica: nowa bestia, ${label}`,
    state: {},
    before: async (pair) => {
      await putOutpost(pair, state)
      await choose(pair, putCore(pair, core))
    },
    ...addBeast,
    refused,
  })
}
scenario({
  name: 'strażnica: nowa bestia, cudzy chowaniec',
  state: {},
  before: async (pair) => {
    const other = await companion(pair)
    await clearOutpost(other)
    await putOutpost(pair, { gold: 5000, lairs: 1, size: 10 })
    await choose(pair, putCore(other, FAMILIAR))
  },
  ...addBeast,
  refused: true,
})
const BEAST = { name: 'Burek', attack: 47, defence: 63, morale: 21 }
/** Bestia, która poległa albo została w ruinach: PHP trzyma ją w bazie, ale żadna strona już jej nie pokaże. */
const LOST_BEASTS = Object.fromEntries(
  ['sztuk', 'attack', 'defence', 'speed', 'hp', 'maxHp', 'age'].flatMap((feature) =>
    ['', 'wróg: '].map((whose) => [
      `${whose}chowaniec 1 male outpost ${feature}`,
      'nowa gra kasuje przepadłego chowańca',
    ]),
  ),
)
scenario({
  name: 'strażnica: odesłanie bestii',
  state: {},
  before: async (pair) => {
    const { beasts } = await putOutpost(pair, {
      lairs: 2,
      size: 20,
      beasts: [BEAST, { ...BEAST, name: 'Azor' }],
    })
    await choose(pair, beasts[0]!)
  },
  legacy: (player, pair) => player.open(`outposts.php?view=beasts&delete=${choice(pair).legacy}`),
  modern: (player, pair) => player.act('outposts.removeBeast', { beastId: choice(pair).modern }),
  extra: mine,
})

const GEAR = [
  { name: 'Miecz próbny', type: 'weapon', power: 15 },
  { name: 'Łuk próbny', type: 'bow', power: 40, speedBonus: 9 },
  { name: 'Zbroja próbna', type: 'armor', power: 20, amount: 2 },
  { name: 'Tarcza próbna', type: 'shield', power: 7 },
  { name: 'Hełm próbny', type: 'helmet', power: 5 },
  { name: 'Nagolenniki próbne', type: 'legs', power: 1 },
  { name: 'Pierścień próbny', type: 'ring', power: 12, amount: 2 },
] as const
const SLOT_KEY = {
  weapon: 'W',
  bow: 'B',
  armor: 'A',
  shield: 'S',
  helmet: 'H',
  legs: 'L',
  ring1: 'I1',
  ring2: 'I2',
} as const
type Slot = keyof typeof SLOT_KEY
const KEEP = 2_147_483_647
/** Numery przedmiotów gracza w starej i nowej grze, wybrane do kolejnych miejsc; `null` zdejmuje element. */
type Outfit = Partial<Record<Slot, string | null>>
async function legacyOutfit(player: LegacyPlayer, outfit: Outfit, rest: number) {
  const rows = await legacyRows<{ id: number; name: string }>(
    `SELECT id, name FROM equipment WHERE owner=${player.id} AND status='U'`,
  )
  return Object.fromEntries(
    Object.entries(SLOT_KEY).map(([slot, key]) => {
      const name = outfit[slot as Slot]
      if (name === undefined) return [key, rest]
      return [key, name === null ? 0 : rows.find((row) => row.name === name)!.id]
    }),
  )
}
async function modernOutfit(player: ModernPlayer, outfit: Outfit) {
  const rows = await modernDb.select().from(schema.items).where(eq(schema.items.ownerId, player.id))
  return Object.fromEntries(
    Object.entries(outfit).map(([slot, name]) => [
      slot,
      name === null ? null : rows.find((row) => row.name === name)!.id,
    ]),
  )
}
const FULL_OUTFIT: Outfit = {
  weapon: 'Miecz próbny',
  bow: 'Łuk próbny',
  armor: 'Zbroja próbna',
  shield: 'Tarcza próbna',
  helmet: 'Hełm próbny',
  legs: 'Nagolenniki próbne',
  ring1: 'Pierścień próbny',
  ring2: 'Pierścień próbny',
}
for (const [label, outfit, state, refused] of [
  ['w pełnym rynsztunku', FULL_OUTFIT, { gold: 1000, barracks: 1, size: 10 }, false],
  ['z gołymi rękami', {}, { gold: 1500, barracks: 1, size: 10 }, false],
  ['brakuje sztuki złota', FULL_OUTFIT, { gold: 999, barracks: 1, size: 10 }, true],
  ['bez kwatery', FULL_OUTFIT, { gold: 1000, size: 10 }, true],
] as const) {
  scenario({
    name: `strażnica: nowy weteran, ${label}`,
    state: { items: [...GEAR] },
    before: own(state),
    legacy: async (player) =>
      player.open('outposts.php?view=veterans', {
        vid: 0,
        name: 'Gryzoń',
        ...(await legacyOutfit(player, outfit, 0)),
      }),
    modern: async (player) =>
      player.act('outposts.addVeteran', { name: 'Gryzoń', gear: await modernOutfit(player, outfit) }),
    extra: mine,
    refused,
  })
}
for (const [label, outfit] of [
  ['nowe imię', {}],
  ['wymiana broni i zdjęcie zbroi', { weapon: 'Miecz próbny', armor: null }],
  ['pierścień na wolny palec', { ring2: 'Pierścień próbny' }],
] as [string, Outfit][]) {
  scenario({
    name: `strażnica: przezbrojenie weterana, ${label}`,
    state: { items: [...GEAR] },
    before: async (pair) => {
      const { veterans } = await putOutpost(pair, {
        barracks: 1,
        size: 10,
        veterans: [{ name: 'Gryzoń', gear: { weapon: 4, armor: 6, ring1: 3 } }],
      })
      await choose(pair, veterans[0]!)
    },
    legacy: async (player, pair) =>
      player.open('outposts.php?view=veterans', {
        vid: choice(pair).legacy,
        name: 'Ząbek',
        ...(await legacyOutfit(player, outfit, KEEP)),
      }),
    modern: async (player, pair) =>
      player.act('outposts.editVeteran', {
        veteranId: choice(pair).modern,
        name: 'Ząbek',
        gear: await modernOutfit(player, outfit),
      }),
    extra: mine,
  })
}

// --- wyprawy -----------------------------------------------------------------------------------------

const enemy = (pair: Pair) => companion(pair)
const siege = (
  label: string,
  my: Partial<OutpostState>,
  theirs: Partial<OutpostState>,
  options: Partial<Scenario> & {
    times?: number
    around?: (pair: Pair, enemy: Pair) => Promise<unknown>
  } = {},
) => {
  const { times = 1, around, ...rest } = options
  scenario({
    name: `strażnica: wyprawa, ${label}`,
    state: { player: { leadership: 5 } },
    trials: rest.refused ? 1 : 300,
    before: async (pair) => {
      const other = await enemy(pair)
      await place(other, { player: { leadership: 3 } })
      await tribeOf(pair).remove([{ pair }, { pair: other }])
      await putOutpost(pair, my)
      await putOutpost(other, theirs)
      await around?.(pair, other)
    },
    legacy: async (player, pair) =>
      player.open(`outposts.php?view=battle&oid=${(await enemy(pair)).legacy.id}&amount=${times}`),
    modern: async (player, pair) =>
      player.act('outposts.attack', { ownerId: (await enemy(pair)).modern.id, times }),
    extra: async (pair) => {
      const other = await enemy(pair)
      return together(mine(pair), takeOutpost('wroga', other), watch('wróg', other), journal('wróg', other))
    },
    ...rest,
  })
}
const LEGION = { size: 10, gold: 1000, turns: 5, warriors: 120, archers: 40, catapults: 30 }
siege('pewna wygrana', LEGION, { size: 8, gold: 2345, archers: 60, barricades: 20, warriors: 20 })
siege('pewna przegrana', LEGION, { size: 30, gold: 2345, archers: 460, barricades: 220, catapults: 11 })
siege('równe siły, trzy razy', LEGION, { size: 11, gold: 5000, archers: 120, barricades: 45 }, { times: 3 })
siege(
  'morale, zmęczenie i premie',
  { ...LEGION, morale: 31.5, fatigue: 30, attackBonus: 12, lossesBonus: 40 },
  {
    size: 9,
    gold: 777,
    morale: -40.2,
    fatigue: 50,
    archers: 150,
    barricades: 9,
    defenceBonus: 8,
    lossesBonus: 25,
  },
  { times: 2 },
)
const HERO = { weapon: 20, armor: 30, ring1: 5 }
siege(
  'bestie i weterani po obu stronach',
  {
    ...LEGION,
    lairs: 2,
    beasts: [
      { name: 'Burek', attack: 90, defence: 80, morale: 90 },
      { name: 'Azor', attack: 60, defence: 20, morale: 60 },
    ],
    barracks: 1,
    veterans: [{ name: 'Gryzoń', gear: HERO }],
  },
  {
    size: 10,
    gold: 100,
    archers: 130,
    barricades: 40,
    lairs: 1,
    beasts: [{ name: 'Reksio', attack: 40, defence: 90, morale: 45 }],
    barracks: 1,
    veterans: [{ name: 'Ząbek', gear: HERO }],
  },
  { times: 3, accepted: LOST_BEASTS },
)
siege(
  'zmęczenie przerywa wyprawę',
  { ...LEGION, fatigue: 90 },
  { size: 9, archers: 100, gold: 10 },
  { times: 3 },
)
siege('trzeci atak w resecie zamyka drogę', LEGION, { size: 9, archers: 100, attacks: 2 }, { times: 3 })
siege('pusta strażnica', LEGION, { size: 5, gold: 999 })
siege('ruszają same barykady', { size: 1, barricades: 9 }, { size: 1, warriors: 5, gold: 50 })
siege(
  'siły poniżej zera przez zmęczenie',
  { ...LEGION, fatigue: 80, morale: -900 },
  {
    size: 9,
    archers: 30,
    fatigue: 130,
    morale: -1500,
  },
)
siege('dokładnie dwa razy mniejsza strażnica', LEGION, { size: 5, archers: 90, gold: 300 })

siege('zmęczone wojsko', { ...LEGION, fatigue: 100 }, { size: 9 }, { refused: true })
siege('za mało punktów', { ...LEGION, turns: 1.99 }, { size: 9 }, { refused: true, times: 2 })
siege('wróg już trzy razy atakowany', LEGION, { size: 9, attacks: 3 }, { refused: true })
siege('za mała strażnica', { ...LEGION, size: 11 }, { size: 5 }, { refused: true })
siege('wróg bez strażnicy', LEGION, {}, { refused: true, around: (_, other) => clearOutpost(other) })
siege(
  'ten sam klan',
  LEGION,
  { size: 9 },
  {
    refused: true,
    around: (pair, other) => tribeOf(pair).put({}, [{ pair }, { pair: other }]),
  },
)
siege(
  'kandydat do mojego klanu',
  LEGION,
  { size: 9 },
  {
    refused: true,
    around: (pair, other) => tribeOf(pair).put({}, [{ pair }, { pair: other, candidate: true }]),
  },
)
siege(
  'klan, do którego dopiero kandyduję',
  LEGION,
  { size: 9, archers: 90 },
  {
    around: (pair, other) => tribeOf(pair).put({}, [{ pair: other }, { pair, candidate: true }]),
  },
)
scenario({
  name: 'strażnica: wyprawa, martwy dowódca',
  state: { player: { hp: 0 } },
  refused: true,
  before: async (pair) => {
    const other = await enemy(pair)
    await place(other)
    await putOutpost(pair, LEGION)
    await putOutpost(other, { size: 9 })
  },
  legacy: async (player, pair) =>
    player.open(`outposts.php?view=battle&oid=${(await enemy(pair)).legacy.id}&amount=1`),
  modern: async (player, pair) =>
    player.act('outposts.attack', { ownerId: (await enemy(pair)).modern.id, times: 1 }),
  extra: mine,
})

// --- resety ------------------------------------------------------------------------------------------

const SAD_NEWS = { 'dowódca: wpisy w dzienniku': 'nowa gra zawiadamia też o niszczejącej strażnicy' }
const afterReset = (
  kind: 'small' | 'main',
  label: string,
  state: Partial<OutpostState>,
  options: Partial<Scenario> = {},
) =>
  scenario({
    name: `strażnica: ${kind === 'small' ? 'mały' : 'główny'} reset, ${label}`,
    state: {},
    ...reset(kind),
    before: own(state),
    extra: async (pair) => together(mine(pair), journal('dowódca', pair)),
    accepted: SAD_NEWS,
    ...options,
  })
afterReset(
  'small',
  'odpoczynek i licznik ataków',
  { fatigue: 130, attacks: 3, turns: 1.25, morale: -12.3 },
  { trials: 60 },
)
afterReset('small', 'morale w dół', { fatigue: 40, morale: 55.5, turns: 0 }, { trials: 60 })
for (const soldiers of [199, 200, 599, 600, 1799, 5399]) {
  afterReset(
    'small',
    `punkty za ${soldiers} żołnierzy`,
    { size: 400, turns: 0, warriors: soldiers },
    { trials: 80 },
  )
}
const PAID = { size: 9, warriors: 100, archers: 50, catapults: 20, barricades: 10 }
afterReset('main', 'opłacone wojsko', { ...PAID, gold: 5000 })
afterReset('main', 'opłacone co do sztuki, z premią', { ...PAID, gold: 1065, upkeepBonus: 25 })
// 85 sztuk złota mniej 30% to 59,5; w ułamkach dwójkowych wychodzi odrobinę mniej, a PHP i tak liczy 60.
afterReset('main', 'żołd zaokrąglany od połówki', {
  size: 9,
  gold: 1000,
  warriors: 9,
  barricades: 4,
  upkeepBonus: 30,
})
afterReset('main', 'brakuje na część piechurów', { ...PAID, gold: 1000 })
afterReset('main', 'zostaje pół piechura', { ...PAID, gold: 1376 })
afterReset('main', 'odchodzą piechurzy i katapulty', { ...PAID, gold: 485 })
afterReset('main', 'pusta kasa', { ...PAID, gold: 0 })
afterReset('main', 'same machiny, bez załogi', { size: 9, gold: 500, catapults: 10, barricades: 3 })
afterReset('main', 'pusta strażnica pierwszego poziomu', { size: 1, gold: 500 })
afterReset(
  'main',
  'ruina zabiera bestie i weteranów',
  { size: 1, gold: 500, beasts: [BEAST], veterans: [{ name: 'Gryzoń', gear: HERO }] },
  { accepted: { ...SAD_NEWS, ...LOST_BEASTS } },
)
afterReset('main', 'żołd bestii i weteranów', {
  ...PAID,
  gold: 5000,
  beasts: [BEAST],
  veterans: [{ name: 'Gryzoń', gear: HERO }],
})
