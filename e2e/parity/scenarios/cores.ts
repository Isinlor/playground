import { eq } from 'drizzle-orm'
import { legacyRows } from '../legacy.ts'
import { modernDb, schema } from '../modern.ts'
import { partnerOf, partnerState, withPartner } from '../partner.ts'
import { type Pair, type Scenario, scenario } from '../scenario.ts'
import type { CoreState, FullPlayer, State } from '../state.ts'

/** Polana Chowańców: licencja, opieka, arena, przywoływanie, trening, rozmnażanie i rynek. */

const WOLF = 8
const GRIFFIN = 22
const core = (extra: Partial<CoreState> = {}): CoreState => ({
  speciesId: WOLF,
  gender: 'male',
  attack: 110.5,
  defence: 150.25,
  speed: 120,
  hp: 180,
  maxHp: 180,
  age: 5,
  rest: 0,
  fights: 0,
  status: 'idle',
  ...extra,
})
const breeder: Partial<FullPlayer> = { corePass: true, gold: 100_000, energy: 100, breeding: 30, level: 10 }
const minerals = { mithril: 1000, adamantium: 1000, crystal: 1000, meteor: 1000 }
const glade = (cores: CoreState[], state: Partial<State> = {}): Partial<State> => ({
  resources: minerals,
  ...state,
  player: { ...breeder, ...state.player },
  cores,
})

/** Numer chowańca gracza; `nth` liczy od najstarszego. */
async function legacyCore(owner: number, nth = 0): Promise<number> {
  const rows = await legacyRows<{ id: number }>(
    `SELECT id FROM coresplayers WHERE owner=${owner} ORDER BY id`,
  )
  return rows[nth]!.id
}
async function modernCore(owner: number, nth = 0): Promise<number> {
  const { cores } = schema
  const rows = await modernDb
    .select({ id: cores.id })
    .from(cores)
    .where(eq(cores.ownerId, owner))
    .orderBy(cores.id)
  return rows[nth]!.id
}

// --- licencja ------------------------------------------------------------------------------------------
for (const [label, player, refused] of [
  ['zakup', { gold: 500 }, false],
  ['za mało złota', { gold: 499 }, true],
  ['druga licencja', { gold: 5000, corePass: true }, true],
] as const) {
  scenario({
    name: `licencja na chowańca: ${label}`,
    state: { player },
    legacy: (hero) => hero.open('core.php?answer=yes'),
    modern: (hero) => hero.act('cores.buyLicence'),
    refused,
  })
}

// --- opieka i zapisy na arenę ----------------------------------------------------------------------------
const legacyCare = async (hero: Pair['legacy'], action: string) =>
  hero.open(`core.php?view=my&id=${await legacyCore(hero.id)}&action=${action}`, { [action]: 'tak' })
const care: [string, string, string, CoreState, Partial<State>, boolean][] = [
  ['zapis na arenę zwykłą', 'activate', 'enterArena', core(), {}, false],
  ['zapis na arenę magiczną', 'activate', 'enterArena', core({ speciesId: GRIFFIN }), {}, false],
  ['zapis bez złota', 'activate', 'enterArena', core(), { player: { gold: 799 } }, true],
  [
    'zapis bez minerałów',
    'activate',
    'enterArena',
    core({ speciesId: GRIFFIN }),
    { resources: { mithril: 100, adamantium: 21, crystal: 22 } },
    true,
  ],
  ['zapis martwego', 'activate', 'enterArena', core({ hp: 0 }), {}, true],
  [
    'zapis wystawionego na sprzedaż',
    'activate',
    'enterArena',
    core({ status: 'market', price: 5 }),
    {},
    true,
  ],
  ['zapis ze Strażnicy', 'activate', 'enterArena', core({ status: 'outpost' }), {}, true],
  ['wypisanie z areny', 'deactivate', 'leaveArena', core({ status: 'arena' }), {}, false],
  ['wypisanie martwego z areny', 'deactivate', 'leaveArena', core({ status: 'arena', hp: 0 }), {}, false],
  ['wypisanie odpoczywającego', 'deactivate', 'leaveArena', core(), {}, true],
  ['leczenie', 'heal', 'heal', core({ hp: 20.5 }), {}, false],
  ['leczenie na arenie', 'heal', 'heal', core({ hp: 20, status: 'arena' }), {}, false],
  ['leczenie za ostatni grosz', 'heal', 'heal', core({ hp: 20 }), { player: { gold: 952 } }, false],
  ['leczenie bez złota', 'heal', 'heal', core({ hp: 20 }), { player: { gold: 951 } }, true],
  ['leczenie zdrowego', 'heal', 'heal', core(), {}, true],
  ['leczenie martwego', 'heal', 'heal', core({ hp: 0 }), {}, true],
  ['wskrzeszenie', 'resurrect', 'resurrect', core({ hp: 0 }), {}, false],
  [
    'wskrzeszenie najsłabszego gatunku',
    'resurrect',
    'resurrect',
    core({ speciesId: 1, attack: 10, defence: 10, speed: 12, hp: 0 }),
    {},
    false,
  ],
  [
    'wskrzeszenie bez minerałów',
    'resurrect',
    'resurrect',
    core({ hp: 0 }),
    { resources: { mithril: 1 } },
    true,
  ],
  ['wskrzeszenie żywego', 'resurrect', 'resurrect', core(), {}, true],
  ['uwolnienie', 'free', 'free', core(), {}, false],
  ['uwolnienie z areny', 'free', 'free', core({ status: 'arena' }), {}, false],
]
for (const [label, action, command, subject, state, refused] of care) {
  scenario({
    name: `chowaniec: ${label}`,
    state: glade([subject], state),
    legacy: (hero) => legacyCare(hero, action),
    modern: async (hero) => hero.act(`cores.${command}`, { id: await modernCore(hero.id) }),
    refused,
  })
}

// --- akcje na wielu chowańcach -----------------------------------------------------------------------------
const herd = [
  core(),
  core({ status: 'arena' }),
  core({ speciesId: GRIFFIN, status: 'market', price: 70 }),
  core({ speciesId: GRIFFIN, separatePen: true }),
]
const legacySelection = async (owner: number, chosen: number[]) =>
  Object.fromEntries(await Promise.all(chosen.map(async (nth) => [await legacyCore(owner, nth), 'on'])))
const modernSelection = (owner: number, chosen: number[]) =>
  Promise.all(chosen.map((nth) => modernCore(owner, nth)))

for (const [label, chosen, refused] of [
  ['odpoczywających', [0, 3], false],
  ['odpoczywających razem z zajętymi', [0, 1, 2, 3], false],
  ['samych zajętych', [1, 2], true],
] as const) {
  scenario({
    name: `chowańce: uwolnienie ${label}`,
    state: glade(herd),
    legacy: async (hero) =>
      hero.open('core.php?view=my', { ...(await legacySelection(hero.id, [...chosen])), massfree: 'tak' }),
    modern: async (hero) =>
      hero.act('cores.freeSelected', { ids: await modernSelection(hero.id, [...chosen]) }),
    refused,
  })
  scenario({
    name: `chowańce: osobna zagroda dla ${label}`,
    state: glade(herd),
    legacy: async (hero) =>
      hero.open('core.php?view=my', {
        ...(await legacySelection(hero.id, [...chosen])),
        coresfarm: 'FARM',
        massfarm: 'tak',
      }),
    modern: async (hero) =>
      hero.act('cores.movePen', { ids: await modernSelection(hero.id, [...chosen]), separate: true }),
    refused,
  })
}
for (const [label, chosen, refused] of [
  ['odpoczywających', [0, 3], false],
  ['także zajętych', [0, 1], true],
] as const) {
  scenario({
    name: `chowańce: przekazanie ${label}`,
    state: glade(herd),
    before: withPartner({}),
    legacy: async (hero) =>
      hero.open('core.php?view=my', {
        ...(await legacySelection(hero.id, [...chosen])),
        passcore: partnerOf(hero).id,
        massgive: 'tak',
      }),
    modern: async (hero) =>
      hero.act('cores.pass', {
        ids: await modernSelection(hero.id, [...chosen]),
        playerId: partnerOf(hero).id,
      }),
    extra: partnerState,
    refused,
  })
}

// --- przywoływanie -----------------------------------------------------------------------------------------
const summonings: [string, Partial<State>, number, number, boolean][] = [
  ['jedna próba', {}, 1, 400, false],
  ['wiele prób', {}, 30, 200, false],
  ['kończące się minerały', { resources: { adamantium: 90, crystal: 100, meteor: 100 } }, 40, 200, false],
  ['bez minerałów', { resources: { adamantium: 49, crystal: 100, meteor: 100 } }, 1, 1, true],
  ['bez energii', { player: { energy: 3.99 } }, 4, 1, true],
]
for (const [label, state, times, trials, refused] of summonings) {
  scenario({
    name: `przywoływanie: ${label}`,
    state: glade([], state),
    trials,
    legacy: (hero) => hero.open('core.php?view=search', { times }),
    modern: (hero) => hero.act('cores.summon', { times }),
    refused,
  })
}

// --- trening -----------------------------------------------------------------------------------------------
const STAT_CODE = { attack: 'A', defence: 'D', speed: 'S' }
const trainings: [string, CoreState, Partial<State>, keyof typeof STAT_CODE, number, number, boolean][] = [
  ['atut wilka', core(), {}, 'attack', 2, 300, false],
  ['zwykła cecha', core(), {}, 'speed', 3, 300, false],
  ['magiczny gatunek', core({ speciesId: GRIFFIN }), { player: { breeding: 80 } }, 'defence', 2, 300, false],
  [
    'błogosławieństwo hodowli',
    core(),
    { player: { blessing: 'breeding', blessingValue: 40 } },
    'attack',
    1,
    300,
    false,
  ],
  [
    'inne błogosławieństwo przepada',
    core(),
    { player: { blessing: 'strength', blessingValue: 5 } },
    'attack',
    1,
    300,
    false,
  ],
  ['bez umiejętności', core(), { player: { breeding: 0.01 } }, 'attack', 5, 1, false],
  ['bez energii', core(), { player: { energy: 9.99 } }, 'attack', 2, 1, true],
  ['bez minerałów', core(), { resources: { adamantium: 1, crystal: 100 } }, 'attack', 2, 1, true],
  ['zapisany na arenę', core({ status: 'arena' }), {}, 'attack', 1, 1, true],
]
for (const [label, subject, state, stat, times, trials, refused] of trainings) {
  scenario({
    name: `trening chowańca: ${label}`,
    state: glade([subject], state),
    trials,
    legacy: async (hero) =>
      hero.open('core.php?view=train', { id: await legacyCore(hero.id), stat: STAT_CODE[stat], times }),
    modern: async (hero) => hero.act('cores.train', { id: await modernCore(hero.id), stat, times }),
    refused,
  })
}

// --- rozmnażanie -------------------------------------------------------------------------------------------
const dam = core({ gender: 'female', attack: 140, defence: 130, speed: 118, maxHp: 200, hp: 200 })
const matings: [string, CoreState[], Partial<State>, number, boolean][] = [
  ['para wilków', [core(), dam], {}, 600, false],
  [
    'para gryfów',
    [core({ speciesId: GRIFFIN }), { ...dam, speciesId: GRIFFIN }],
    { player: { breeding: 100 } },
    600,
    false,
  ],
  [
    'błogosławieństwo hodowli',
    [core(), dam],
    { player: { breeding: 5, blessing: 'breeding', blessingValue: 40 } },
    300,
    false,
  ],
  [
    'inne błogosławieństwo zostaje',
    [core(), dam],
    { player: { blessing: 'strength', blessingValue: 5 } },
    60,
    false,
  ],
  ['bez umiejętności', [core(), dam], { player: { breeding: 0.01 } }, 1, false],
  ['dwa samce', [core(), core()], {}, 1, true],
  ['różne gatunki', [core(), { ...dam, speciesId: 9 }], {}, 1, true],
  ['zbyt młody samiec', [core({ age: 1 }), dam], {}, 1, true],
  ['zmęczona samica', [core(), { ...dam, rest: 1 }], {}, 1, true],
  ['martwa samica', [core(), { ...dam, hp: 0 }], {}, 1, true],
  ['samiec z areny', [core({ status: 'arena' }), dam], {}, 1, true],
  ['bez energii', [core(), dam], { player: { energy: 4.99 } }, 1, true],
  ['bez minerałów', [core(), dam], { resources: { mithril: 6, adamantium: 3, crystal: 3 } }, 1, true],
]
for (const [label, pair, state, trials, refused] of matings) {
  scenario({
    name: `rozmnażanie: ${label}`,
    state: glade(pair, state),
    trials,
    legacy: async (hero) =>
      hero.open('core.php?view=breed', {
        maleid: await legacyCore(hero.id),
        femaleid: await legacyCore(hero.id, 1),
        cross: 'tak',
      }),
    modern: async (hero) =>
      hero.act('cores.breed', { maleId: await modernCore(hero.id), femaleId: await modernCore(hero.id, 1) }),
    refused,
  })
}

// --- arena -------------------------------------------------------------------------------------------------
const fighter = core({ status: 'arena' })
const strong = { ...fighter, attack: 400, defence: 300, speed: 250, maxHp: 500, hp: 500 }
const duels: [string, CoreState, CoreState, Partial<State>, number, boolean][] = [
  ['zwycięstwo silniejszego', strong, fighter, {}, 200, false],
  ['porażka słabszego', fighter, strong, {}, 200, false],
  ['remis', { ...fighter, attack: 20 }, { ...fighter, attack: 20 }, {}, 1, false],
  ['wyrównana walka', { ...fighter, attack: 170 }, { ...fighter, attack: 172, speed: 121 }, {}, 400, false],
  ['arena magiczna', { ...strong, speciesId: GRIFFIN }, { ...fighter, speciesId: GRIFFIN }, {}, 200, false],
  ['wielokrotnie szybszy', { ...fighter, attack: 160, speed: 900 }, fighter, {}, 200, false],
  ['zmęczony chowaniec', { ...strong, fights: 3 }, fighter, {}, 1, true],
  ['zmęczony przeciwnik', strong, { ...fighter, fights: 3 }, {}, 1, true],
  ['martwy przeciwnik', strong, { ...fighter, hp: 0 }, {}, 1, true],
  ['różne areny', strong, { ...fighter, speciesId: GRIFFIN }, {}, 1, true],
  ['brak energii', strong, fighter, { player: { energy: 0.49 } }, 1, true],
]
for (const [label, mine, theirs, state, trials, refused] of duels) {
  scenario({
    name: `arena chowańców: ${label}`,
    state: glade([mine], state),
    trials,
    before: withPartner({ cores: [theirs] }),
    legacy: async (hero) =>
      hero.open('core.php?view=arena&action=fight', {
        my: await legacyCore(hero.id),
        opponent: await legacyCore(partnerOf(hero).id),
      }),
    modern: async (hero) =>
      hero.act('cores.fight', {
        coreId: await modernCore(hero.id),
        opponentId: await modernCore(partnerOf(hero).id),
      }),
    extra: partnerState,
    refused,
  })
}

// --- rynek chowańców ---------------------------------------------------------------------------------------
const offered = core({ status: 'market', price: 300 })
interface Deal {
  label: string
  cores: CoreState[]
  legacy: (id: number) => string
  modern: (id: number) => [string, unknown]
  refused?: boolean
}
const offer = (label: string, subject: CoreState, price: number, refused = false): Deal => ({
  label: `wystawienie: ${label}`,
  cores: [subject],
  legacy: (id) => `add=${id}&cost=${price}`,
  modern: (coreId) => ['offer', { coreId, price }],
  refused,
})
const reprice = (label: string, price: number, refused = false): Deal => ({
  label: `zmiana ceny: ${label}`,
  cores: [offered],
  legacy: (id) => `changePrize=${id}&cost=${price}`,
  modern: (coreId) => ['changePrice', { coreId, price }],
  refused,
})
const deals: Deal[] = [
  offer('odpoczywający', core(), 250),
  offer('z areny', fighter, 250, true),
  offer('martwy', core({ hp: 0 }), 250, true),
  offer('ze Strażnicy', core({ status: 'outpost' }), 250, true),
  offer('już wystawiony', offered, 250, true),
  reprice('nowa', 400),
  reprice('taka sama', 300, true),
  {
    label: 'wycofanie oferty',
    cores: [offered],
    legacy: (id) => `back=${id}`,
    modern: (coreId) => ['withdraw', { coreId }],
  },
  {
    label: 'wycofanie, gdy oferty nie ma',
    cores: [core()],
    legacy: (id) => `back=${id}`,
    modern: (coreId) => ['withdraw', { coreId }],
    refused: true,
  },
  {
    label: 'wycofanie wszystkich ofert zabiera też z areny',
    cores: [offered, { ...offered, price: 20 }, fighter],
    legacy: () => 'backall=1',
    modern: () => ['withdrawAll', {}],
  },
]
for (const { label, cores, legacy, modern, refused } of deals) {
  scenario({
    name: `rynek chowańców: ${label}`,
    state: glade(cores),
    legacy: async (hero) => hero.open(`cmarket.ajax.php?${legacy(await legacyCore(hero.id))}`),
    modern: async (hero) => {
      const [command, input] = modern(await modernCore(hero.id))
      return hero.act(`cores.market.${command}`, input)
    },
    refused,
  })
}
for (const [label, gold, theirs, refused] of [
  ['zakup', 300, { ...offered, separatePen: true }, false],
  ['zakup bez złota', 299, offered, true],
  ['zakup nieoferowanego', 300, core(), true],
] as const) {
  scenario({
    name: `rynek chowańców: ${label}`,
    state: glade([], { player: { gold } }),
    before: withPartner({ cores: [theirs] }),
    legacy: async (hero) => hero.open(`cmarket.ajax.php?buy=${await legacyCore(partnerOf(hero).id)}`),
    modern: async (hero) =>
      hero.act('cores.market.buy', { coreId: await modernCore(partnerOf(hero).id), price: 300 }),
    extra: partnerState,
    refused,
  })
}

// --- łotrzyk wśród chowańców -------------------------------------------------------------------------------
const rogue: Partial<FullPlayer> = {
  class: 'rogue',
  level: 20,
  intelligence: 200,
  willpower: 150,
  speed: 200,
  agility: 200,
  espionage: 60,
  energy: 50,
  corePass: true,
}
const prey = core({ speciesId: 2, attack: 5, defence: 5, speed: 5, status: 'arena' })
/** Stan ofiary i wyrok, który łotrzyk dostaje po wpadce. */
const aftermath: NonNullable<Scenario['extra']> = async (pair) => {
  const victim = await partnerState(pair)
  const [old] = await legacyRows<{ duration: number; cost: number }>(
    `SELECT duration, cost FROM jail WHERE prisoner=${pair.legacy.id}`,
  )
  const { jailSentences } = schema
  const [now] = await modernDb.select().from(jailSentences).where(eq(jailSentences.playerId, pair.modern.id))
  return {
    legacy: { ...victim.legacy, wyrok: old?.duration ?? 0, kaucja: old?.cost ?? 0 },
    modern: { ...victim.modern, wyrok: now?.duration ?? 0, kaucja: now?.bail ?? 0 },
  }
}
interface Crime {
  label: string
  victim: CoreState
  scene: 'arena' | 'market'
  crime: 'espionage' | 'assassination'
  player?: Partial<FullPlayer>
  refused?: boolean
}
const crimes: Crime[] = [
  { label: 'szpiegowanie na arenie', victim: prey, scene: 'arena', crime: 'espionage' },
  { label: 'zabójstwo na arenie', victim: prey, scene: 'arena', crime: 'assassination' },
  {
    label: 'zabójstwo na rynku',
    victim: { ...prey, status: 'market', price: 9 },
    scene: 'market',
    crime: 'assassination',
  },
  {
    label: 'zabójstwo ostatkiem sił',
    victim: prey,
    scene: 'arena',
    crime: 'assassination',
    player: { energy: 6 },
  },
  {
    label: 'zabójstwo bez energii',
    victim: prey,
    scene: 'arena',
    crime: 'assassination',
    player: { energy: 5.99 },
    refused: true,
  },
  {
    label: 'wojownik zabójcą',
    victim: { ...prey, status: 'market', price: 9 },
    scene: 'market',
    crime: 'assassination',
    player: { class: 'warrior' },
    refused: true,
  },
]
for (const { label, victim, scene, crime, player, refused } of crimes) {
  scenario({
    name: `łotrzyk i chowaniec: ${label}`,
    state: { player: { ...rogue, ...player } },
    trials: refused ? 1 : 300,
    before: withPartner({ cores: [victim] }),
    legacy: async (hero) => {
      const id = await legacyCore(partnerOf(hero).id)
      return hero.open(
        scene === 'arena'
          ? `core.php?view=arena&arena=Z&${crime}=${id}`
          : `cmarket.ajax.php?assasinate=${id}`,
      )
    },
    modern: async (hero) => {
      const id = await modernCore(partnerOf(hero).id)
      if (scene === 'market') return hero.act('cores.market.assassinate', { coreId: id })
      return hero.act(crime === 'espionage' ? 'cores.spy' : 'cores.assassinate', { id })
    },
    extra: aftermath,
    refused,
  })
}
