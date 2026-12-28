import type { Location } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { companion, journal, place, together, watch } from '../company.ts'
import { arrange, type Circumstances, offended, record } from '../crime.ts'
import { forgetLegacyCache, insert, legacyReset, legacyRows, legacyRun } from '../legacy.ts'
import { modernDb, modernReset, schema } from '../modern.ts'
import { putOutpost, type Twin, takeOutpost } from '../outpost.ts'
import { type Pair, type Scenario, scenario } from '../scenario.ts'
import type { ItemState, State } from '../state.ts'
import { tribeOf } from '../tribe.ts'

/** Łotrzykowie i lochy: `class/rogue.php`, `view.php`, `tribes.php`, targowiska i `jail.php`. */

// --- przeciw graczom ---------------------------------------------------------------------------------

/** Doświadczony łotrzyk: jego szanse u zwykłej ofiary leżą między granicami, więc widać cały wzór. */
const ROGUE = {
  class: 'rogue',
  level: 12,
  hp: 40,
  maxHp: 40,
  intelligence: 41.5,
  speed: 37.25,
  agility: 44.125,
  willpower: 33.75,
  robbery: 21.4,
  espionage: 17.8,
} as const satisfies State['player']
const VICTIM = { level: 9, hp: 30, maxHp: 30, gold: 12_345, bank: 54_321 } as const satisfies State['player']

interface Crime extends Omit<Scenario, 'state' | 'legacy' | 'modern' | 'before' | 'extra'> {
  rogue?: Partial<State['player']>
  rogueGear?: Partial<State>
  rogueIs?: Partial<Circumstances>
  victim?: Partial<State['player']>
  victimGear?: Partial<State>
  victimIs?: Partial<Circumstances>
  /** Reszta przygotowań, np. strażnica ofiary. */
  prepare?: (rogue: Pair, victim: Pair) => Promise<unknown>
  /** Adres w PHP; ofiara ma tam numer `id`. */
  page: (id: number) => string
  act: string
  input?: Record<string, unknown>
  extra?: (rogue: Pair, victim: Pair) => ReturnType<typeof watch>[]
}
function againstPlayer({
  rogue,
  rogueGear,
  rogueIs,
  victim,
  victimGear,
  victimIs,
  prepare,
  page,
  act,
  input,
  extra = () => [],
  ...rest
}: Crime) {
  scenario({
    trials: rest.refused ? undefined : 300,
    ...rest,
    state: { ...rogueGear, player: { ...ROGUE, ...rogue } },
    async before(pair) {
      const mark = await companion(pair)
      await place(mark, { ...victimGear, player: { ...VICTIM, ...victim } })
      await arrange(pair, rogueIs)
      await arrange(mark, victimIs)
      await prepare?.(pair, mark)
    },
    legacy: async (player, pair) => player.open(page((await companion(pair)).legacy.id)),
    modern: async (player, pair) =>
      player.act(act, { playerId: (await companion(pair)).modern.id, ...input }),
    async extra(pair) {
      const mark = await companion(pair)
      return together(
        record(pair),
        watch('ofiara', mark),
        journal('łotrzyk', pair),
        journal('ofiara', mark),
        ...extra(pair, mark),
      )
    },
  })
}
const pickpocket = (rest: Omit<Crime, 'page' | 'act'>) =>
  againstPlayer({ ...rest, page: (id) => `view.php?view=${id}&steal=${id}`, act: 'rogue.pickpocket' })

pickpocket({ name: 'łotrzyk: sakiewka, zwykła ofiara' })
pickpocket({ name: 'łotrzyk: sakiewka pusta', victim: { gold: 0 } })
pickpocket({ name: 'łotrzyk: sakiewka śpiącego', victimIs: { asleep: true }, rogue: { robbery: 11 } })
pickpocket({ name: 'łotrzyk: sakiewka martwego', victim: { hp: 0 }, rogue: { robbery: 11 } })
pickpocket({ name: 'łotrzyk: sakiewka kogoś z immunitetem', victimIs: { immune: true } })
pickpocket({
  name: 'łotrzyk: sakiewka po dwóch próbach',
  rogue: { robbery: 90 },
  prepare: (rogue, victim) => offended(rogue, 'player_theft', victim, 2),
})
pickpocket({
  name: 'łotrzyk: sakiewka po siedmiu próbach',
  rogue: { robbery: 90 },
  trials: 60,
  prepare: (rogue, victim) => offended(rogue, 'player_theft', victim, 7),
})
pickpocket({
  name: 'łotrzyk: sakiewka współwięźnia',
  rogue: { location: 'jail', gold: 0 },
  rogueIs: { sentence: { duration: 5, base: 3, bail: 700, escape: true, attempts: 0, at: 'altara' } },
  victim: { location: 'jail' },
})
pickpocket({
  name: 'łotrzyk: sakiewka w Pirackiej Przystani',
  rogue: { location: 'town3' },
  victim: { location: 'town3' },
})
for (const location of ['forest', 'mountains', 'travel'] as const) {
  pickpocket({
    name: `łotrzyk: sakiewka, miejsce ${location}`,
    trials: 60,
    rogue: { location },
    victim: { location },
  })
}
pickpocket({
  name: 'łotrzyk: sakiewka, zbieg wraca do lochów na dłużej',
  rogueIs: { escapes: { attempts: 4, successes: 1, remembered: 6, unserved: 7 } },
  victimIs: { immune: true },
  trials: 60,
})

const ring = (name: string, power: number): ItemState => ({ name, type: 'ring', power, place: 'equipped' })
const plate = (type: 'armor' | 'legs' | 'shield', agilityPenalty: number): ItemState => ({
  name: `Próbna ${type}`,
  type,
  power: 5,
  agilityPenalty,
  durability: 90,
  place: 'equipped',
})
for (const [label, rogueGear, rogue] of [
  [
    'dwa pierścienie inteligencji',
    { items: [ring('pierścień inteligencji', 9), ring('pierścień inteligencji', 14)] },
    {},
  ],
  ['pierścień siły nie pomaga', { items: [ring('pierścień siły', 30)] }, {}],
  ['zbroja i nagolenniki', { items: [plate('armor', 40), plate('legs', 25)] }, {}],
  ['tarcza nie przeszkadza', { items: [plate('shield', 60)] }, {}],
  ['lekka zbroja', { items: [plate('armor', -12)] }, {}],
  ['błogosławieństwo szybkości', {}, { blessing: 'speed', blessingValue: 12 }],
  ['błogosławieństwo siły wyostrza umysł', {}, { blessing: 'strength', blessingValue: 12 }],
] as const satisfies [string, Partial<State>, Partial<State['player']>][]) {
  pickpocket({
    name: `łotrzyk: cechy złodzieja, ${label}`,
    rogueGear,
    rogue: { robbery: 12, ...rogue },
  })
}

// --- włamania ----------------------------------------------------------------------------------------
const burglary = ({ goods, ...rest }: Omit<Crime, 'page' | 'act'> & { goods: string | null }) =>
  againstPlayer({
    ...rest,
    rogue: { level: 2, robbery: 60, ...rest.rogue },
    victim: { level: 1, ...rest.victim },
    page: (id) => `view.php?view=${id}&steal=${id}&item=${goods ?? 'random'}`,
    act: 'rogue.burgle',
    input: { goods },
  })
const RICH = {
  resources: {
    ...{ mithril: 321, copper: 5000, bronze: 700, adamantium: 90 },
    ...{ copper_ore: 4000, coal: 333, pine: 1200, yew: 45 },
    ...{ illani: 640, dynallca: 77, illani_seeds: 850, nutari_seeds: 12 },
  },
  pieces: [
    { kind: 'M', tier: 0, piece: 2, amount: 3 },
    { kind: 'C', tier: 1, piece: 0, amount: 1 },
  ],
  items: [
    { name: 'Próbny miecz', type: 'weapon', power: 7, durability: 40, value: 500, place: 'backpack' },
    { name: 'Próbne strzały', type: 'arrows', power: 3, durability: 21, value: 30, place: 'backpack' },
    { name: 'Próbny hełm', type: 'helmet', power: 4, durability: 30, amount: 3, place: 'backpack' },
    { name: 'Próbna szata', type: 'cape', power: 4, place: 'equipped' },
  ],
  potions: [{ name: 'Próbna mikstura', type: 'healing', effect: 'próbna', power: 10, amount: 47 }],
} as const satisfies Partial<State>
for (const goods of [
  'bank',
  'mithril',
  'ores',
  'bars',
  'woods',
  'herbs',
  'seeds',
  'equipment',
  'astral',
  'potions',
]) {
  burglary({ name: `łotrzyk: włamanie, ${goods}`, goods, victimGear: RICH as never })
  burglary({ name: `łotrzyk: włamanie, ${goods}, pusta skrytka`, goods, trials: 60, victim: { bank: 0 } })
}
burglary({ name: 'łotrzyk: włamanie po omacku', goods: null, victimGear: RICH as never })
burglary({
  name: 'łotrzyk: włamanie, zbyt słaby na wybór łupu',
  goods: 'bank',
  rogue: { robbery: 50 },
  victimGear: RICH as never,
})
burglary({
  name: 'łotrzyk: włamanie, mistrz wynosi więcej',
  goods: 'bank',
  rogue: { level: 9, robbery: 320 },
})
for (const safe of [1, 2, 3, 4, 5, 6]) {
  burglary({
    name: `łotrzyk: włamanie, zabezpieczenia ${safe}`,
    goods: 'bank',
    rogue: { level: 1 },
    victimIs: { safe },
  })
}
burglary({
  name: 'łotrzyk: włamanie po trzech próbach',
  goods: 'bank',
  rogue: { robbery: 400 },
  prepare: (rogue, victim) => offended(rogue, 'player_theft', victim, 3),
})
burglary({
  name: 'łotrzyk: włamanie, mikstury z targowiska',
  goods: 'potions',
  victimGear: { potions: [RICH.potions[0]] },
  prepare: async (_, victim) => {
    await legacyRun(`UPDATE potions SET status='R', cost=5 WHERE owner=${victim.legacy.id}`)
    await modernDb
      .update(schema.potions)
      .set({ marketPrice: 5 })
      .where(eq(schema.potions.ownerId, victim.modern.id))
  },
})
burglary({
  name: 'łotrzyk: włamanie, ekwipunek z domu',
  goods: 'equipment',
  victimGear: { items: [RICH.items[0]] },
  prepare: async (_, victim) => {
    await legacyRun(`UPDATE equipment SET status='H' WHERE owner=${victim.legacy.id}`)
    await modernDb
      .update(schema.items)
      .set({ place: 'house' })
      .where(eq(schema.items.ownerId, victim.modern.id))
  },
})

// --- targowiska --------------------------------------------------------------------------------------
/** Kradzież kilkuset sztuk mithrilu albo ziela z kramu ofiary. */
const stallTheft = ({ herbs, ...rest }: Omit<Crime, 'page' | 'act'> & { herbs?: boolean }) => {
  const offers = new WeakMap<Pair, Twin>()
  const table = herbs ? 'hmarket' : 'pmarket'
  scenario({
    trials: rest.refused ? undefined : 300,
    ...rest,
    state: { player: { ...ROGUE, level: 4, ...rest.rogue } },
    async before(pair) {
      const keeper = await companion(pair)
      await place(keeper, { player: VICTIM })
      await arrange(pair, rest.rogueIs)
      await arrange(keeper, rest.victimIs)
      await rest.prepare?.(pair, keeper)
      await legacyRun(`DELETE FROM ${table} WHERE seller=${keeper.legacy.id}`)
      const offer = { ilosc: 640, cost: 9, nazwa: herbs ? 'Illani' : 'Mithril' }
      const { insertId } = (await legacyRun(insert(table, { seller: keeper.legacy.id, ...offer }))) as {
        insertId: number
      }
      const { resourceOffers } = schema
      await modernDb.delete(resourceOffers).where(eq(resourceOffers.ownerId, keeper.modern.id))
      const [row] = await modernDb
        .insert(resourceOffers)
        .values({
          ownerId: keeper.modern.id,
          resource: herbs ? 'illani' : 'mithril',
          amount: 640,
          marketPrice: 9,
        })
        .returning()
      offers.set(pair, { legacy: insertId, modern: row!.id })
    },
    legacy: (player, pair) => player.open(`${table}.ajax.php?steal=${offers.get(pair)!.legacy}`),
    modern: (player, pair) =>
      player.act(`market.${herbs ? 'herbs' : 'minerals'}.steal`, { offerId: offers.get(pair)!.modern }),
    async extra(pair) {
      const keeper = await companion(pair)
      const [legacy] = await legacyRows<{ n: number }>(
        `SELECT SUM(ilosc) AS n FROM ${table} WHERE seller=${keeper.legacy.id}`,
      )
      const [modern] = await modernDb
        .select()
        .from(schema.resourceOffers)
        .where(eq(schema.resourceOffers.ownerId, keeper.modern.id))
      return together(record(pair), journal('łotrzyk', pair), journal('sprzedawca', keeper), {
        legacy: { 'na kramie': Number(legacy!.n) },
        modern: { 'na kramie': modern?.amount ?? 0 },
      })
    },
  })
}
stallTheft({ name: 'łotrzyk: kram z minerałami' })
stallTheft({ name: 'łotrzyk: kram z ziołami, ofiara pamięta kradzież inaczej', herbs: true })
stallTheft({
  name: 'łotrzyk: kram, własny immunitet nie przeszkadza',
  rogueIs: { immune: true },
  trials: 60,
})
stallTheft({
  name: 'łotrzyk: kram, więcej energii, niż ma',
  rogue: { level: 60, energy: 5 },
  trials: 60,
})
stallTheft({ name: 'łotrzyk: kram, brak energii', rogue: { energy: 4.99 }, refused: true })
stallTheft({ name: 'łotrzyk: kram, nie łotrzyk', rogue: { class: 'mage' }, refused: true })
stallTheft({ name: 'łotrzyk: kram, martwy łotrzyk', rogue: { hp: 0 }, refused: true })
stallTheft({ name: 'łotrzyk: kram śpiącego', victimIs: { asleep: true } })
stallTheft({
  name: 'łotrzyk: kram po dwóch próbach',
  rogue: { level: 1, robbery: 700 },
  prepare: (rogue, keeper) => offended(rogue, 'stall_theft', keeper, 2),
})

// --- szpiegowanie ------------------------------------------------------------------------------------
const espionage = ({ topic, ...rest }: Omit<Crime, 'page' | 'act'> & { topic: string | null }) =>
  againstPlayer({
    ...rest,
    page: (id) => `view.php?view=${id}&espionage=${id}&item=${topic ?? 'random'}`,
    act: 'rogue.spyOnPlayer',
    input: { topic },
  })
for (const topic of ['abilities', 'skills', 'resources', 'equipment']) {
  espionage({ name: `łotrzyk: wywiad, ${topic}`, topic, victim: { level: 1 }, trials: 100 })
}
espionage({ name: 'łotrzyk: wywiad na oślep', topic: null })
espionage({
  name: 'łotrzyk: wywiad o śpiącym',
  topic: null,
  rogue: { espionage: 9 },
  victimIs: { asleep: true },
})
espionage({ name: 'łotrzyk: wywiad o kimś z immunitetem', topic: null, victimIs: { immune: true } })
espionage({
  name: 'łotrzyk: wywiad mimo własnego immunitetu',
  topic: null,
  rogueIs: { immune: true },
  trials: 60,
})
espionage({
  name: 'łotrzyk: trzeci wywiad',
  topic: null,
  trials: 60,
  prepare: (rogue, victim) => offended(rogue, 'player_espionage', victim, 2),
})
espionage({
  name: 'łotrzyk: czwarty wywiad',
  topic: null,
  refused: true,
  prepare: (rogue, victim) => offended(rogue, 'player_espionage', victim, 3),
})

const outpostEspionage = (rest: Omit<Crime, 'page' | 'act'>) =>
  againstPlayer({
    ...rest,
    page: (id) => `view.php?view=${id}&espionageoutpost=${id}`,
    act: 'rogue.spyOnOutpost',
  })
for (const [size, warriors, archers] of [
  [4, 60, 41],
  [30, 0, 0],
  [55, 900, 1300],
] as const) {
  outpostEspionage({
    name: `łotrzyk: wywiad w strażnicy, ziemie ${size}`,
    prepare: (_, victim) => putOutpost(victim, { size, warriors, archers, gold: 500 }),
  })
}

// --- skrytobójstwo -----------------------------------------------------------------------------------
const assassination = (rest: Omit<Crime, 'page' | 'act'>) =>
  againstPlayer({
    ...rest,
    rogue: { level: 4, ...rest.rogue },
    victim: { level: 3, ...rest.victim },
    page: (id) => `view.php?view=${id}&assassination=${id}`,
    act: 'rogue.assassinate',
  })
assassination({
  name: 'łotrzyk: skrytobójstwo',
  trials: 600,
  victim: { strength: 20, agility: 5, intelligence: 6, willpower: 30, speed: 4, endurance: 7, smithing: 9.5 },
})
assassination({ name: 'łotrzyk: skrytobójstwo, najsłabsza ofiara' })
assassination({
  name: 'łotrzyk: skrytobójstwo ostatkiem sił',
  rogue: { intelligence: 900, energy: 2.5 },
  trials: 40,
})
assassination({
  name: 'łotrzyk: skrytobójstwo, prawie ostatkiem sił',
  rogue: { intelligence: 900, energy: 2.51 },
})
assassination({
  name: 'łotrzyk: skrytobójstwo, ofiara z immunitetem',
  rogue: { intelligence: 900 },
  victimIs: { immune: true },
})
assassination({ name: 'łotrzyk: skrytobójstwo, za słaba ofiara', rogue: { level: 6 }, refused: true })
assassination({ name: 'łotrzyk: skrytobójstwo na martwym', victim: { hp: 0 }, refused: true })
assassination({ name: 'łotrzyk: skrytobójstwo na śpiącym', victimIs: { asleep: true }, refused: true })
assassination({
  name: 'łotrzyk: skrytobójstwo w Pirackiej Przystani',
  trials: 60,
  rogue: { location: 'town3' },
  victim: { location: 'town3' },
})

// --- bestie ------------------------------------------------------------------------------------------
const lairs = new WeakMap<Pair, Twin>()
/** Skrytobójstwo bestii, którą łotrzyk zdążył już wypatrzyć. */
function assassinateBeast({
  species,
  ...rest
}: Pick<Crime, 'name' | 'rogue' | 'refused' | 'rogueIs' | 'trials' | 'victimIs' | 'events'> & {
  species: number
}) {
  scenario({
    trials: rest.refused ? undefined : 300,
    ...rest,
    state: { player: { ...ROGUE, ...rest.rogue } },
    async before(pair) {
      const owner = await companion(pair)
      await place(owner, { player: VICTIM })
      await arrange(pair, rest.rogueIs)
      await arrange(owner, rest.victimIs)
      const { beasts } = await putOutpost(owner, {
        size: 5,
        lairs: 2,
        beasts: [{ name: 'Mroczek', attack: 12, defence: 9, morale: 3 * species }],
      })
      lairs.set(pair, beasts[0]!)
      await modernDb
        .insert(schema.rogueKnownBeasts)
        .values({ rogueId: pair.modern.id, beastId: beasts[0]!.modern })
    },
    legacy: async (player, pair) => {
      const { id } = (await companion(pair)).legacy
      return player.open(`view.php?view=${id}&fAssassination=${lairs.get(pair)!.legacy}`)
    },
    modern: async (player, pair) =>
      player.act('rogue.assassinateBeast', {
        playerId: (await companion(pair)).modern.id,
        beastId: lairs.get(pair)!.modern,
      }),
    async extra(pair) {
      const owner = await companion(pair)
      return together(
        record(pair),
        takeOutpost('właściciel', owner),
        journal('łotrzyk', pair),
        journal('właściciel', owner),
      )
    },
  })
}
assassinateBeast({ name: 'łotrzyk: skrytobójstwo bestii', species: 2 })
assassinateBeast({ name: 'łotrzyk: skrytobójstwo bestii ostatkiem sił', species: 2, rogue: { energy: 6 } })
assassinateBeast({
  name: 'łotrzyk: skrytobójstwo bestii bez energii',
  species: 2,
  rogue: { energy: 5.99 },
  refused: true,
})
assassinateBeast({
  name: 'łotrzyk: skrytobójstwo bestii z lochów',
  species: 2,
  rogue: { location: 'jail' },
  rogueIs: { sentence: { duration: 5, base: 3, bail: 700, escape: true, attempts: 0, at: 'altara' } },
})
assassinateBeast({
  name: 'łotrzyk: skrytobójstwo bestii zablokowanego gracza',
  species: 2,
  trials: 60,
  victimIs: { frozen: 3 },
})

// --- komu i kiedy nie wolno --------------------------------------------------------------------------
const CRIMES = {
  sakiewka: pickpocket,
  włamanie: (rest: Omit<Crime, 'page' | 'act'>) => burglary({ goods: 'bank', ...rest }),
  wywiad: (rest: Omit<Crime, 'page' | 'act'>) => espionage({ topic: null, ...rest }),
  skrytobójstwo: assassination,
}
for (const [label, crime] of Object.entries(CRIMES)) {
  const refuse = (why: string, rest: Omit<Crime, 'page' | 'act' | 'name'>) =>
    crime({ name: `łotrzyk: ${label}, ${why}`, refused: true, ...rest })
  refuse('nie łotrzyk', { rogue: { class: 'warrior' } })
  refuse('martwy łotrzyk', { rogue: { hp: 0 } })
  refuse('brak energii', { rogue: { energy: 1 } })
  refuse('ofiara ma trzy dni', { victim: { age: 3 } })
  refuse('konto ofiary zablokowane', { victimIs: { frozen: 2 } })
  refuse('ofiara z tego samego klanu', {
    async prepare(rogue, victim) {
      await tribeOf(rogue).put({}, [{ pair: rogue }, { pair: victim }])
      await forgetLegacyCache()
    },
  })
  if (label !== 'wywiad') refuse('własny immunitet', { rogueIs: { immune: true } })
  if (label === 'sakiewka' || label === 'skrytobójstwo') {
    refuse('ofiara gdzie indziej', { victim: { location: 'ardulith' } })
  }
  if (label !== 'sakiewka') {
    refuse('z lochów', {
      rogue: { location: 'jail' },
      rogueIs: { sentence: { duration: 5, base: 3, bail: 700, escape: true, attempts: 0, at: 'altara' } },
      victim: { location: 'jail' },
    })
  }
}
burglary({ name: 'łotrzyk: włamanie z lasu', goods: 'bank', rogue: { location: 'forest' }, refused: true })
burglary({ name: 'łotrzyk: włamanie w Pirackiej Przystani', goods: 'bank', rogue: { location: 'town3' } })
espionage({ name: 'łotrzyk: wywiad z lasu', topic: null, rogue: { location: 'forest' }, trials: 60 })

// --- przeciw klanom ----------------------------------------------------------------------------------
interface TribeCrime extends Pick<Crime, 'name' | 'refused' | 'rogue' | 'rogueIs' | 'trials' | 'events'> {
  query: (id: number) => string
  act: string
  input?: Record<string, unknown>
  /** Pozostali klanowicze; przywódcą jest zawsze zwykła ofiara. */
  members?: Partial<State['player']>[]
  store?: Parameters<ReturnType<typeof tribeOf>['put']>[0]
  /** Wcześniejsze próby u tego klanu. */
  times?: number
  ownClan?: boolean
}
function againstTribe({ query, act, input, members = [], store, times, ownClan, ...rest }: TribeCrime) {
  scenario({
    trials: rest.refused ? undefined : 300,
    ...rest,
    state: { player: { ...ROGUE, ...rest.rogue } },
    async before(pair) {
      const company = [await companion(pair)]
      await place(company[0]!, { player: { ...VICTIM, level: 3 } })
      for (const [i, member] of members.entries()) {
        const next = await companion(pair, i + 2)
        await place(next, { player: { ...VICTIM, level: 2, ...member } })
        company.push(next)
      }
      await arrange(pair, rest.rogueIs)
      const tribe = tribeOf(pair)
      await tribe.put(
        { gold: 900_000, resources: { mithril: 900, bronze: 80_000, illani: 7000 }, ...store },
        [...company.map((member) => ({ pair: member })), ...(ownClan ? [{ pair }] : [])],
      )
      if (times) {
        await offended(pair, act === 'rogue.spyOnTribe' ? 'tribe_espionage' : 'tribe_theft', tribe, times)
      }
    },
    legacy: (player, pair) => player.open(`tribes.php?${query(tribeOf(pair).legacyId)}`),
    modern: (player, pair) => player.act(act, { tribeId: tribeOf(pair).modernId, ...input }),
    async extra(pair) {
      const leader = await companion(pair)
      return together(
        record(pair),
        tribeOf(pair).take('klan'),
        journal('łotrzyk', pair),
        journal('przywódca', leader),
      )
    },
  })
}
type TribeTarget = Omit<TribeCrime, 'query' | 'act'>
const treasury = (rest: TribeTarget) =>
  againstTribe({ query: (id) => `steal=${id}`, act: 'rogue.robTreasury', ...rest })
const tribeStore = ({
  store: name,
  ...rest
}: Omit<TribeTarget, 'store' | 'input'> & { store: string | null } & { stock?: TribeCrime['store'] }) =>
  againstTribe({
    query: (id) => `steal=${id}&item=${name ?? 'random'}`,
    act: 'rogue.robStore',
    input: { store: name },
    ...rest,
    store: rest.stock,
  })
const tribeEspionage = (rest: TribeTarget) =>
  againstTribe({ query: (id) => `espionage=${id}`, act: 'rogue.spyOnTribe', ...rest })

/** Dwóch klanowiczów o takiej samej sumie cech staje na warcie jako jeden. */
const twins = (stat: 'agility' | 'willpower') => [{ [stat]: 5 }, { [stat]: 5 }, { [stat]: 9, level: 6 }]
/**
 * Tłum, z którego na wartę trafia pięciu. Każdy ma inną sumę cech, bo z równych PHP bierze tego,
 * którego wiersz leży wcześniej na dysku.
 */
const CROWD = [
  { agility: 5, willpower: 4 },
  { agility: 6, willpower: 5 },
  { speed: 8, willpower: 6 },
  { agility: 4, willpower: 9 },
  { intelligence: 7 },
  { agility: 2, willpower: 2, level: 9 },
]
treasury({ name: 'łotrzyk: klanowy skarbiec', rogue: { robbery: 5 } })
treasury({ name: 'łotrzyk: klanowy skarbiec, tłum strażników', members: CROWD, rogue: { robbery: 80 } })
treasury({
  name: 'łotrzyk: klanowy skarbiec, dwaj jednakowi strażnicy',
  members: twins('agility'),
  rogue: { robbery: 45 },
})
treasury({ name: 'łotrzyk: klanowy skarbiec po dwóch próbach', rogue: { robbery: 200 }, times: 2 })
for (const store of ['warehouse', 'herbarium', 'astral']) {
  tribeStore({
    name: `łotrzyk: klanowy magazyn, ${store}`,
    store,
    stock: { pieces: [{ kind: 'P', tier: 2, piece: 4, amount: 2 }] },
    rogue: { level: 3, robbery: 60 },
  })
}
tribeStore({
  name: 'łotrzyk: klanowy magazyn, pusty skarbiec astralny',
  store: 'astral',
  rogue: { level: 3, robbery: 60 },
})
tribeStore({
  name: 'łotrzyk: klanowy magazyn po omacku',
  store: null,
  stock: { pieces: [{ kind: 'P', tier: 2, piece: 4, amount: 2 }] },
  rogue: { level: 2, robbery: 14 },
})
for (const safe of [1, 2, 3]) {
  tribeStore({
    name: `łotrzyk: klanowy magazyn, sejf ${safe}`,
    store: 'astral',
    stock: { safe, pieces: [{ kind: 'P', tier: 2, piece: 4, amount: 2 }] },
    rogue: { level: 3, robbery: 90 },
  })
}
tribeStore({
  name: 'łotrzyk: klanowy magazyn po dwóch próbach',
  store: 'astral',
  times: 2,
  rogue: { level: 3, robbery: 900 },
})
tribeEspionage({ name: 'łotrzyk: wywiad w klanie' })
tribeEspionage({
  name: 'łotrzyk: wywiad w klanie, tłum powierników',
  members: CROWD,
  rogue: { espionage: 60 },
})
tribeEspionage({
  name: 'łotrzyk: wywiad w klanie, jednakowi powiernicy',
  members: twins('willpower'),
  rogue: { espionage: 45 },
})
tribeEspionage({ name: 'łotrzyk: trzeci wywiad w klanie', times: 2, trials: 60 })
tribeEspionage({ name: 'łotrzyk: czwarty wywiad w klanie', times: 3, refused: true })
for (const [label, crime] of Object.entries({
  'klanowy skarbiec': treasury,
  'klanowy magazyn': (rest: TribeTarget) => tribeStore({ ...rest, store: null }),
  'wywiad w klanie': tribeEspionage,
})) {
  const refuse = (why: string, rest: Omit<TribeTarget, 'name' | 'store'>) =>
    crime({ name: `łotrzyk: ${label}, ${why}`, refused: true, ...rest })
  refuse('nie łotrzyk', { rogue: { class: 'mage' } })
  refuse('martwy łotrzyk', { rogue: { hp: 0 } })
  refuse('brak energii', { rogue: { energy: 0 } })
  refuse('własny immunitet', { rogueIs: { immune: true } })
  refuse('własny klan', { ownClan: true })
  crime({ name: `łotrzyk: ${label}, Piracka Przystań`, rogue: { location: 'town3' }, refused: true })
}

// --- zdarzenia świata --------------------------------------------------------------------------------
const ECLIPSE = { events: [{ name: 'eclipse', main: 2 }] } satisfies Partial<Scenario>
const patrols = (location: Location, main = 2) =>
  ({ events: [{ name: 'high_crime', main, location }] }) satisfies Partial<Scenario>
pickpocket({ name: 'łotrzyk: sakiewka podczas zaćmienia', rogue: { robbery: 11 }, ...ECLIPSE })
pickpocket({ name: 'łotrzyk: sakiewka, wzmożone patrole', ...patrols('altara') })
pickpocket({ name: 'łotrzyk: sakiewka, patrole w innym mieście', ...patrols('ardulith') })
burglary({ name: 'łotrzyk: włamanie podczas zaćmienia', goods: 'bank', rogue: { level: 5 }, ...ECLIPSE })
burglary({ name: 'łotrzyk: włamanie, wzmożone patrole', goods: 'bank', ...patrols('altara') })
stallTheft({ name: 'łotrzyk: kram podczas zaćmienia', ...ECLIPSE })
stallTheft({ name: 'łotrzyk: kram, wzmożone patrole', ...patrols('altara') })
espionage({ name: 'łotrzyk: wywiad podczas zaćmienia', topic: null, rogue: { espionage: 9 }, ...ECLIPSE })
espionage({ name: 'łotrzyk: wywiad, patrole nie przeszkadzają', topic: null, ...patrols('altara') })
outpostEspionage({
  name: 'łotrzyk: wywiad w strażnicy podczas zaćmienia',
  prepare: (_, victim) => putOutpost(victim, { size: 30, gold: 500 }),
  ...ECLIPSE,
})
assassination({ name: 'łotrzyk: skrytobójstwo podczas zaćmienia', ...ECLIPSE })
assassination({ name: 'łotrzyk: skrytobójstwo, patrole nie przeszkadzają', ...patrols('altara') })
assassinateBeast({ name: 'łotrzyk: skrytobójstwo bestii podczas zaćmienia', species: 2, ...ECLIPSE })
treasury({ name: 'łotrzyk: klanowy skarbiec podczas zaćmienia', rogue: { robbery: 5 }, ...ECLIPSE })
treasury({
  name: 'łotrzyk: klanowy skarbiec, wzmożone patrole',
  rogue: { robbery: 40 },
  ...patrols('altara'),
})
tribeEspionage({ name: 'łotrzyk: wywiad w klanie podczas zaćmienia', ...ECLIPSE })

// --- lochy -------------------------------------------------------------------------------------------
const SENTENCE = { duration: 5, base: 3, bail: 700, escape: true, attempts: 0, at: 'altara' } as const
interface Prison extends Omit<Scenario, 'state' | 'legacy' | 'modern' | 'before' | 'extra'> {
  prisoner?: Partial<State['player']>
  is?: Partial<Circumstances>
}
const legacySentence = async (pair: Pair): Promise<number> => {
  const [row] = await legacyRows<{ id: number }>(`SELECT id FROM jail WHERE prisoner=${pair.legacy.id}`)
  return row?.id ?? 0
}
const jailbreak = ({ prisoner, is, ...rest }: Prison) =>
  scenario({
    trials: rest.refused ? undefined : 300,
    ...rest,
    state: { player: { ...ROGUE, location: 'jail', ...prisoner } },
    before: (pair) => arrange(pair, { sentence: SENTENCE, ...is }),
    legacy: async (player, pair) => player.open(`jail.php?escape=${await legacySentence(pair)}`),
    modern: (player) => player.act('jail.escape'),
    extra: (pair) => together(record(pair), journal('łotrzyk', pair)),
  })
jailbreak({ name: 'lochy: ucieczka' })
jailbreak({ name: 'lochy: ucieczka podczas zaćmienia', ...ECLIPSE })
jailbreak({
  name: 'lochy: ucieczka, błogosławieństwo zostaje',
  prisoner: { blessing: 'speed', blessingValue: 9 },
})
for (const at of ['ardulith', 'mountains', 'forest', 'town3'] as const) {
  jailbreak({ name: `lochy: ucieczka po wpadce w ${at}`, trials: 60, is: { sentence: { ...SENTENCE, at } } })
}
jailbreak({
  name: 'lochy: ucieczka recydywisty',
  is: { escapes: { attempts: 11, successes: 3, remembered: 4, unserved: 6 } },
})
jailbreak({
  name: 'lochy: druga próba ucieczki',
  trials: 60,
  is: { sentence: { ...SENTENCE, attempts: 1, duration: 2, base: 8 } },
})
jailbreak({
  name: 'lochy: trzecia próba ucieczki',
  refused: true,
  is: { sentence: { ...SENTENCE, attempts: 2 } },
})
jailbreak({
  name: 'lochy: ucieczka z wyroku władz',
  refused: true,
  is: { sentence: { ...SENTENCE, escape: false } },
})
jailbreak({ name: 'lochy: ucieczka, nie łotrzyk', refused: true, prisoner: { class: 'barbarian' } })
jailbreak({ name: 'lochy: ucieczka, martwy', refused: true, prisoner: { hp: 0 } })
jailbreak({ name: 'lochy: ucieczka, brak energii', refused: true, prisoner: { energy: 2.39 } })
jailbreak({ name: 'lochy: ucieczka, dokładnie tyle energii', trials: 60, prisoner: { energy: 2.4 } })
jailbreak({ name: 'lochy: ucieczka za trudna', trials: 60, prisoner: { level: 90 } })

/** Kaucja za siebie albo za kogoś; płaci zawsze postać ze scenariusza. */
const bail = ({
  own,
  payer,
  prisoner,
  is,
  ...rest
}: Prison & { own?: boolean; payer?: Partial<State['player']> }) =>
  scenario({
    ...rest,
    state: { player: { ...ROGUE, gold: 5000, ...(own ? { location: 'jail', ...prisoner } : payer) } },
    async before(pair) {
      await arrange(pair, own ? { sentence: SENTENCE, ...is } : {})
      if (own) return
      const friend = await companion(pair)
      await place(friend, { player: { ...ROGUE, location: 'jail', ...prisoner } })
      await arrange(friend, { sentence: SENTENCE, ...is })
    },
    legacy: async (player, pair) =>
      player.open(
        `jail.php?prisoner=${await legacySentence(own ? pair : await companion(pair))}&step=confirm`,
      ),
    modern: async (player, pair) =>
      player.act('jail.payBail', { playerId: (own ? pair : await companion(pair)).modern.id }),
    async extra(pair) {
      const who = own ? pair : await companion(pair)
      return together(
        record(who, 'więzień'),
        watch('więzień', who),
        journal('więzień', who),
        journal('płacący', pair),
      )
    },
  })
const REMEMBERED = { attempts: 2, successes: 1, remembered: 4, unserved: 6 }
bail({ name: 'lochy: kaucja za przyjaciela', is: { escapes: REMEMBERED } })
bail({
  name: 'lochy: kaucja za przyjaciela skazanego przez władze',
  is: { escapes: REMEMBERED, sentence: { ...SENTENCE, escape: false } },
})
bail({ name: 'lochy: kaucja za rannego', prisoner: { hp: 1 } })
bail({ name: 'lochy: kaucja za umarłego', prisoner: { hp: 0 } })
bail({
  name: 'lochy: kaucja z Ardulith',
  payer: { location: 'ardulith' },
  is: { sentence: { ...SENTENCE, at: 'ardulith' } },
})
bail({ name: 'lochy: kaucja z lasu', payer: { location: 'forest' }, refused: true })
bail({ name: 'lochy: kaucja za drogo', payer: { gold: 699, bank: 5000 }, refused: true })
bail({ name: 'lochy: kaucja za siebie', own: true })
bail({
  name: 'lochy: kaucja za siebie z Ardulith',
  own: true,
  is: { sentence: { ...SENTENCE, at: 'ardulith' } },
})
bail({
  name: 'lochy: kaucja za siebie za drogo',
  own: true,
  prisoner: { gold: 874, bank: 5000 },
  refused: true,
})

for (const [kind, label] of [
  ['small', 'reset'],
  ['main', 'nowy dzień'],
] as const) {
  for (const [name, prisoner, is] of [
    ['wyrok trwa', { hp: 3, energy: 1 }, {}],
    ['koniec wyroku', { hp: 3 }, { sentence: { ...SENTENCE, duration: 1 } }],
    ['koniec wyroku z gór', { hp: 3 }, { sentence: { ...SENTENCE, duration: 1, at: 'mountains' } }],
    ['koniec wyroku z lasu', { hp: 0 }, { sentence: { ...SENTENCE, duration: 1, at: 'forest' } }],
    ['koniec wyroku z Przystani', { hp: 3 }, { sentence: { ...SENTENCE, duration: 1, at: 'town3' } }],
    ['straż zapomina', {}, { escapes: { attempts: 2, successes: 1, remembered: 1, unserved: 6 } }],
    ['skazany przez władze', { energy: 1 }, { sentence: { ...SENTENCE, escape: false } }],
    ['błogosławione zdrowie', { hp: 38, blessing: 'hp', blessingValue: 15 }, {}],
    ['konto zablokowane', { hp: 3 }, { frozen: 4 }],
  ] as const satisfies [string, Partial<State['player']>, Partial<Circumstances>][]) {
    scenario({
      name: `lochy: ${label}, ${name}`,
      state: { player: { ...ROGUE, location: 'jail', ...prisoner } },
      serial: true,
      async before(pair) {
        await arrange(pair, { sentence: SENTENCE, ...is })
        await offended(pair, 'player_theft', await companion(pair), 2)
      },
      legacy: () => legacyReset(kind),
      modern: () => modernReset(kind),
      extra: (pair) => record(pair),
    })
  }
}
