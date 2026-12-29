import { eq } from 'drizzle-orm'
import {
  events,
  fateLegacy,
  fateModern,
  fates,
  forgetFates,
  launchLegacy,
  launchModern,
  passLegacyReset,
  passModernReset,
  REALM_EVENT_NAMES,
  setEvents,
  strikeLegacy,
  strikeModern,
} from '../events.ts'
import { legacyRows, legacyRun } from '../legacy.ts'
import { modernDb, schema } from '../modern.ts'
import { type Pair, type Scenario, scenario } from '../scenario.ts'
import { BASE_PLAYER, type State, type WorldEventState } from '../state.ts'

/** Losowe zdarzenia świata: los, czas, miejsce i skutki dla wybranych graczy. */

const calm: State['player'] = { location: BASE_PLAYER.location }

// --- los -------------------------------------------------------------------------------------------
for (const [name, active] of [
  ['w spokojnej krainie', []],
  [
    // Pierwsze z trwających może przyjść jeszcze raz, pozostałe nie.
    'gdy zdarzenia już trwają',
    [
      { name: 'cave_in', main: 0, after: 4, detail: 'tin' },
      { name: 'rusty_weapons', main: 2, after: 0, location: 'altara' },
      { name: 'eclipse', main: 11, after: 0 },
      { name: 'blood_frenzy', main: 1, after: 0 },
    ],
  ],
] satisfies [string, WorldEventState[]][]) {
  scenario({
    name: `los: ${name}`,
    state: { player: calm },
    trials: 12,
    serial: true,
    before: forgetFates,
    legacy: () => fateLegacy(400, active),
    modern: () => fateModern(400, active),
    extra: fates,
  })
}

// --- zdarzenia w krainie ---------------------------------------------------------------------------
for (const name of REALM_EVENT_NAMES) {
  scenario({
    name: `zdarzenie w krainie: ${name}`,
    state: { player: calm },
    trials: 80,
    serial: true,
    before: () => setEvents(),
    legacy: () => launchLegacy(name),
    modern: () => launchModern(name),
    extra: events,
  })
}
for (const [name, launched, active] of [
  ['bogata żyła omija złoże zawału', 'rich_mine', [{ name: 'cave_in', main: 0, after: 5, detail: 'tin' }]],
  ['zawał omija złoże bogatej żyły', 'cave_in', [{ name: 'rich_mine', main: 0, after: 5, detail: 'tin' }]],
  [
    'pożar lasu przesłania złoża',
    'cave_in',
    [
      { name: 'fire_in_forest', main: 3, after: 5 },
      { name: 'rich_mine', main: 0, after: 5, detail: 'tin' },
    ],
  ],
  [
    'dogasający pożar nie przesłania złóż',
    'cave_in',
    [
      { name: 'fire_in_forest', main: 0, after: 5 },
      { name: 'rich_mine', main: 0, after: 5, detail: 'tin' },
    ],
  ],
] satisfies [string, (typeof REALM_EVENT_NAMES)[number], WorldEventState[]][]) {
  scenario({
    name: `zdarzenie w krainie: ${name}`,
    state: { player: calm },
    trials: 60,
    serial: true,
    before: () => setEvents(active),
    legacy: () => launchLegacy(launched),
    modern: () => launchModern(launched),
    extra: events,
  })
}
scenario({
  name: 'zdarzenia w krainie mijają z każdym resetem',
  state: { player: calm },
  serial: true,
  before: () =>
    setEvents([
      { name: 'fire_in_forest', main: 2, after: 3 },
      { name: 'cave_in', main: 1, after: 2, detail: 'iron' },
      { name: 'antimagic_field', main: 1, after: 0, location: 'ardulith' },
      { name: 'rich_mine', main: 0, after: 1, detail: 'coal' },
      { name: 'trees_on_ground', main: 0, after: 7 },
    ]),
  legacy: passLegacyReset,
  modern: passModernReset,
  extra: events,
})

// --- zdarzenia dotykające graczy -------------------------------------------------------------------
type PlayerEvent = Parameters<typeof strikeModern>[0]
/** Tylko ten gracz ma pola, złoża, strażnicę i chowańca, więc los zawsze trafia na niego. */
/** Liczba ofiar złego zdarzenia zależy od liczby mieszkańców, więc w obu grach musi ich być tylu samo. */
async function evenCrowds(): Promise<void> {
  const [row] = await legacyRows<{ crowd: number }>('SELECT count(*) AS crowd FROM players')
  const missing = row!.crowd - (await modernDb.$count(schema.players))
  if (missing < 0) throw new Error(`W PHP brakuje ${-missing} mieszkańców`)
  const bystanders = Array.from({ length: missing }, () => {
    const name = `Przechodzień ${crypto.randomUUID()}`
    return { name, email: name, passwordHash: '' }
  })
  if (missing) await modernDb.insert(schema.players).values(bystanders)
}
async function onlyOwner({ legacy, modern }: Pair, { turns = 0, core = false } = {}): Promise<void> {
  const { cores, farmFields, mineDeposits, outposts } = schema
  await evenCrowds()
  await legacyRun(
    [
      // Ta tabela oddaje wiersze w kolejności zapisu na dysku, a nie według numerów.
      'ALTER TABLE farm ORDER BY id',
      ...['farm', 'mines'].map((table) => `DELETE FROM ${table} WHERE owner<>${legacy.id}`),
      'DELETE FROM outposts',
      'DELETE FROM coresplayers',
      `INSERT INTO outposts (owner, turns) VALUES (${legacy.id}, ${turns})`,
      ...(core
        ? [
            `INSERT INTO coresplayers (owner, base, attack, defence, speed, hp, max_hp)
             VALUES (${legacy.id}, 1, 1000, 500.5, 77.777, 60, 60)`,
          ]
        : []),
    ].join(';'),
  )
  for (const table of [farmFields, mineDeposits]) {
    const rows = await modernDb.selectDistinct({ id: table.playerId }).from(table)
    for (const { id } of rows)
      if (id !== modern.id) await modernDb.delete(table).where(eq(table.playerId, id))
  }
  await modernDb.delete(outposts)
  await modernDb.delete(cores)
  await modernDb.insert(outposts).values({ playerId: modern.id, turns })
  if (core)
    await modernDb.insert(cores).values({
      ownerId: modern.id,
      speciesId: 1,
      gender: 'male',
      attack: 1000,
      defence: 500.5,
      speed: 77.777,
      hp: 60,
      maxHp: 60,
    })
}
/** Strażnica, chowańce i wpisy w dzienniku. */
async function belongings({ legacy, modern }: Pair) {
  const { cores, logEntries, outposts } = schema
  const describe = (all: { species: number; attack: number; defence: number; speed: number; hp: number }[]) =>
    Object.assign(
      { chowańce: all.length },
      ...all.map(({ species, ...stats }) => ({ [`gatunek ${species}`]: 1, ...stats })),
    )
  const [old] = await legacyRows<{ turns: number; log: number }>(
    `SELECT (SELECT turns FROM outposts WHERE owner=${legacy.id}) AS turns,
       (SELECT count(*) FROM log WHERE owner=${legacy.id}) AS log`,
  )
  const [outpost] = await modernDb.select().from(outposts).where(eq(outposts.playerId, modern.id))
  return {
    legacy: {
      'punkty akcji': old!.turns,
      dziennik: old!.log,
      ...describe(
        await legacyRows(
          `SELECT base AS species, attack, defence, speed, max_hp AS hp FROM coresplayers WHERE owner=${legacy.id}`,
        ),
      ),
    },
    modern: {
      'punkty akcji': outpost!.turns,
      dziennik: await modernDb.$count(logEntries, eq(logEntries.playerId, modern.id)),
      ...describe(
        await modernDb
          .select({
            species: cores.speciesId,
            attack: cores.attack,
            defence: cores.defence,
            speed: cores.speed,
            hp: cores.maxHp,
          })
          .from(cores)
          .where(eq(cores.ownerId, modern.id)),
      ),
    },
  }
}

const farms: State['farms'] = [{ town: 'altara', lands: 100, glasshouses: 0, irrigation: 0, creepers: 0 }]
const field = { town: 'altara', herb: 'illani', age: 3 } as const
const DEPOSITS = { copper: 1000, zinc: 50, tin: 333, iron: 7, coal: 0 }
const STRIKES: [string, PlayerEvent, Partial<State>, Parameters<typeof onlyOwner>[1]?, Partial<Scenario>?][] =
  [
    ['urodzaj', 'harvest_day', { farms, fields: [{ ...field, amount: 20 }] }],
    ['powódź zabiera część pola', 'flood', { farms, fields: [{ ...field, amount: 30 }] }],
    ['powódź niszczy małe pole', 'flood', { farms, fields: [{ ...field, amount: 5 }] }],
    [
      'powódź trafia w pierwsze z pól',
      'flood',
      {
        farms,
        fields: [
          { ...field, amount: 40 },
          { ...field, herb: 'nutari', amount: 40 },
        ],
      },
    ],
    ['żyła surowców', 'rich_minerals', { deposits: DEPOSITS }],
    ['tąpnięcie w szybie', 'cave_in_player', { deposits: DEPOSITS }],
    ['nadanie króla', 'king_grand', {}, { turns: 5 }],
    ['najazd goblinów', 'goblin_attack', {}, { turns: 12 }],
    // W PHP wpis do dziennika przepada, bo zapytanie dostaje listę zamiast numeru gracza.
    [
      'zaraza chowańców',
      'familiar_illness',
      {},
      { core: true },
      { accepted: { dziennik: 'zepsute zapytanie' } },
    ],
  ]
for (const [name, event, state, owned, rest] of STRIKES) {
  scenario({
    name: `zdarzenie u gracza: ${name}`,
    state: { player: calm, ...state },
    trials: 80,
    serial: true,
    before: (pair) => onlyOwner(pair, owned),
    legacy: () => strikeLegacy(event),
    modern: () => strikeModern(event),
    extra: belongings,
    ...rest,
  })
}

/** Zdarzenia, w których losuje się spośród wszystkich, powtarza się, aż trafią na tego gracza. */
async function untilStruck(strike: () => Promise<unknown>, news: () => Promise<number>): Promise<void> {
  while (!(await news())) await strike()
}
for (const [name, event] of [
  ['zwrot podatku', 'tax_ref'],
  ['kradzież depozytów', 'stole_deposit'],
  ['gody chowańców', 'familiar_mating'],
] as const) {
  scenario({
    name: `zdarzenie u gracza: ${name}`,
    state: { player: { ...calm, bank: 12_345 } },
    trials: 120,
    serial: true,
    before: onlyOwner,
    legacy: ({ id }) =>
      untilStruck(
        () => strikeLegacy(event),
        async () => {
          const [row] = await legacyRows<{ news: number }>(
            `SELECT count(*) AS news FROM log WHERE owner=${id}`,
          )
          return row!.news
        },
      ),
    modern: ({ id }) =>
      untilStruck(
        () => strikeModern(event),
        () => modernDb.$count(schema.logEntries, eq(schema.logEntries.playerId, id)),
      ),
    extra: belongings,
  })
}
