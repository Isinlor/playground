import { desc, eq, inArray, or } from 'drizzle-orm'
import { companion, journal, place, together } from '../company.ts'
import { arrange, type Circumstances, record } from '../crime.ts'
import { equipmentRow, insert, legacyRows, legacyRun } from '../legacy.ts'
import { modernDb, schema } from '../modern.ts'
import { type ChatBan, clearRecord, official, readHoldings, readRecord } from '../offices.ts'
import { putCore, putOutpost, takeOutpost } from '../outpost.ts'
import { type Extra, type Pair, type Scenario, scenario } from '../scenario.ts'
import type { ItemState, State } from '../state.ts'
import { legacyReset, modernReset } from '../world.ts'

/** Władze i społeczność: `admin.php`, `chapel.php`, `polls.php`, `mail.php`, `log.php` i reset postaci. */

// --- wyroki, nagrody i dary władz ---------------------------------------------------------------------

type Form = Record<string, string | number>
interface Decree extends Omit<Scenario, 'state' | 'before' | 'legacy' | 'modern' | 'extra'> {
  player?: Partial<State['player']>
  is?: Partial<Circumstances>
  reputation?: number
  bans?: ChatBan[]
  page: string
  /** Pola formularza; do dyspozycji są numery gracza i władcy. */
  form: (id: number, ruler: number) => Form
  act: string
  input: (ruler: number) => Record<string, unknown>
}
/** Decyzja władcy o zwykłym graczu. */
function decree({ player, is, reputation, bans, page, form, act, input, ...rest }: Decree) {
  scenario({
    ...rest,
    state: { player },
    async before(pair) {
      await official(pair, 'ruler')
      await arrange(pair, is)
      await clearRecord(pair, { reputation, bans })
    },
    async legacy(_, pair) {
      const ruler = (await official(pair, 'ruler')).legacy
      return ruler.open(page, form(pair.legacy.id, ruler.id))
    },
    async modern(_, pair) {
      const ruler = (await official(pair, 'ruler')).modern
      return ruler.act(act, { playerId: pair.modern.id, ...input(ruler.id) })
    },
    extra: (pair) => together(record(pair, 'gracz'), journal('gracz', pair), readRecord(pair)),
  })
}

const verdict = (rest: Omit<Decree, 'page' | 'form' | 'act' | 'input'> & { days: number; bail: number }) =>
  decree({
    ...rest,
    page: 'admin.php?view=jail&step=add',
    form: (id) => ({ prisoner: id, time: rest.days, cost: rest.bail, verdict: 'obraza władz' }),
    act: 'admin.discipline.imprison',
    input: () => ({ days: rest.days, bail: rest.bail, reason: 'obraza władz' }),
  })
verdict({ name: 'władze: wyrok z miasta', days: 3, bail: 5000 })
verdict({ name: 'władze: wyrok bez kaucji', days: 1, bail: 0 })
for (const location of ['ardulith', 'town3', 'forest', 'mountains', 'travel'] as const) {
  verdict({ name: `władze: wyrok, miejsce ${location}`, days: 2, bail: 100, player: { location } })
}
const CONVICT = { duration: 7, base: 5, bail: 1500, escape: true, attempts: 1, at: 'ardulith' } as const
verdict({
  name: 'władze: wyrok dla więźnia',
  days: 4,
  bail: 700,
  player: { location: 'jail', class: 'rogue' },
  is: { sentence: CONVICT, escapes: { attempts: 3, successes: 1, remembered: 4, unserved: 6 } },
})
const pardon = (rest: Omit<Decree, 'page' | 'form' | 'act' | 'input'>) =>
  decree({
    ...rest,
    page: 'admin.php?view=jailbreak',
    form: (id) => ({ jid: id }),
    act: 'admin.discipline.release',
    input: () => ({}),
  })
pardon({
  name: 'władze: ułaskawienie',
  player: { location: 'jail' },
  is: { sentence: CONVICT },
  accepted: { 'gracz: wpisy w dzienniku': 'ułaskawiony dowiaduje się, komu zawdzięcza wolność' },
})
pardon({ name: 'władze: ułaskawienie wolnego', refused: true })

const fine = (name: string, taken: number, player: Partial<State['player']>) =>
  decree({
    name,
    player,
    page: 'admin.php?view=takeaway&step=takenaway',
    form: (id, ruler) => ({ id, taken, verdict: 'oszustwo', id2: ruler }),
    act: 'admin.discipline.fine',
    input: (ruler) => ({ amount: taken, reason: 'oszustwo', injuredId: ruler }),
  })
fine('władze: grzywna', 300, { gold: 1000, bank: 50 })
fine('władze: grzywna ponad stan sakiewki', 1500, { gold: 1000, bank: 5000 })

for (const amount of [1, 250]) {
  decree({
    name: `władze: reputacja, punktów ${amount}`,
    reputation: 7,
    page: 'admin.php?view=addreps',
    form: (id) => ({ id, amount, description: 'pomoc nowym' }),
    act: 'admin.accounts.addReputation',
    input: () => ({ points: amount, reason: 'pomoc nowym' }),
  })
}
for (const [resource, gift] of [
  ['gold', 'gold'],
  ['bank', 'bank'],
  ['map', 'mapPieces'],
  ['mithril', 'mithril'],
  ['pine', 'pine'],
  ['copperore', 'copper_ore'],
  ['illani_seeds', 'illani_seeds'],
] as const) {
  decree({
    name: `władze: dotacja, ${resource}`,
    player: { gold: 10, bank: 20, mapPieces: 2 },
    page: 'admin.php?view=donate',
    form: (id) => ({ id, resource, amount: 17 }),
    act: 'admin.accounts.donate',
    input: () => ({ gift, amount: 17 }),
  })
}

const silence = {
  page: 'admin.php?view=czat&step=czat',
  form: (id: number) => ({ czat: 'blok', czat_id: id, duration: 2, verdict: 'krzyki' }),
  act: 'admin.discipline.banFromChat',
  input: () => ({ days: 2, reason: 'krzyki' }),
}
decree({ name: 'władze: zakaz wstępu do tawerny', ...silence })
decree({
  name: 'władze: zakaz wstępu, gdy obowiązuje już miejscowy',
  bans: [{ room: 'izba', resets: 3 }],
  ...silence,
})
decree({
  name: 'władze: zniesienie wszystkich zakazów w tawernie',
  bans: [
    { room: null, resets: 9 },
    { room: 'piwnica', resets: 3 },
  ],
  page: 'admin.php?view=czat&step=czat',
  form: (id) => ({ czat: 'odblok', czat_id: id }),
  act: 'admin.discipline.unbanFromChat',
  input: () => ({}),
})

// --- reset postaci --------------------------------------------------------------------------------------

const item = (type: ItemState['type'], rest: Partial<ItemState> = {}): ItemState => ({
  name: `Próbny ${type}`,
  type,
  power: 7,
  minLevel: 2,
  durability: 30,
  maxDurability: 40,
  value: 90,
  ...rest,
})
/** Gracz, który ma po trochu wszystkiego, co restart może zabrać albo zostawić. */
const VETERAN: Partial<State> = {
  player: {
    race: 'elf',
    class: 'mage',
    gender: 'female',
    deity: 'meltis',
    homeland: 'ardulith',
    location: 'forest',
    level: 9,
    exp: 77,
    ap: 3,
    hp: 5,
    maxHp: 60,
    mana: 40,
    energy: 12.5,
    maxEnergy: 73.2,
    gold: 4321,
    bank: 9876,
    faith: 55,
    mapPieces: 3,
    age: 40,
    wins: 6,
    losses: 4,
    blessing: 'strength',
    blessingValue: 12,
    antidoteDynallca: 4,
    antidoteNutari: 5,
    antidoteIllani: 6,
    resurrectionCharm: 3,
    strength: 14.5,
    intelligence: 33.25,
    attack: 8.123,
    magic: 21.5,
    leadership: 3.33,
    smithing: 4.44,
    herbalism: 5.55,
    robbery: 6.666,
  },
  resources: { mithril: 9, copper_ore: 30, pine: 8, steel: 3, illani: 12, nutari_seeds: 4 },
  items: [
    item('weapon', { place: 'equipped' }),
    item('weapon'),
    item('armor', { place: 'equipped', name: 'Próbna zbroja' }),
    item('ring', { place: 'equipped', name: 'pierścień siły', durability: 1 }),
  ],
  potions: [{ name: 'próbna mikstura', type: 'healing', effect: 'leczy', power: 5, amount: 2 }],
  spells: [{ name: 'Ognisty pocisk', equipped: true }, { name: 'Wodny pocisk' }],
  plans: [
    { craft: 'smithy', name: 'Anima' },
    { craft: 'sawmill', name: 'Łuk ćwiczebny' },
    { craft: 'jeweller', name: 'pierścień' },
    { craft: 'alchemy', name: 'słaba mikstura z Illani' },
  ],
  smelter: 2,
  licence: 1,
  deposits: { copper: 40, coal: 7 },
  search: { deposit: 'iron', interval: 2, daysLeft: 1, reportsLeft: 3 },
  farms: [{ town: 'altara', lands: 3, glasshouses: 1, irrigation: 1, creepers: 0 }],
  fields: [{ town: 'altara', herb: 'illani', amount: 2, age: 4 }],
  trained: { strength: 1.25, speed: 0.5 },
  pieces: [{ kind: 'M', tier: 0, piece: 2, amount: 3 }],
  astralPlans: [{ kind: 'M', tier: 1, amount: 1 }],
}
/** Majątek poza kieszenią: lokata, kupon loterii i oferty na każdym rynku. */
async function invest({ legacy, modern }: Pair): Promise<void> {
  const { astralOffers, bankDeposits, items, lotteries, lotteryCoupons, resourceOffers } = schema
  const offered = item('weapon', { name: 'Próbny topór' })
  await legacyRun(
    [
      ...['vault', 'lottery'].map((table) => `DELETE FROM ${table} WHERE owner=${legacy.id}`),
      ...['pmarket', 'hmarket', 'amarket'].map((table) => `DELETE FROM ${table} WHERE seller=${legacy.id}`),
      insert('vault', { owner: legacy.id, type: 5, time: 3, amount: 100 }),
      insert('lottery', { owner: legacy.id }),
      insert('pmarket', { seller: legacy.id, ilosc: 3, cost: 5, nazwa: 'Bryły węgla' }),
      insert('hmarket', { seller: legacy.id, ilosc: 2, cost: 6, nazwa: 'Illani' }),
      insert('amarket', { seller: legacy.id, type: 'M0', number: 1, amount: 2, cost: 8 }),
      insert('equipment', { ...equipmentRow(legacy.id, offered), status: 'R', cost: 50 }),
    ].join(';'),
  )
  const playerId = modern.id
  for (const table of [resourceOffers, astralOffers])
    await modernDb.delete(table).where(eq(table.ownerId, playerId))
  await modernDb.delete(bankDeposits).where(eq(bankDeposits.playerId, playerId))
  await modernDb.insert(bankDeposits).values({ playerId, amount: 100, interest: 5, resetsLeft: 3 })
  const [lottery] = await modernDb.select().from(lotteries).orderBy(desc(lotteries.id)).limit(1)
  await modernDb.delete(lotteryCoupons).where(eq(lotteryCoupons.playerId, playerId))
  await modernDb.insert(lotteryCoupons).values({ lotteryId: lottery!.id, number: playerId, playerId })
  const offer = { ownerId: playerId, marketPrice: 5 }
  await modernDb.insert(resourceOffers).values([
    { ...offer, resource: 'coal', amount: 3 },
    { ...offer, resource: 'illani', amount: 2 },
  ])
  await modernDb.insert(astralOffers).values({ ...offer, kind: 'M', tier: 0, piece: 1, amount: 2 })
  const { poisonKind: _, ...goods } = offered
  await modernDb
    .insert(items)
    .values({ ...offer, ...goods, place: 'market', maxDurability: 40, durability: 30, value: 50 })
}
const restart = (name: string, hard: boolean, rest: Pick<Partial<Scenario>, 'accepted' | 'state'> = {}) =>
  scenario({
    name,
    state: VETERAN,
    ...rest,
    async before(pair) {
      await official(pair, 'ruler')
      const imprisoned = rest.state?.player?.location === 'jail'
      await arrange(pair, {
        immune: true,
        asleep: true,
        safe: 2,
        escapes: { attempts: 3, successes: 1, remembered: 4, unserved: 6 },
        sentence: imprisoned ? CONVICT : null,
      })
      await clearRecord(pair, { reputation: 30, bans: [{ room: null, resets: 4 }] })
      await putOutpost(pair, { size: 2, gold: 500, warriors: 20 })
      await putCore(pair)
      await invest(pair)
    },
    legacy: async (_, pair) =>
      (await official(pair, 'ruler')).legacy.open(
        `admin.php?view=playerReset&step=${hard ? 'hard' : 'normal'}`,
        { id: pair.legacy.id },
      ),
    modern: async (_, pair) =>
      (await official(pair, 'ruler')).modern.act('admin.accounts.reset', { playerId: pair.modern.id, hard }),
    extra: (pair) =>
      together(
        record(pair, 'gracz'),
        journal('gracz', pair),
        readRecord(pair),
        readHoldings(pair),
        takeOutpost('strażnica', pair),
      ),
  })
restart('reset postaci: zwykły', false)
restart('reset postaci: karny', true)
restart('reset postaci: zwykły, więzień', false, {
  state: { ...VETERAN, player: { ...VETERAN.player, location: 'jail' } },
  accepted: { location: 'w PHP zostaje w lochach bez wyroku, więc nie ma jak z nich wyjść' },
})

// --- kaplica --------------------------------------------------------------------------------------------

type Person = 'groom' | 'bride' | 'rival'
interface Couple {
  proposer: Person
  partner: Person
  confirmed?: boolean
  dated?: boolean
  married?: boolean
}
const PEOPLE = ['groom', 'bride', 'rival'] as const
const WEDDING = new Date('2030-06-15T12:30:00Z')
const crew = async (pair: Pair) => ({
  groom: await official(pair, 'groom'),
  bride: await official(pair, 'bride'),
  rival: await official(pair, 'rival'),
})
async function putCouples(pair: Pair, couples: Couple[]): Promise<void> {
  const people = await crew(pair)
  for (const [name, person] of Object.entries(people)) {
    await place(person, { player: { gender: name === 'groom' ? 'male' : 'female' } })
  }
  await place(await official(pair, 'priest'))
  const old = PEOPLE.map((name) => people[name].legacy.id).join()
  const now = PEOPLE.map((name) => people[name].modern.id)
  const { brokenEngagements, marriages, settings } = schema
  await legacyRun(
    [
      `DELETE FROM marriages WHERE player_1 IN (${old}) OR player_2 IN (${old})`,
      `UPDATE statistics SET engagements_canceled=0 WHERE id IN (${old})`,
      "UPDATE settings SET value=NULL WHERE setting='current_marriage'",
      ...couples.map(({ proposer, partner, confirmed, dated, married }) =>
        insert('marriages', {
          player_1: people[proposer].legacy.id,
          player_2: people[partner].legacy.id,
          player_1_confirmation: 1,
          player_2_confirmation: Number(!!confirmed),
          marriage_active: Number(!!married),
          marriage_time: dated ? '2030-06-15 14:30:00' : 0,
        }),
      ),
    ].join(';'),
  )
  await modernDb
    .delete(marriages)
    .where(or(inArray(marriages.proposerId, now), inArray(marriages.partnerId, now)))
  await modernDb.delete(brokenEngagements).where(inArray(brokenEngagements.playerId, now))
  await modernDb.delete(settings).where(eq(settings.key, 'currentMarriage'))
  for (const { proposer, partner, confirmed, dated, married } of couples) {
    await modernDb.insert(marriages).values({
      proposerId: people[proposer].modern.id,
      partnerId: people[partner].modern.id,
      confirmedAt: confirmed ? new Date() : null,
      weddingAt: dated ? WEDDING : null,
      marriedAt: married ? new Date() : null,
    })
  }
}
async function readCouples(pair: Pair): Promise<Extra> {
  const people = await crew(pair)
  const { brokenEngagements, marriages } = schema
  const describe = (
    broken: Map<number, number>,
    rows: { from: number; to: number; stage: string; date: string }[],
    id: (person: Pair) => number,
  ) => {
    const nameOf = (wanted: number) => PEOPLE.find((name) => id(people[name]) === wanted)
    return {
      ...Object.fromEntries(
        rows.map(({ from, to, stage, date }) => [`${nameOf(from)} → ${nameOf(to)}`, `${stage} ${date}`]),
      ),
      ...Object.fromEntries(
        PEOPLE.map((name) => [`${name}: zerwane zaręczyny`, broken.get(id(people[name])) ?? 0]),
      ),
    }
  }
  const old = PEOPLE.map((name) => people[name].legacy.id).join()
  const now = PEOPLE.map((name) => people[name].modern.id)
  const couples = await legacyRows<Record<string, never>>(
    `SELECT * FROM marriages WHERE player_1 IN (${old}) OR player_2 IN (${old})`,
  )
  const statistics = await legacyRows<{ id: number; n: number }>(
    `SELECT id, engagements_canceled AS n FROM statistics WHERE id IN (${old})`,
  )
  const modernCouples = await modernDb
    .select()
    .from(marriages)
    .where(or(inArray(marriages.proposerId, now), inArray(marriages.partnerId, now)))
  const [ceremony] = await legacyRows<{ value: string | null }>(
    "SELECT value FROM settings WHERE setting='current_marriage'",
  )
  const ceremonies = await modernDb.$count(schema.settings, eq(schema.settings.key, 'currentMarriage'))
  const broken = await modernDb
    .select()
    .from(brokenEngagements)
    .where(inArray(brokenEngagements.playerId, now))
  const stage = (confirmed: boolean, married: boolean) =>
    married ? 'małżeństwo' : confirmed ? 'narzeczeni' : 'oświadczyny'
  return together(
    {
      legacy: describe(
        new Map(statistics.map(({ id, n }) => [id, n])),
        couples.map((row) => ({
          from: row.player_1!,
          to: row.player_2!,
          stage: stage(!!row.player_2_confirmation, !!row.marriage_active),
          date: String(row.marriage_time).startsWith('0000')
            ? 'bez terminu'
            : String(row.marriage_time).slice(0, 16),
        })),
        (person) => person.legacy.id,
      ),
      modern: describe(
        new Map(broken.map((row) => [row.playerId, row.count])),
        modernCouples.map((row) => ({
          from: row.proposerId,
          to: row.partnerId,
          stage: stage(!!row.confirmedAt, !!row.marriedAt),
          date: row.weddingAt
            ? row.weddingAt.toLocaleString('sv-SE', { timeZone: 'Europe/Warsaw' }).slice(0, 16)
            : 'bez terminu',
        })),
        (person) => person.modern.id,
      ),
    },
    {
      legacy: { 'trwa ceremonia': Number(!!ceremony!.value) },
      modern: { 'trwa ceremonia': ceremonies },
    },
    ...PEOPLE.map((name) => journal(name, people[name])),
    journal('kapłan', await official(pair, 'priest')),
  )
}
const chapel = (rest: Omit<Scenario, 'state' | 'before' | 'extra'> & { couples?: Couple[] }) =>
  scenario({
    ...rest,
    state: {},
    serial: true,
    before: (pair) => putCouples(pair, rest.couples ?? []),
    extra: readCouples,
  })
const propose = (
  name: string,
  from: Person,
  to: Person,
  rest: Partial<Scenario> & { couples?: Couple[] } = {},
) =>
  chapel({
    ...rest,
    name,
    legacy: async (_, pair) => {
      const people = await crew(pair)
      return people[from].legacy.open('chapel.php?step=add', { id: people[to].legacy.id })
    },
    modern: async (_, pair) => {
      const people = await crew(pair)
      return people[from].modern.act('chapel.propose', { playerId: people[to].modern.id })
    },
  })
const PROPOSED: Couple = { proposer: 'groom', partner: 'bride' }
const ENGAGED: Couple = { ...PROPOSED, confirmed: true }
propose('kaplica: oświadczyny', 'groom', 'bride')
propose('kaplica: oświadczyny przyjęte', 'bride', 'groom', { couples: [PROPOSED] })
propose('kaplica: ta sama płeć', 'bride', 'rival', { refused: true })
propose('kaplica: ponowne oświadczyny tej samej osobie', 'groom', 'bride', {
  couples: [PROPOSED],
  refused: true,
})
propose('kaplica: oświadcza się już komuś innemu', 'groom', 'rival', { couples: [PROPOSED], refused: true })
propose('kaplica: oświadczyny osobie, która czeka na innego', 'groom', 'rival', {
  couples: [
    { proposer: 'rival', partner: 'groom' },
    { proposer: 'bride', partner: 'groom' },
  ],
})
propose('kaplica: oświadczyny narzeczonej', 'rival', 'groom', { couples: [ENGAGED], refused: true })
propose('kaplica: wybranka jeszcze nie odpowiedziała innemu', 'bride', 'groom', {
  couples: [{ proposer: 'groom', partner: 'rival' }],
  refused: true,
})

const cancel = (name: string, by: Person, couple?: Couple) =>
  chapel({
    name,
    couples: couple && [couple],
    refused: !couple || (by === couple.partner && !couple.confirmed),
    legacy: async (_, pair) => (await crew(pair))[by].legacy.open('chapel.php?step=cancel'),
    modern: async (_, pair) => (await crew(pair))[by].modern.act('chapel.cancel'),
  })
cancel('kaplica: odwołane oświadczyny bez odpowiedzi', 'groom', PROPOSED)
cancel('kaplica: narzeczony zrywa', 'groom', ENGAGED)
cancel('kaplica: narzeczona zrywa', 'bride', { ...ENGAGED, dated: true })
cancel('kaplica: wybranka odwołuje cudze oświadczyny', 'bride', PROPOSED)
cancel('kaplica: nie ma czego odwołać', 'groom')

const priestly = (
  name: string,
  couple: Couple,
  page: (first: number, second: number) => [string, Form?],
  act: string,
  input: (id: number) => Record<string, unknown>,
  rest: Partial<Scenario> = {},
) =>
  chapel({
    ...rest,
    name,
    couples: [couple],
    legacy: async (_, pair) => {
      const people = await crew(pair)
      const [address, form] = page(people[couple.proposer].legacy.id, people[couple.partner].legacy.id)
      return (await official(pair, 'priest')).legacy.open(address, form)
    },
    modern: async (_, pair) => {
      const people = await crew(pair)
      const { marriages } = schema
      const [row] = await modernDb
        .select()
        .from(marriages)
        .where(eq(marriages.proposerId, people[couple.proposer].modern.id))
      return (await official(pair, 'priest')).modern.act(act, input(row!.id))
    },
  })
priestly(
  'kaplica: kapłan wyznacza termin',
  ENGAGED,
  (first, second) => [
    'chapel.php?step=panel',
    {
      player_1: first,
      player_2: second,
      Date_Day: 15,
      Date_Month: 6,
      Date_Year: 2030,
      Time_Hour: 14,
      Time_Minute: 30,
    },
  ],
  'chapel.setDate',
  (id) => ({ id, weddingAt: WEDDING.toISOString() }),
)
priestly(
  'kaplica: kapłan odwołuje ślub',
  { ...ENGAGED, dated: true },
  (first, second) => [`chapel.php?step=panel&delete=${first}_${second}`],
  'chapel.removeCouple',
  (id) => ({ id }),
)

const wedding = (name: string, couple: Couple, rest: Partial<Scenario> = {}) =>
  chapel({
    ...rest,
    name,
    couples: [couple],
    async legacy(_, pair) {
      const people = await crew(pair)
      return (await official(pair, 'priest')).legacy.open('chapel.php?step=chapel', {
        start: 'Rozpocznij',
        player_1: people[couple.proposer].legacy.id,
        player_2: people[couple.partner].legacy.id,
      })
    },
    async modern(_, pair) {
      const people = await crew(pair)
      const { marriages } = schema
      const [row] = await modernDb
        .select()
        .from(marriages)
        .where(eq(marriages.proposerId, people[couple.proposer].modern.id))
      return (await official(pair, 'priest')).modern.act('chapel.startCeremony', { id: row!.id })
    },
  })
// Samej przysięgi nie ma z czym porównać: rozmowa w kaplicy kończy się w PHP błędem krytycznym.
wedding('kaplica: początek ceremonii', { ...ENGAGED, dated: true })
wedding('kaplica: początek ceremonii bez wyznaczonego terminu', ENGAGED)
wedding('kaplica: ceremonia bez zgody wybranki', PROPOSED, { refused: true })

// --- tawerna --------------------------------------------------------------------------------------------

/** Rozmowa w izbie: kto i co powiedział, bez podpowiedzi, które PHP szepcze graczowi zamiast odmowy. */
async function readTalk(pair: Pair): Promise<Extra> {
  const ruler = await official(pair, 'ruler')
  // Imię władcy zaczyna się od imienia gracza, więc trzeba je zamienić pierwsze.
  const people = [
    { name: 'władca', legacy: ruler.legacy, modern: ruler.modern },
    { name: 'gracz', legacy: pair.legacy, modern: pair.modern },
  ]
  const plain = (text: string) => text.replace(/<[^>]*>/g, '').trim()
  /** Zamiast imion i numerów role osób; interpunkcja w odpowiedziach karczmarza jest poprawiona. */
  const neutral = (body: string, game: 'legacy' | 'modern') =>
    people
      .reduce((text, person) => {
        const { id, name } = person[game]
        return text.replaceAll(name, person.name).replaceAll(String(id), person.name)
      }, body)
      .replace(/[,:.!]/g, '')
      .replace(/\s+/g, ' ')
      .trim()
  const describe = (rows: { who: string; to: string; body: string }[]) =>
    Object.fromEntries(
      rows.map(({ who, to, body }, index) => [`wypowiedź ${index + 1}`, `${who}${to}: ${body}`]),
    )
  const old = await legacyRows<{ sender: string; senderid: number; ownerid: number; text: string }>(
    "SELECT * FROM chat WHERE room='izba' AND sender!='' ORDER BY id",
  )
  const { chatMessages } = schema
  const now = await modernDb
    .select()
    .from(chatMessages)
    .where(eq(chatMessages.room, 'izba'))
    .orderBy(chatMessages.id)
  return {
    legacy: describe(
      old.map(({ sender, ownerid, text }) => ({
        who: people.find(({ legacy }) => legacy.name === plain(sender))?.name ?? plain(sender),
        to: ownerid ? ` do ${people.find(({ legacy }) => legacy.id === ownerid)?.name}` : '',
        body: neutral(plain(text), 'legacy'),
      })),
    ),
    modern: describe(
      now.map(({ speaker, senderId, recipientId, body }) => ({
        who: speaker ?? people.find(({ modern }) => modern.id === senderId)?.name ?? '',
        to: recipientId ? ` do ${people.find(({ modern }) => modern.id === recipientId)?.name}` : '',
        body: neutral(body, 'modern'),
      })),
    ),
  }
}
interface Speech extends Partial<Scenario> {
  /** Treść wypowiedzi; do dyspozycji jest numer drugiej osoby. */
  text: (other: number) => string
  by?: 'gracz' | 'władca'
  bans?: ChatBan[]
}
const talk = (name: string, { text, by = 'gracz', bans, ...rest }: Speech) =>
  scenario({
    ...rest,
    name,
    state: {},
    serial: true,
    async before(pair) {
      await official(pair, 'ruler')
      await arrange(pair)
      await clearRecord(pair, { bans })
      await legacyRun('DELETE FROM chat; DELETE FROM chat_users')
      await modernDb.delete(schema.chatMessages)
    },
    async legacy(player, pair) {
      const ruler = (await official(pair, 'ruler')).legacy
      const [speaker, other] = by === 'gracz' ? [player, ruler] : [ruler, player]
      // Strona odświeża się w tle i nie odpowiada na wysłaną wiadomość.
      await speaker.open('chatmsgs.php?room=izba', { msg: text(other.id) }).catch((error: Error) => {
        if (!error.message.endsWith('pusta strona')) throw error
      })
    },
    async modern(player, pair) {
      const ruler = (await official(pair, 'ruler')).modern
      const [speaker, other] = by === 'gracz' ? [player, ruler] : [ruler, player]
      return speaker.act('chat.say', { room: 'izba', text: text(other.id) })
    },
    extra: (pair) => together(readTalk(pair), readRecord(pair), journal('gracz', pair)),
  })
talk('tawerna: wypowiedź', { text: () => 'Dobry wieczór wszystkim' })
talk('tawerna: szept', { text: (id) => `!w ${id} spotkajmy się w lesie` })
talk('tawerna: szept do nieistniejącej osoby', { text: () => '!w 999999 halo', refused: true })
talk('tawerna: zamówienie dla kogoś', { text: (id) => `Karczmarzu piwo dla ${id}` })
talk('tawerna: kolejka dla wszystkich', { text: () => 'Karczmarzu piwo dla wszystkich!' })
talk('tawerna: karczmarz pomija zwykłą zaczepkę', { text: () => 'Karczmarzu, co słychać?' })
talk('tawerna: zakaz miejscowy ucisza gracza', {
  text: () => 'Halo',
  bans: [{ room: 'izba', resets: 2 }],
  refused: true,
})
talk('tawerna: zakaz z piwnicy nie obowiązuje w izbie', {
  text: () => 'Halo',
  bans: [{ room: 'piwnica', resets: 2 }],
})
talk('tawerna: gracz nie wyrzuca innych', { text: (id) => `!ban ${id} 3 krzyki`, refused: true })
talk('tawerna: wyrzucenie gracza', { by: 'władca', text: (id) => `!ban ${id} 3 krzyki` })
talk('tawerna: cudzym głosem', { by: 'władca', text: () => '!bot Bard Śpiewam!' })
talk('tawerna: sprzątanie', { by: 'władca', text: () => '!clear' })
talk('tawerna: odwołanie zakazu', {
  by: 'władca',
  text: (id) => `!unban ${id}`,
  bans: [
    { room: 'izba', resets: 2 },
    { room: null, resets: 5 },
  ],
})

// --- poczta -------------------------------------------------------------------------------------------

/** Skrzynki obu stron: ile listów, ile nowych. */
async function readMail(pair: Pair): Promise<Extra> {
  const other = await companion(pair)
  const { mailCopies, mailMessages, mailThreads } = schema
  const found: Extra = { legacy: {}, modern: {} }
  for (const [who, person] of [
    ['nadawca', pair],
    ['odbiorca', other],
  ] as const) {
    const id = person.legacy.id
    const [row] = await legacyRows<{ held: number; fresh: number; official: number }>(`SELECT
      COUNT(*) AS held, SUM(receiver=${id} AND receiverstatus='U') AS fresh, SUM(subject LIKE '[Urz%') AS official
      FROM mail WHERE (sender=${id} AND senderstatus!='D') OR (receiver=${id} AND receiverstatus!='D')`)
    const copies = await modernDb
      .select({ readAt: mailCopies.readAt, official: mailThreads.official })
      .from(mailCopies)
      .innerJoin(mailMessages, eq(mailMessages.id, mailCopies.messageId))
      .innerJoin(mailThreads, eq(mailThreads.id, mailMessages.threadId))
      .where(eq(mailCopies.ownerId, person.modern.id))
    const tally = (held: number, fresh: number, official: number) => ({
      [`${who}: listy`]: held,
      [`${who}: nowe listy`]: fresh,
      [`${who}: listy urzędowe`]: official,
    })
    Object.assign(found.legacy, tally(Number(row!.held), Number(row!.fresh ?? 0), Number(row!.official ?? 0)))
    Object.assign(
      found.modern,
      tally(
        copies.length,
        copies.filter((copy) => !copy.readAt).length,
        copies.filter((copy) => copy.official).length,
      ),
    )
  }
  return found
}
type LetterStatus = 'U' | 'R' | 'S' | 'D'
interface Letter {
  /** Kto pisał: bohater scenariusza czy jego znajomy. */
  mine: boolean
  sender: LetterStatus
  receiver: LetterStatus
  daysAgo?: number
}
async function putMail(pair: Pair, letters: Letter[] = [], blocked = false): Promise<void> {
  const other = await companion(pair)
  await place(other)
  const [me, them] = [pair.legacy.id, other.legacy.id]
  await legacyRun(
    [
      `DELETE FROM mail WHERE sender IN (${me}, ${them}) OR receiver IN (${me}, ${them})`,
      `DELETE FROM ban_mail WHERE owner IN (${me}, ${them})`,
      ...(blocked ? [insert('ban_mail', { owner: them, id: me })] : []),
      ...letters.map(
        ({ mine, sender, receiver, daysAgo = 0 }, index) =>
          `INSERT INTO mail (sender, receiver, senderstatus, receiverstatus, subject, body, date) VALUES
            (${mine ? me : them}, ${mine ? them : me}, '${sender}', '${receiver}', 'List ${index}', 'treść',
             NOW() - INTERVAL ${daysAgo * 24} HOUR)`,
      ),
    ].join(';'),
  )
  const { mailBlocks, mailCopies, mailMessages, mailThreads } = schema
  const both = [pair.modern.id, other.modern.id]
  await modernDb.delete(mailCopies).where(inArray(mailCopies.ownerId, both))
  await modernDb.delete(mailBlocks).where(inArray(mailBlocks.ownerId, both))
  if (blocked)
    await modernDb.insert(mailBlocks).values({ ownerId: other.modern.id, blockedId: pair.modern.id })
  for (const { mine, sender, receiver, daysAgo = 0 } of letters) {
    const [senderId, recipientId] = mine ? both : [...both].reverse()
    const [thread] = await modernDb.insert(mailThreads).values({ subject: 'List' }).returning()
    const createdAt = new Date(Date.now() - daysAgo * 24 * 3600_000)
    const [message] = await modernDb
      .insert(mailMessages)
      .values({ threadId: thread!.id, senderId, recipientId, body: 'treść', createdAt })
      .returning()
    const copies = [
      { ownerId: senderId!, status: sender },
      { ownerId: recipientId!, status: receiver },
    ].filter(({ status }) => status !== 'D')
    if (!copies.length) continue
    await modernDb.insert(mailCopies).values(
      copies.map(({ ownerId, status }) => ({
        messageId: message!.id,
        ownerId,
        readAt: status === 'U' ? null : new Date(),
        saved: status === 'S',
      })),
    )
  }
}
const letter = (name: string, { blocked = false, official: urgent = false, refused = false }) =>
  scenario({
    name,
    refused,
    state: {},
    before: (pair) => putMail(pair, [], blocked),
    legacy: async (player, pair) =>
      player.open('mail.php?step=send', {
        to: (await companion(pair)).legacy.id,
        subject: 'Pytanie',
        body: 'Czy masz chwilę?',
        ...(urgent ? { official: 'on' } : {}),
      }),
    modern: async (player, pair) =>
      player.act('mail.send', {
        to: (await companion(pair)).modern.id,
        subject: 'Pytanie',
        body: 'Czy masz chwilę?',
        official: urgent,
      }),
    extra: readMail,
  })
letter('poczta: list', {})
letter('poczta: list do kogoś, kto blokuje nadawcę', { blocked: true, refused: true })
letter('poczta: list urzędowy do zwykłego gracza', { official: true })
letter('poczta: list urzędowy nie omija blokady zwykłego gracza', {
  blocked: true,
  official: true,
  refused: true,
})

/** Po jednym liście w każdym możliwym stanie; `U` ma tylko odbiorca. */
const everyLetter = (daysAgo: number): Letter[] =>
  [true, false].flatMap((mine) =>
    (['R', 'S', 'D'] as const).flatMap((sender) =>
      (['U', 'R', 'S', 'D'] as const)
        .filter((receiver) => sender !== 'D' || receiver !== 'D')
        .map((receiver) => ({ mine, sender, receiver, daysAgo })),
    ),
  )
scenario({
  name: 'poczta: czyszczenie skrzynki',
  state: {},
  before: (pair) => putMail(pair, everyLetter(0)),
  // Strona robi swoje bez słowa.
  legacy: (player) =>
    player.open('mail.php?step=clear').catch((error: Error) => {
      if (!error.message.endsWith('pusta strona')) throw error
    }),
  modern: (player) => player.act('mail.clear'),
  extra: readMail,
})

// --- zmiana dnia ----------------------------------------------------------------------------------------

const reset = (kind: 'small' | 'main'): Pick<Scenario, 'legacy' | 'modern' | 'serial'> => ({
  serial: true,
  legacy: () => legacyReset(kind),
  modern: () => modernReset(kind),
})
for (const [label, days] of [
  ['młodsza niż trzy tygodnie', 20.9],
  ['starsza niż trzy tygodnie', 21.1],
] as const) {
  scenario({
    name: `zmiana dnia: poczta ${label}`,
    ...reset('main'),
    state: {},
    before: (pair) => putMail(pair, everyLetter(days)),
    extra: readMail,
  })
}

/** Wpisy w dzienniku: rodzaj w PHP, dni temu; `S` to wpis zapisany, a `E` raport szpiega. */
const ENTRIES = [
  ['O', 1],
  ['O', 21],
  ['O', 22],
  ['S', 40],
  ['E', 2],
  ['E', 3],
  ['E', 4],
  ['R', 22],
] as const
const CATEGORIES = { O: 'other', S: 'other', E: 'espionage', R: 'staff' } as const
scenario({
  name: 'zmiana dnia: porządki w dzienniku',
  ...reset('main'),
  state: {},
  async before({ legacy, modern }) {
    const noon = (days: number) => `DATE(NOW()) - INTERVAL ${days} DAY + INTERVAL 12 HOUR`
    await legacyRun(
      [
        `DELETE FROM log WHERE owner=${legacy.id}`,
        ...ENTRIES.map(
          ([type, days]) =>
            `INSERT INTO log (owner, log, czas, type) VALUES (${legacy.id}, '${type}${days}', ${noon(days)}, '${type}')`,
        ),
      ].join(';'),
    )
    await modernDb.delete(schema.logEntries).where(eq(schema.logEntries.playerId, modern.id))
    const today = new Date().toLocaleDateString('sv-SE', { timeZone: 'Europe/Warsaw' })
    await modernDb.insert(schema.logEntries).values(
      ENTRIES.map(([type, days]) => ({
        playerId: modern.id,
        body: `${type}${days}`,
        category: CATEGORIES[type],
        saved: type === 'S',
        createdAt: new Date(Date.parse(`${today}T11:00:00Z`) - days * 24 * 3600_000),
      })),
    )
  },
  async extra({ legacy, modern }) {
    const names = ENTRIES.map(([type, days]) => `${type}${days}`)
    const present = (bodies: string[]) =>
      Object.fromEntries(names.map((name) => [`wpis ${name}`, Number(bodies.includes(name))]))
    const old = await legacyRows<{ log: string }>(`SELECT log FROM log WHERE owner=${legacy.id}`)
    const now = await modernDb
      .select()
      .from(schema.logEntries)
      .where(eq(schema.logEntries.playerId, modern.id))
    return { legacy: present(old.map(({ log }) => log)), modern: present(now.map(({ body }) => body)) }
  },
})

/** Dni nieobecności gracza, który zamroził konto. */
const ABSENCE = 30
async function readAbsence({ legacy, modern }: Pair): Promise<Extra> {
  const describe = (frozen: number, seenAt: number) => ({
    'dni zamrożenia': frozen,
    'dni nieobecności': Math.round((Date.now() - seenAt) / 86_400_000),
  })
  const [old] = await legacyRows<{ freeze: number; lpv: number }>(
    `SELECT \`freeze\`, lpv FROM players WHERE id=${legacy.id}`,
  )
  const [now] = await modernDb.select().from(schema.players).where(eq(schema.players.id, modern.id))
  return {
    legacy: describe(old!.freeze, old!.lpv * 1000),
    modern: describe(now!.frozenDays, now!.lastSeenAt!.getTime()),
  }
}
for (const kind of ['small', 'main'] as const) {
  scenario({
    name: `reset ${kind}: zakazy w tawernie`,
    ...reset(kind),
    state: {},
    async before(pair) {
      await arrange(pair)
      await clearRecord(pair, {
        bans: [
          { room: null, resets: 1 },
          { room: 'izba', resets: 2 },
        ],
      })
    },
    extra: readRecord,
  })
  scenario({
    name: `reset ${kind}: zamrożone konto`,
    ...reset(kind),
    state: { player: { hp: 3, energy: 1, deity: 'yala', faith: 5 } },
    async before(pair) {
      await arrange(pair, { frozen: 2 })
      await legacyRun(
        `UPDATE players SET lpv=UNIX_TIMESTAMP() - ${ABSENCE * 86_400} WHERE id=${pair.legacy.id}`,
      )
      await modernDb
        .update(schema.players)
        .set({ lastSeenAt: new Date(Date.now() - ABSENCE * 86_400_000) })
        .where(eq(schema.players.id, pair.modern.id))
    },
    extra: readAbsence,
  })
}

// --- osiągnięcia ------------------------------------------------------------------------------------------

const ACHIEVEMENTS = ['general', 'others', 'prof', 'skills', 'stats']
async function readAchievements({ legacy, modern }: Pair): Promise<Extra> {
  const old = await Promise.all(
    ACHIEVEMENTS.map((name) => legacyRows(`SELECT * FROM achievment_${name} WHERE id=${legacy.id}`)),
  )
  const earned = old.flatMap(([row]) =>
    Object.entries(row ?? {}).filter(([key, date]) => key !== 'id' && date !== null),
  )
  const { playerAchievements } = schema
  const now = await modernDb
    .select()
    .from(playerAchievements)
    .where(eq(playerAchievements.playerId, modern.id))
  const label = (key: string) => [`osiągnięcie ${key}`, 1] as const
  return {
    legacy: Object.fromEntries(earned.map(([key]) => label(key))),
    modern: Object.fromEntries(now.map(({ key }) => label(key))),
  }
}
const award = (
  name: string,
  kind: 'small' | 'main',
  player: Partial<State['player']>,
  counters: {
    reputation?: number
    astralMonstersKilled?: number
    astralComponentsCreated?: number
    broken?: number
  } = {},
) =>
  scenario({
    name,
    ...reset(kind),
    state: { player },
    async before(pair) {
      const { astralMonstersKilled = 0, astralComponentsCreated = 0, broken = 0, reputation } = counters
      await arrange(pair)
      await clearRecord(pair, { reputation })
      const { brokenEngagements, playerAchievements, playerStatistics } = schema
      const playerId = pair.modern.id
      await legacyRun(
        [
          ...ACHIEVEMENTS.map((table) => `DELETE FROM achievment_${table} WHERE id=${pair.legacy.id}`),
          `UPDATE statistics SET engagements_canceled=${broken}, astralMonstersKilled=${astralMonstersKilled},
            astralComponentsCreated=${astralComponentsCreated} WHERE id=${pair.legacy.id}`,
        ].join(';'),
      )
      for (const table of [brokenEngagements, playerAchievements, playerStatistics]) {
        await modernDb.delete(table).where(eq(table.playerId, playerId))
      }
      await modernDb.insert(brokenEngagements).values({ playerId, count: broken })
      await modernDb.insert(playerStatistics).values([
        { playerId, key: 'astralMonstersKilled', value: astralMonstersKilled },
        { playerId, key: 'astralComponentsCreated', value: astralComponentsCreated },
      ])
    },
    // Przy zmianie dnia do dziennika trafiają też losowe wieści z krainy.
    extra: (pair) =>
      kind === 'main' ? readAchievements(pair) : together(readAchievements(pair), journal('gracz', pair)),
  })
award('osiągnięcia: tuż przed progami wieku i siły', 'main', { age: 99, strength: 99.999, level: 9, wins: 9 })
award('osiągnięcia: tuż po progach', 'small', { age: 100, strength: 100, level: 10, wins: 10, smithing: 50 })
award(
  'osiągnięcia: mistrz wszystkiego',
  'small',
  {
    age: 5000,
    level: 500,
    wins: 100_000,
    strength: 100_000,
    agility: 100_000,
    intelligence: 100_000,
    willpower: 100_000,
    speed: 100_000,
    endurance: 100_000,
    attack: 9999,
    shooting: 9999,
    magic: 9999,
    dodge: 9999,
    leadership: 9999,
    smithing: 9999,
    fletching: 9999,
    jewelling: 9999,
    alchemy: 9999,
    smelting: 9999,
    mining: 9999,
    lumberjacking: 9999,
    herbalism: 9999,
    breeding: 9999,
    robbery: 9999,
    espionage: 9999,
  },
  { reputation: 1_000_000, astralMonstersKilled: 14, astralComponentsCreated: 25, broken: 1 },
)

// --- Hala Zgromadzeń ---------------------------------------------------------------------------------------

interface PollState {
  days: number
  /** Kto już oddał głos: bohater scenariusza, jego znajomy. */
  votes?: ('hero' | 'friend')[]
}
const OPTIONS = ['Tak', 'Nie'] as const
/** Frekwencja nie do pobicia. */
const OLD_RECORD = 99
async function putPolls(pair: Pair, states: PollState[], turnout = 0): Promise<void> {
  const friend = await companion(pair)
  await place(friend)
  const { polls, pollOptions, pollVotes, settings } = schema
  await modernDb.delete(polls)
  await modernDb.delete(settings).where(eq(settings.key, 'pollTurnoutRecord'))
  if (turnout) {
    await modernDb
      .insert(settings)
      .values({ key: 'pollTurnoutRecord', value: { percent: turnout, at: '2012-01-01' } })
  }
  const queries = [
    'DELETE FROM polls',
    "DELETE FROM toVisit WHERE type='poll'",
    `UPDATE settings SET value='${turnout}' WHERE setting='polls_record'`,
  ]
  for (const [index, { days, votes = [] }] of states.entries()) {
    const id = index + 1
    const latest = id === states.length
    queries.push(
      insert('polls', { id, poll: `Pytanie ${id}`, votes: -1, days }),
      ...OPTIONS.map((poll, position) => insert('polls', { id, poll, votes: position ? 0 : votes.length })),
    )
    // Kto nie głosował, ma w PHP ankietę na liście miejsc do odwiedzenia.
    for (const [name, person] of [
      ['hero', pair],
      ['friend', friend],
    ] as const) {
      if (latest && !votes.includes(name)) {
        queries.push(insert('toVisit', { userId: person.legacy.id, type: 'poll', element: '' }))
      }
    }
    const [poll] = await modernDb
      .insert(polls)
      .values({ question: `Pytanie ${id}`, daysLeft: days })
      .returning()
    const options = await modernDb
      .insert(pollOptions)
      .values(OPTIONS.map((label, position) => ({ pollId: poll!.id, label, position })))
      .returning()
    for (const name of votes) {
      const playerId = (name === 'hero' ? pair : friend).modern.id
      await modernDb.insert(pollVotes).values({ pollId: poll!.id, optionId: options[0]!.id, playerId })
    }
  }
  await legacyRun(queries.join(';'))
}
/** Obie krainy mają różną liczbę mieszkańców, więc rekord frekwencji opisuje liczba głosów, która go dała. */
async function readPolls(): Promise<Extra> {
  const { polls, pollOptions, pollVotes, players, settings } = schema
  const describe = (
    residents: number,
    turnout: number,
    rows: { days: number; members: number | null; votes: number[] }[],
  ) => ({
    'rekord frekwencji w głosach': turnout === OLD_RECORD ? 'dawny' : Math.round((turnout * residents) / 100),
    ankiety: rows.length,
    ...Object.fromEntries(
      rows.flatMap(({ days, members, votes }, index) => [
        [`ankieta ${index + 1}: dni`, days],
        [`ankieta ${index + 1}: mieszkańcy`, members ? (members === residents ? 'wszyscy' : members) : 0],
        ...votes.map((count, option) => [`ankieta ${index + 1}: głosy na ${option + 1}`, count]),
      ]),
    ),
  })
  const [counted] = await legacyRows<{ n: number }>('SELECT COUNT(*) AS n FROM players')
  const [best] = await legacyRows<{ value: string }>(
    "SELECT value FROM settings WHERE setting='polls_record'",
  )
  const old = await legacyRows<{ id: number; votes: number; days: number; members: number }>(
    'SELECT * FROM polls ORDER BY id',
  )
  const now = await modernDb.select().from(polls).orderBy(polls.id)
  const options = await modernDb.select().from(pollOptions).orderBy(pollOptions.position)
  const [record] = await modernDb.select().from(settings).where(eq(settings.key, 'pollTurnoutRecord'))
  const votes = await modernDb.select().from(pollVotes)
  return {
    legacy: describe(
      Number(counted!.n),
      Number(best!.value),
      old
        .filter((row) => row.votes === -1)
        .map(({ id, days, members }) => ({
          days,
          members,
          votes: old.filter((row) => row.id === id && row.votes >= 0).map((row) => row.votes),
        })),
    ),
    modern: describe(
      await modernDb.$count(players),
      (record?.value as { percent: number } | undefined)?.percent ?? 0,
      now.map(({ id, daysLeft, members }) => ({
        days: daysLeft,
        members,
        votes: options
          .filter((option) => option.pollId === id)
          .map((option) => votes.filter((vote) => vote.optionId === option.id).length),
      })),
    ),
  }
}
const poll = (
  name: string,
  states: PollState[],
  rest: Pick<Scenario, 'legacy' | 'modern' | 'extra'> & { refused?: boolean; turnout?: number },
) =>
  scenario({
    extra: async (pair) =>
      together(readPolls(), journal('gracz', pair), journal('znajomy', await companion(pair))),
    ...rest,
    name,
    state: {},
    serial: true,
    async before(pair) {
      await official(pair, 'ruler')
      await putPolls(pair, states, rest.turnout)
    },
  })
const announce: Pick<Scenario, 'legacy' | 'modern'> = {
  async legacy(_, pair) {
    const { legacy } = await official(pair, 'ruler')
    const [last] = await legacyRows<{ id: number | null }>('SELECT MAX(id) AS id FROM polls')
    await legacy.open('admin.php?view=poll&step=second', { question: 'Kto lepszy?', amount: 2, days: 4 })
    return legacy.open('admin.php?view=poll&step=add', {
      pid: Number(last!.id ?? 0) + 1,
      amount: 2,
      answer0: 'Elfy',
      answer1: 'Gnomy',
    })
  },
  modern: async (_, pair) =>
    (await official(pair, 'ruler')).modern.act('polls.create', {
      question: 'Kto lepszy?',
      days: 4,
      options: ['Elfy', 'Gnomy'],
    }),
}
poll('ankiety: pierwsza', [], announce)
poll('ankiety: nowa zastępuje trwającą', [{ days: 3, votes: ['friend'] }], announce)
const vote: Pick<Scenario, 'legacy' | 'modern'> = {
  legacy: (player) => player.open('polls.php?action=vote&poll=1', { answer: 'Tak' }),
  async modern(player) {
    const { pollOptions } = schema
    const [option] = await modernDb.select().from(pollOptions).where(eq(pollOptions.label, 'Tak')).limit(1)
    return player.act('polls.vote', { optionId: option!.id })
  },
}
poll('ankiety: głos', [{ days: 3, votes: ['friend'] }], vote)
poll('ankiety: drugi głos', [{ days: 3, votes: ['hero'] }], { ...vote, refused: true })
poll('ankiety: głos w poprzedniej ankiecie', [{ days: 3 }, { days: 3 }], { ...vote, refused: true })
for (const [label, states, turnout] of [
  ['trwa dalej', [{ days: 2, votes: ['hero'] }], 0],
  ['ostatni dzień i rekord', [{ days: 1, votes: ['hero', 'friend'] }], 0],
  ['ostatni dzień bez rekordu', [{ days: 1, votes: ['hero'] }], OLD_RECORD],
  ['ostatni dzień poprzedniej ankiety', [{ days: 1, votes: ['hero'] }, { days: 4 }], 0],
] satisfies [string, PollState[], number][]) {
  // Bez dzienników, bo o zmianie dnia trafiają do nich losowe wieści z krainy.
  poll(`ankiety: zmiana dnia, ${label}`, states, { ...reset('main'), extra: readPolls, turnout })
}

// --- plotki --------------------------------------------------------------------------------------------------

/** Plotki czekające w kolejce: przyjęta przez redakcję czy jeszcze nie. */
const gossipQueue = (name: string, accepted: boolean[]) =>
  scenario({
    name,
    ...reset('main'),
    state: {},
    async before() {
      await legacyRun(
        [
          'DELETE FROM news',
          ...accepted.map((ready, index) =>
            insert('news', {
              starter: 1,
              title: `Plotka ${index}`,
              news: '',
              added: ready ? 'Y' : 'N',
              show: 'N',
            }),
          ),
        ].join(';'),
      )
      const { gossip } = schema
      await modernDb.delete(gossip)
      await modernDb.insert(gossip).values(
        accepted.map((ready, index) => ({
          title: `Plotka ${index}`,
          body: '',
          acceptedAt: ready ? new Date() : null,
        })),
      )
    },
    async extra() {
      const { gossip } = schema
      const old = await legacyRows<{ title: string }>("SELECT title FROM news WHERE `show`='Y'")
      const now = await modernDb.select().from(gossip)
      const shown = (titles: string[]) =>
        Object.fromEntries(titles.map((title) => [`ogłoszona: ${title}`, 1]))
      return {
        legacy: shown(old.map(({ title }) => title)),
        modern: shown(now.filter(({ publishedAt }) => publishedAt).map(({ title }) => title)),
      }
    },
  })
gossipQueue('zmiana dnia: ogłoszona jest jedna, najstarsza przyjęta plotka', [false, true, true])
