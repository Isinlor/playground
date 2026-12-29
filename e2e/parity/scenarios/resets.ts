import { eq } from 'drizzle-orm'
import { legacyReset, legacyRows, legacyRun, setLegacyDay } from '../legacy.ts'
import { modernDb, modernReset, schema } from '../modern.ts'
import { type Scenario, scenario } from '../scenario.ts'
import type { CoreState, FullPlayer, ItemState, State } from '../state.ts'

const { getSettings, setSetting } = await import('@orodlin/server/core/settings')

/**
 * Oba resety oczami gracza: zdrowie, mana, energia, wyrok, lokaty, chowańce i towar w sklepach.
 * Reset główny może przynieść losowe zdarzenie, więc powtarza się go kilka razy: zdarzenie to wtedy wyjątek,
 * a puste `events` kończy je po scenariuszu, żeby nie popsuło następnych.
 */
const MAIN_TRIALS = 12

const { jailSentences, players, potionCatalog, ringStock } = schema

interface Confinement {
  duration: number
  /** Łotrzyk, który może obmyślać ucieczkę. */
  canEscape?: boolean
}
interface Circumstances {
  frozenDays?: number
  /** Kreator postaci jeszcze nieukończony. */
  unfinished?: boolean
  jail?: Confinement
}
const arrange =
  ({ frozenDays = 0, unfinished, jail }: Circumstances): NonNullable<Scenario['before']> =>
  async ({ legacy, modern }) => {
    await legacyRun(`DELETE FROM jail WHERE prisoner=${legacy.id}`)
    await legacyRun(
      `UPDATE players SET freeze=${frozenDays}${unfinished ? `, rasa='', klasa=''` : ''} WHERE id=${legacy.id}`,
    )
    await modernDb
      .update(players)
      .set({ frozenDays, ...(unfinished ? { race: null, class: null } : {}) })
      .where(eq(players.id, modern.id))
    if (!jail) return
    const { duration, canEscape = false } = jail
    await legacyRun(
      `INSERT INTO jail (prisoner, duration, base, place, verdict, cost, escape)
       VALUES (${legacy.id}, ${duration}, ${duration}, 'Ardulith', 'próba', 100, ${canEscape ? 1 : 0})`,
    )
    await modernDb.insert(jailSentences).values({
      playerId: modern.id,
      verdict: 'próba',
      duration,
      baseDuration: duration,
      bail: 100,
      arrestedAt: 'ardulith',
      canEscape,
    })
  }
const aftermath: NonNullable<Scenario['extra']> = async ({ legacy, modern }) => {
  const [old] = await legacyRows<Record<string, number>>(
    `SELECT p.freeze, j.duration FROM players p LEFT JOIN jail j ON j.prisoner=p.id WHERE p.id=${legacy.id}`,
  )
  const [now] = await modernDb.select().from(players).where(eq(players.id, modern.id))
  const [sentence] = await modernDb.select().from(jailSentences).where(eq(jailSentences.playerId, modern.id))
  return {
    legacy: { zamrożenie: old!.freeze!, wyrok: old!.duration ?? 0 },
    modern: { zamrożenie: now!.frozenDays, wyrok: sentence?.duration ?? 0 },
  }
}

const worn = (name: string, type: 'ring' | 'cape', power: number): ItemState => ({
  name,
  type,
  power,
  minLevel: 1,
  amount: 1,
  place: 'equipped',
})
const REGALIA = [
  worn('szata adepta', 'cape', 15),
  worn('pierścień nowicjusza inteligencji', 'ring', 3),
  worn('pierścień nowicjusza siły woli', 'ring', 2),
]
const tired: Partial<FullPlayer> = {
  hp: 13,
  maxHp: 101,
  mana: 1,
  energy: 20,
  maxEnergy: 7.35,
  intelligence: 30.4,
  willpower: 25.25,
  faith: 10,
  antidoteDynallca: 5,
  antidoteNutari: 4,
  antidoteIllani: 1,
  resurrectionCharm: 3,
  restedAtHome: true,
}
interface Fate extends Circumstances {
  label: string
  player?: Partial<FullPlayer>
  items?: ItemState[]
}
const fates: Fate[] = [
  { label: 'wojownik', items: REGALIA },
  { label: 'mag w szacie i pierścieniach', player: { class: 'mage' }, items: REGALIA },
  { label: 'mag z samymi pierścieniami', player: { class: 'mage' }, items: REGALIA.slice(1) },
  {
    label: 'mag z pierścieniem siły',
    player: { class: 'mage' },
    items: [worn('pierścień nowicjusza siły', 'ring', 9)],
  },
  { label: 'połówka punktu many', player: { intelligence: 10.25, willpower: 10.25 } },
  { label: 'ateista', player: { deity: null } },
  { label: 'miksturze wskrzeszenia kończy się moc', player: { resurrectionCharm: 1 } },
  { label: 'błogosławieństwo zdrowia', player: { blessing: 'hp', blessingValue: 20 } },
  { label: 'zdrowie już podniesione', player: { blessing: 'hp', blessingValue: 20, hp: 121 } },
  { label: 'martwy', player: { hp: 0 } },
  { label: 'energia przy limicie', player: { energy: 560, maxEnergy: 7.35 } },
  { label: 'energia ponad limitem', player: { energy: 900, maxEnergy: 7 } },
  { label: 'postać bez rasy i klasy', player: { energy: 50, maxEnergy: 0 }, unfinished: true },
  { label: 'konto zamrożone', frozenDays: 3 },
  {
    label: 'konto zamrożone z błogosławieństwem',
    player: { blessing: 'hp', blessingValue: 20, hp: 121 },
    frozenDays: 1,
  },
  { label: 'więzień', player: { location: 'jail' }, jail: { duration: 5 } },
  { label: 'prawie zdrowy więzień', player: { location: 'jail', hp: 95 }, jail: { duration: 5 } },
  {
    label: 'więzień z błogosławieństwem',
    player: { location: 'jail', blessing: 'hp', blessingValue: 20 },
    jail: { duration: 5 },
  },
  {
    label: 'łotrzyk w celi',
    player: { location: 'jail', class: 'rogue' },
    jail: { duration: 5, canEscape: true },
  },
  { label: 'koniec wyroku', player: { location: 'jail' }, jail: { duration: 1 } },
]
for (const kind of ['small', 'main'] as const) {
  for (const { label, player, items = [], ...circumstances } of fates) {
    scenario({
      name: `${kind === 'main' ? 'główny' : 'mały'} reset: ${label}`,
      state: { player: { ...tired, ...player }, items },
      trials: kind === 'main' ? MAIN_TRIALS : 1,
      serial: true,
      events: [],
      before: arrange(circumstances),
      legacy: () => legacyReset(kind),
      modern: () => modernReset(kind),
      extra: aftermath,
    })
  }
}

// --- majątek -----------------------------------------------------------------------------------------------
const familiar = (speciesId: number, extra: Partial<CoreState>): CoreState => ({
  speciesId,
  gender: 'male',
  attack: 10,
  defence: 10,
  speed: 10,
  hp: 30,
  maxHp: 40,
  age: 3,
  rest: 0,
  fights: 0,
  status: 'idle',
  ...extra,
})
const estate: Partial<State> = {
  cores: [
    familiar(1, { rest: 2, fights: 3 }),
    familiar(2, { status: 'arena', fights: 1 }),
    familiar(3, { hp: 0 }),
    familiar(4, { hp: 0, status: 'arena' }),
    familiar(5, { hp: 0, status: 'market', price: 70 }),
    familiar(6, { hp: 0, status: 'outpost' }),
    familiar(7, { status: 'market', price: 90 }),
  ],
  houses: [
    {
      town: 'altara',
      lands: 4,
      rooms: 3,
      bedroom: true,
      wardrobes: 1,
      value: 20,
      buildPoints: 5,
      lodgerMovedOut: true,
    },
  ],
  bankDeposits: [
    { amount: 5000, interest: 10, resetsLeft: 8 },
    { amount: 700, interest: 3, resetsLeft: 2 },
  ],
}
for (const kind of ['small', 'main'] as const) {
  scenario({
    name: `${kind === 'main' ? 'główny' : 'mały'} reset: chowańce, dom i lokaty`,
    state: estate,
    trials: kind === 'main' ? MAIN_TRIALS : 1,
    serial: true,
    events: [],
    legacy: () => legacyReset(kind),
    modern: () => modernReset(kind),
  })
}
scenario({
  name: 'mały reset: wypłata lokaty',
  state: { bankDeposits: [{ amount: 10_001, interest: 7, resetsLeft: 1 }] },
  trials: 250,
  serial: true,
  legacy: () => legacyReset('small'),
  modern: () => modernReset('small'),
})

// --- sklepy i świat ------------------------------------------------------------------------------------------
scenario({
  name: 'mały reset: dostawa pierścieni i mikstur',
  state: {},
  trials: 150,
  serial: true,
  before: async () => {
    await legacyRun(`UPDATE rings SET amount=26; UPDATE potions SET amount=100 WHERE owner=0 AND status='S'`)
    await legacyRun(`UPDATE rings SET amount=3 WHERE name LIKE '%siły'`)
    await modernDb.update(ringStock).set({ amount: 26 })
    await modernDb.update(ringStock).set({ amount: 3 }).where(eq(ringStock.name, 'pierścień nowicjusza siły'))
    await modernDb.update(potionCatalog).set({ stock: 100 }).where(eq(potionCatalog.sold, true))
  },
  legacy: () => legacyReset('small'),
  modern: () => modernReset('small'),
  extra: async () => {
    type Goods = { name: string; amount: number }
    const goods = [
      ...(await legacyRows<Goods>('SELECT name, amount FROM rings')),
      ...(await legacyRows<Goods>(`SELECT name, amount FROM potions WHERE owner=0 AND status='S'`)),
    ]
    const rings = await modernDb.select().from(ringStock)
    const bottles = await modernDb.select().from(potionCatalog).where(eq(potionCatalog.sold, true))
    return {
      legacy: Object.fromEntries(goods.map(({ name, amount }) => [name, amount])),
      modern: Object.fromEntries([
        ...rings.map(({ name, amount }) => [name, amount]),
        ...bottles.map(({ name, stock }) => [name, stock]),
      ]),
    }
  },
})
scenario({
  name: 'główny reset: nowy dzień świata',
  state: {},
  serial: true,
  events: [],
  before: async () => {
    await legacyRun(
      `UPDATE settings SET value=CASE setting WHEN 'day' THEN 13 WHEN 'maps' THEN 40 ELSE 9 END WHERE setting IN ('day', 'maps', 'daily_visits')`,
    )
    await setSetting(modernDb, 'day', 13)
    await setSetting(modernDb, 'maps', 40)
    await setSetting(modernDb, 'visitsToday', 9)
  },
  legacy: () => legacyReset('main', { keepDay: true }),
  modern: () => modernReset('main', { keepDay: true }),
  after: () => Promise.all([setLegacyDay(1), setSetting(modernDb, 'day', 1)]),
  extra: async () => {
    const rows = await legacyRows<{ setting: string; value: string }>('SELECT setting, value FROM settings')
    const old = Object.fromEntries(rows.map(({ setting, value }) => [setting, value]))
    const now = await getSettings(modernDb, 'day', 'maps', 'visitsToday')
    return {
      legacy: { dzień: Number(old.day), mapy: Number(old.maps), odwiedziny: Number(old.daily_visits) },
      modern: { dzień: now.day, mapy: now.maps, odwiedziny: now.visitsToday },
    }
  },
})
