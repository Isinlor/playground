import {
  type CharacterClass,
  CLASSES,
  DEITIES,
  type Deity,
  GENDERS,
  type Gender,
  RACES,
  type Race,
  type Town,
} from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { LegacyPlayer, LOCATION, legacyRows, legacyRun } from '../legacy.ts'
import { ModernPlayer, modernDb, schema } from '../modern.ts'
import { partnerOf, partnerState, withPartner } from '../partner.ts'
import { type Pair, type Scenario, scenario } from '../scenario.ts'
import { flatten, type HouseState, type State } from '../state.ts'

const { issueToken } = await import('@orodlin/server/modules/auth/tokens')
const { publicClass } = await import('@orodlin/server/modules/character/service')
const { resetCharacter } = await import('@orodlin/server/modules/account/service')
const { createPlayer } = await import('@orodlin/server/core/new-player')

/** Narodziny postaci: kreator, konto świeżego mieszkańca i restart. */

const { players, rogueDisguises } = schema

// --- kreator -------------------------------------------------------------------------------------------
type Choice = 'gender' | 'race' | 'class' | 'deity' | 'homeland'
const LEGACY_BLANK: Record<Choice, string> = {
  gender: 'gender=NULL',
  race: `rasa=''`,
  class: `klasa=''`,
  deity: 'deity=NULL',
  homeland: `homeland=''`,
}
/** Cofa kreator do chwili sprzed podanych wyborów. */
const unchosen =
  (...choices: Choice[]): NonNullable<Scenario['before']> =>
  async ({ legacy, modern }) => {
    await legacyRun(`DELETE FROM rogue_info WHERE id=${legacy.id}`)
    await modernDb.delete(rogueDisguises).where(eq(rogueDisguises.playerId, modern.id))
    const blank = [`avatar=''`, 'changedeity=0', 'max_energy=0', ...choices.map((key) => LEGACY_BLANK[key])]
    await legacyRun(`UPDATE players SET ${blank.join(',')} WHERE id=${legacy.id}`)
    await modernDb
      .update(players)
      .set({
        avatar: null,
        deityChanges: 0,
        maxEnergy: 0,
        ...Object.fromEntries(choices.map((key) => [key, null])),
      })
      .where(eq(players.id, modern.id))
  }
const PUBLIC_CLASS: Record<string, CharacterClass> = {
  Wojownik: 'warrior',
  Mag: 'mage',
  Barbarzyńca: 'barbarian',
  Rzemieślnik: 'artisan',
}
/** To, czego nie widać w zwykłym stanie gracza: awatar, liczba zmian wyznania i klasa widoczna dla innych. */
const identity: NonNullable<Scenario['extra']> = async ({ legacy, modern }) => {
  const [old] = await legacyRows<Record<string, string>>(
    `SELECT avatar, changedeity, gender, klasa, profession FROM players p LEFT JOIN rogue_info r ON r.id=p.id WHERE p.id=${legacy.id}`,
  )
  const [now] = await modernDb.select().from(players).where(eq(players.id, modern.id))
  return {
    legacy: {
      awatar: old!.avatar!.replace('reptilion', 'lizardman'),
      'zmiany wyznania': Number(old!.changedeity),
      'płeć wybrana': old!.gender ?? '',
      'widoczna klasa':
        old!.klasa === 'rogue' ? (old!.profession ?? 'warrior') : (PUBLIC_CLASS[old!.klasa!] ?? ''),
    },
    modern: {
      awatar: now!.avatar ?? '',
      'zmiany wyznania': now!.deityChanges,
      'płeć wybrana': now!.gender ? now!.gender[0]!.toUpperCase() : '',
      'widoczna klasa': (await publicClass(modernDb, now!)) ?? '',
    },
  }
}
interface Step {
  label: string
  missing: Choice[]
  /** Adres po `card.php?action=` i pola formularza. */
  legacy: [string, Record<string, string>?]
  modern: [string, unknown?]
  state?: Partial<State>
  refused?: boolean
}
const LEGACY_RACE: Partial<Record<Race, string>> = { lizardman: 'reptilion' }
const LEGACY_CLASS: Partial<Record<CharacterClass, string>> = { rogue: 'thief' }
const DISGUISE = {
  warrior: 'WARRIOR',
  mage: 'MAGE',
  barbarian: 'BARBARIAN',
  rogue: 'rogue',
  artisan: 'ARTISAN',
}
const TOWN = { altara: 'meredith', ardulith: 'agarakar' } as const
const gender = (value: Gender): Pick<Step, 'legacy' | 'modern'> => ({
  legacy: ['gender', { gender: value === 'male' ? 'M' : 'F' }],
  modern: ['chooseGender', { gender: value }],
})
const race = (value: Race): Pick<Step, 'legacy' | 'modern'> => ({
  legacy: [`race&step=mark&select=${LEGACY_RACE[value] ?? value}`],
  modern: ['chooseRace', { race: value }],
})
const profession = (value: CharacterClass): Pick<Step, 'legacy' | 'modern'> => ({
  legacy: [`class&step=mark&select=${LEGACY_CLASS[value] ?? value}`],
  modern: ['chooseClass', { class: value }],
})
const disguise = (value: CharacterClass): Pick<Step, 'legacy' | 'modern'> => ({
  legacy: ['fakeClass', { fakeClass: DISGUISE[value] }],
  modern: ['chooseDisguise', { class: value }],
})
const deity = (value: Deity): Pick<Step, 'legacy' | 'modern'> => ({
  legacy: [`deity&step=mark&select=${value}`],
  modern: ['chooseDeity', { deity: value }],
})
const homeland = (value: keyof typeof TOWN): Pick<Step, 'legacy' | 'modern'> => ({
  legacy: [`place&step=mark&select=${TOWN[value]}`],
  modern: ['chooseHomeland', { homeland: value }],
})
const fresh: Choice[] = ['gender', 'race', 'class', 'deity', 'homeland']
const steps: Step[] = [
  ...GENDERS.map((value) => ({ label: `płeć ${value}`, missing: fresh, ...gender(value) })),
  { label: 'płeć po raz drugi', missing: ['race'], ...gender('female'), refused: true },
  ...RACES.map((value) => ({ label: `rasa ${value}`, missing: fresh.slice(1), ...race(value) })),
  {
    label: 'rasa kobiety',
    missing: fresh.slice(1),
    state: { player: { gender: 'female' } },
    ...race('elf'),
  },
  { label: 'rasa bez płci', missing: fresh, ...race('elf'), refused: true },
  { label: 'rasa po raz drugi', missing: ['class'], ...race('elf'), refused: true },
  ...CLASSES.map((value) => ({ label: `klasa ${value}`, missing: fresh.slice(2), ...profession(value) })),
  { label: 'klasa bez rasy', missing: fresh.slice(1), ...profession('mage'), refused: true },
  { label: 'klasa po raz drugi', missing: ['deity'], ...profession('mage'), refused: true },
  ...CLASSES.filter((value) => value !== 'warrior').map((value) => ({
    label: `przebranie ${value}`,
    missing: fresh.slice(3),
    state: { player: { class: 'rogue' as const } },
    ...disguise(value),
  })),
  { label: 'przebranie wojownika', missing: ['deity'], ...disguise('mage'), refused: true },
  ...DEITIES.map((value) => ({ label: `wyznanie ${value}`, missing: fresh.slice(3), ...deity(value) })),
  { label: 'wyznanie bez klasy', missing: fresh.slice(2), ...deity('anea'), refused: true },
  { label: 'drugie wyznanie naraz', missing: [], ...deity('anea'), refused: true },
  {
    label: 'ojczyzna altara',
    missing: ['homeland'],
    ...homeland('altara'),
    state: { player: { location: 'ardulith' } },
  },
  { label: 'ojczyzna ardulith', missing: ['homeland'], ...homeland('ardulith') },
  { label: 'ojczyzna ateisty', missing: fresh.slice(3), ...homeland('ardulith') },
  { label: 'ojczyzna bez klasy', missing: fresh.slice(2), ...homeland('ardulith'), refused: true },
  { label: 'ojczyzna po raz drugi', missing: [], ...homeland('ardulith'), refused: true },
]
for (const { label, missing, legacy, modern, state = {}, refused } of steps) {
  scenario({
    name: `kreator: ${label}`,
    state,
    before: unchosen(...missing),
    legacy: (hero) => hero.open(`card.php?action=${legacy[0]}`, legacy[1]),
    modern: (hero) => hero.act(`character.${modern[0]}`, modern[1]),
    extra: identity,
    refused,
  })
}
for (const [label, faith, changes, believer, refused] of [
  ['pierwszy raz', 100, 1, true, false],
  ['trzeci raz', 320, 3, true, false],
  ['bez wiary', 299, 3, true, true],
  ['przez ateistę', 500, 1, false, true],
] as const) {
  scenario({
    name: `porzucenie wyznania: ${label}`,
    state: { player: { faith, deity: believer ? 'yala' : null } },
    before: async (pair) => {
      await unchosen()(pair)
      await legacyRun(`UPDATE players SET changedeity=${changes} WHERE id=${pair.legacy.id}`)
      await modernDb.update(players).set({ deityChanges: changes }).where(eq(players.id, pair.modern.id))
    },
    legacy: (hero) => hero.open('card.php?action=deity&step=change&step2=yes'),
    modern: (hero) => hero.act('character.abandonDeity'),
    extra: identity,
    refused,
  })
}

// --- świeży mieszkaniec -----------------------------------------------------------------------------------
/** Konta zakłada i cudze postacie restartuje tylko administrator, czyli pierwszy gracz starej gry. */
const legacyAdmin = async (): Promise<LegacyPlayer> => {
  const [row] = await legacyRows<{ user: string; email: string }>(
    'SELECT user, email FROM players WHERE id=1',
  )
  const admin = new LegacyPlayer(1, row!.user, row!.email)
  await admin.login()
  return admin
}
const newcomer = (player: { name: string }) => ({
  name: `Nowy ${player.name}`.slice(0, 25),
  email: `nowy${player.name.replaceAll(/[^A-Za-z]/g, '').toLowerCase()}@example.test`,
})
const removeNewcomer: NonNullable<Scenario['before']> = async ({ legacy, modern }) => {
  await legacyRun(`DELETE FROM players WHERE email='${newcomer(legacy).email}'`)
  await modernDb.delete(players).where(eq(players.email, newcomer(modern).email))
}
scenario({
  name: 'konto świeżego mieszkańca',
  state: {},
  before: removeNewcomer,
  after: removeNewcomer,
  legacy: async (hero) => {
    const { name, email } = newcomer(hero)
    return (await legacyAdmin()).open('createPlayer.php?action=create', {
      name,
      'e-mail': email,
      passwd: 'tajne-haslo',
    })
  },
  modern: (hero) => createPlayer(modernDb, { ...newcomer(hero), passwordHash: 'x' }),
  extra: async ({ legacy, modern }) => {
    const [old] = await legacyRows<{ id: number }>(
      `SELECT id FROM players WHERE email='${newcomer(legacy).email}'`,
    )
    const [now] = await modernDb
      .select()
      .from(players)
      .where(eq(players.email, newcomer(modern).email))
    if (!old || !now) return { legacy: {}, modern: {} }
    const arrival = new ModernPlayer(now.name)
    arrival.id = now.id
    return {
      legacy: Object.fromEntries(
        [...flatten(await new LegacyPlayer(old.id, now.name).take())].map(([key, value]) => [
          `nowy: ${key}`,
          value,
        ]),
      ),
      modern: Object.fromEntries(
        [...flatten(await arrival.take())].map(([key, value]) => [`nowy: ${key}`, value]),
      ),
    }
  },
})

// --- restart postaci ---------------------------------------------------------------------------------------
const veteran: Partial<State> = {
  player: {
    class: 'mage',
    level: 40,
    exp: 12_345,
    ap: 3,
    hp: 20,
    maxHp: 300,
    mana: 400,
    energy: 77,
    maxEnergy: 21,
    gold: 54_321,
    bank: 98_765,
    faith: 400,
    mapPieces: 7,
    age: 90,
    wins: 12,
    losses: 5,
    blessing: 'strength',
    blessingValue: 12,
    antidoteDynallca: 4,
    antidoteNutari: 5,
    antidoteIllani: 6,
    resurrectionCharm: 9,
    restedAtHome: true,
    corePass: true,
    strength: 50,
    agility: 60,
    intelligence: 170,
    willpower: 180,
    speed: 90,
    endurance: 80,
    attack: 20,
    shooting: 21,
    magic: 90,
    dodge: 30,
    leadership: 4,
    smithing: 5,
    fletching: 6,
    jewelling: 7,
    alchemy: 8,
    smelting: 9,
    mining: 10,
    lumberjacking: 11,
    herbalism: 12,
    breeding: 13,
    robbery: 14,
    espionage: 15,
  },
  resources: { mithril: 700, copper: 80, pine: 90, illani: 100, nutari_seeds: 5 },
  items: [
    { name: 'różdżka magii', type: 'staff', power: 10, minLevel: 1, amount: 1, place: 'equipped' },
    { name: 'szata maga', type: 'cape', power: 10, minLevel: 1, amount: 1, place: 'equipped' },
    { name: 'miecz', type: 'weapon', power: 10, amount: 2, durability: 10, maxDurability: 10 },
    {
      name: 'miecz',
      type: 'weapon',
      power: 10,
      amount: 1,
      durability: 10,
      maxDurability: 10,
      place: 'market',
      marketPrice: 50,
    },
  ],
  potions: [
    { name: 'mikstura leczenia', type: 'healing', effect: 'leczy', power: 10, amount: 4 },
    { name: 'mikstura many', type: 'mana', effect: 'mana', power: 10, amount: 2, marketPrice: 9 },
  ],
  spells: [{ name: 'Magiczny pocisk', equipped: true }],
  smelter: 3,
  licence: 2,
  deposits: { copper: 100, coal: 50 },
  farms: [{ town: 'altara', lands: 5, glasshouses: 2, irrigation: 1, creepers: 1 }],
  fields: [{ town: 'altara', herb: 'illani', amount: 3, age: 4 }],
  resourceOffers: [{ resource: 'copper', amount: 10, marketPrice: 7 }],
  pieces: [{ kind: 'P', tier: 0, piece: 1, amount: 2 }],
  bankDeposits: [{ amount: 5000, interest: 10, resetsLeft: 8 }],
  bankSafe: 2,
  houses: [{ town: 'altara', lands: 4, rooms: 3, bedroom: true, wardrobes: 1, value: 20, buildPoints: 5 }],
  cores: [
    {
      speciesId: 8,
      gender: 'male',
      attack: 10,
      defence: 10,
      speed: 10,
      hp: 9,
      maxHp: 10,
      age: 3,
      rest: 0,
      fights: 0,
      status: 'idle',
    },
  ],
}
const CODE = 123_456
const restart = {
  legacy: async (hero: Pair['legacy']) => {
    await legacyRun(`DELETE FROM reset WHERE player=${hero.id}`)
    await legacyRun(`INSERT INTO reset (player, code) VALUES (${hero.id}, ${CODE})`)
    return hero.open(`preset.php?id=${hero.id}&code=${CODE}`)
  },
  modern: async (hero: Pair['modern']) =>
    hero.act('account.confirmReset', {
      token: await issueToken(modernDb, 'reset', { playerId: hero.id, hours: 1 }),
    }),
}
scenario({ name: 'restart postaci: cały dorobek', state: veteran, ...restart, extra: identity })
const home = (town: 'altara' | 'ardulith', salePrice?: number): HouseState => ({
  town,
  lands: 4,
  rooms: 3,
  bedroom: true,
  wardrobes: 1,
  value: 20,
  buildPoints: 5,
  salePrice,
})
type Side = 'legacy' | 'modern'
/** Miasta, w których współlokatorem jest partner (u gracza) albo gracz (u partnera). */
interface Tenancy {
  label: string
  mine: HouseState[]
  theirs?: HouseState[]
  partnerLodgesIn?: 'altara' | 'ardulith'
  heroLodgesIn?: 'altara' | 'ardulith'
}
const tenancies: Tenancy[] = [
  { label: 'dom przejmuje współlokator', mine: [home('altara')], partnerLodgesIn: 'altara' },
  {
    label: 'współlokator najstarszego domu dostaje oba',
    mine: [home('altara'), home('ardulith')],
    partnerLodgesIn: 'altara',
  },
  {
    label: 'współlokator młodszego domu nie dostaje nic',
    mine: [home('altara'), home('ardulith')],
    partnerLodgesIn: 'ardulith',
  },
  { label: 'dom na sprzedaż zostaje na rynku', mine: [home('altara', 5000)] },
  { label: 'mieszkanie u kogoś zostaje', mine: [], theirs: [home('altara')], heroLodgesIn: 'altara' },
]
for (const { label, mine, theirs = [], partnerLodgesIn, heroLodgesIn } of tenancies) {
  scenario({
    name: `restart postaci: ${label}`,
    state: { player: { level: 5 }, houses: mine },
    serial: true,
    before: async (pair) => {
      await withPartner({ houses: theirs })(pair)
      // Stara gra bierze pierwszy dom z brzegu, czyli zwykle najstarszy.
      await legacyRun('ALTER TABLE houses ORDER BY id')
      const partner = { legacy: partnerOf(pair.legacy).id, modern: partnerOf(pair.modern).id }
      const settle = async (owner: Record<Side, number>, lodger: Record<Side, number>, town: Town) => {
        const { houses } = schema
        await legacyRun(
          `UPDATE houses SET locator=${lodger.legacy} WHERE owner=${owner.legacy} AND location='${LOCATION[town]}'`,
        )
        await modernDb
          .update(houses)
          .set({ lodgerId: lodger.modern })
          .where(and(eq(houses.ownerId, owner.modern), eq(houses.town, town)))
      }
      const hero = { legacy: pair.legacy.id, modern: pair.modern.id }
      if (partnerLodgesIn) await settle(hero, partner, partnerLodgesIn)
      if (heroLodgesIn) await settle(partner, hero, heroLodgesIn)
    },
    ...restart,
    extra: async (pair) => {
      const partner = await partnerState(pair)
      const [old] = await legacyRows<{ rooms: number }>(
        `SELECT COUNT(*) AS rooms FROM houses WHERE locator=${pair.legacy.id}`,
      )
      const { houses } = schema
      const lodging = await modernDb.select().from(houses).where(eq(houses.lodgerId, pair.modern.id))
      return {
        legacy: { ...partner.legacy, 'mieszka u kogoś': old!.rooms },
        modern: { ...partner.modern, 'mieszka u kogoś': lodging.length },
      }
    },
  })
}
scenario({
  name: 'restart postaci: z polecenia władz, razem z majątkiem',
  state: veteran,
  legacy: async (hero) => (await legacyAdmin()).open('admin.php?view=playerReset&step=hard', { id: hero.id }),
  modern: (hero) => modernDb.transaction((tx) => resetCharacter(tx, hero.id, { hard: true })),
})

// --- immunitet -----------------------------------------------------------------------------------------
/** Strona konta chroni immunitet jednorazowym kodem, który skrypt wpisuje do formularza. */
const legacyImmunity = (step: 'take' | 'discard') => async (hero: LegacyPlayer) => {
  const page = await hero.open('account.php?view=immu')
  const code = page.match(/getElementById\('code'\)\.value = '(\w+)'/)?.[1] ?? ''
  return hero.open(`account.php?view=immu&step=${step}`, { code })
}
const immunities = [
  { label: 'rzemieślnik go zakłada', job: 'artisan', immune: false, step: 'take' },
  { label: 'założenie po raz drugi', job: 'artisan', immune: true, step: 'take', refused: true },
  { label: 'wojownik go nie dostanie', job: 'warrior', immune: false, step: 'take', refused: true },
  { label: 'rezygnacja osłabia', job: 'artisan', immune: true, step: 'discard' },
  { label: 'dawny rzemieślnik rezygnuje', job: 'mage', immune: true, step: 'discard' },
  { label: 'rezygnacja bez immunitetu', job: 'artisan', immune: false, step: 'discard', refused: true },
] as const
for (const { label, job, immune, step, ...expected } of immunities) {
  scenario({
    name: `immunitet: ${label}`,
    state: {
      player: {
        class: job,
        strength: 10.002,
        agility: 10.006,
        intelligence: 33.333,
        willpower: 7.01,
        speed: 0.5,
        endurance: 128.126,
      },
    },
    before: async ({ legacy, modern }) => {
      await legacyRun(`UPDATE players SET immu='${immune ? 'Y' : 'N'}' WHERE id=${legacy.id}`)
      await modernDb.update(players).set({ immune }).where(eq(players.id, modern.id))
    },
    legacy: legacyImmunity(step),
    modern: (hero) => hero.act(step === 'take' ? 'account.takeImmunity' : 'account.dropImmunity'),
    extra: async ({ legacy, modern }) => {
      const [old] = await legacyRows<{ immu: string }>(`SELECT immu FROM players WHERE id=${legacy.id}`)
      const [now] = await modernDb.select().from(players).where(eq(players.id, modern.id))
      return {
        legacy: { immunitet: Number(old!.immu === 'Y') },
        modern: { immunitet: Number(now!.immune) },
      }
    },
    ...expected,
  })
}
