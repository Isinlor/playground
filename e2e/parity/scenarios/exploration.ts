import { RIDDLES } from '@orodlin/server/modules/exploration/content'
import type { Location } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import {
  fightOn,
  fightOnModern,
  forgetHeroes,
  heroes,
  interruptions,
  meet,
  meetBridgeKeeper,
  meetPirates,
  seeTreasure,
  setTreasure,
  treasure,
} from '../adventures.ts'
import { setEvents } from '../events.ts'
import { type LegacyPlayer, legacyRows, legacyRun } from '../legacy.ts'
import { type ModernPlayer, modernDb, schema } from '../modern.ts'
import { type Pair, scenario } from '../scenario.ts'
import { BASE_PLAYER, EMPTY, type ItemState, type State } from '../state.ts'

/** Ostatnia strona PHP: tylko ona mówi, ilu piratów stoi na drodze i czy czeka strażnik mostu. */
const pages = new WeakMap<LegacyPlayer, string>()
const remember = async (player: LegacyPlayer, page: Promise<string>): Promise<string> => {
  pages.set(player, await page)
  return page
}
const met = (pair: Pair) => {
  const page = pages.get(pair.legacy)
  pages.delete(pair.legacy)
  return interruptions(pair, page)
}
const calm = async () => {
  await setTreasure()
  await setEvents()
}

// --- wyjście z miasta i powrót ---------------------------------------------------------------------
for (const [from, to, step] of [
  ['ardulith', 'mountains', 'gory'],
  ['town3', 'beach', 'beach'],
  ['town3', 'cave', 'cave'],
] as const) {
  scenario({
    name: `wyjście z miasta: ${to}`,
    state: { player: { location: from } },
    legacy: (player) => player.open(`city.php?step=${step}`),
    modern: (player) => player.act('city.leave', { to }),
  })
}
scenario({
  name: 'wyjście z miasta: z Meredith nie ma drogi w góry',
  state: {},
  legacy: (player) => player.open('city.php?step=gory'),
  modern: (player) => player.act('city.leave', { to: 'mountains' }),
  refused: true,
})

// --- miasto ----------------------------------------------------------------------------------------
/** Ile ogłoszeń wisi na rynku. */
const announcements = async () => {
  const [row] = await legacyRows<{ count: number }>('SELECT count(*) AS count FROM ogloszenia')
  return {
    legacy: { ogłoszenia: row!.count },
    modern: { ogłoszenia: await modernDb.$count(schema.announcements) },
  }
}
const emptyBoard = async () => {
  await legacyRun('DELETE FROM ogloszenia')
  await modernDb.delete(schema.announcements)
}
for (const [name, player, [title, body]] of [
  ['płatne za poziom', { level: 3, gold: 1500 }, ['Kupię', 'Kupię miecz.']],
  ['w Agarakarze', { location: 'ardulith', level: 3, gold: 2000 }, ['Kupię', 'Kupię miecz.']],
  ['za mało złota', { level: 3, gold: 1499 }, ['Kupię', 'Kupię miecz.']],
  ['bez tytułu', { gold: 1500 }, ['', 'Kupię miecz.']],
  ['bez treści', { gold: 1500 }, ['Kupię', '']],
] satisfies [string, State['player'], [string, string]][]) {
  const posted = !!title && !!body && player.gold !== 1499
  scenario({
    name: `ogłoszenie: ${name}`,
    state: { player },
    before: emptyBoard,
    legacy: (player) => player.open('city.php?step=dodaj', { tytul: title, tresc: body }),
    modern: (player) => player.act('city.announce', { title, body }),
    extra: announcements,
    serial: true,
    refused: !posted,
  })
}

for (const [choice, step] of [
  ['give', 'give'],
  ['keep', 'take'],
] as const) {
  const finish = {
    legacy: (player: LegacyPlayer) => player.open(`city.php?step=${step}`),
    modern: (player: ModernPlayer) => player.act('city.finishStaffQuest', { choice }),
  }
  scenario({
    name: `różdżka Nubii: ${step === 'give' ? 'oddana' : 'zatrzymana'}`,
    state: {
      player: { level: 20, exp: 700, gold: 5 },
      items: [{ name: 'Różdżka Nubii', type: 'staff', power: 10, amount: 2 }],
    },
    ...finish,
  })
  scenario({
    name: `różdżka Nubii: ${step === 'give' ? 'nie ma czego oddać' : 'nie ma czego zatrzymać'}`,
    state: {},
    ...finish,
    refused: true,
  })
}

const WILDS = [
  ['forest', 'las.php'],
  ['mountains', 'gory.php'],
  ['beach', 'beach.php'],
  ['cave', 'piratecave.php'],
] as const
for (const [location, file] of WILDS) {
  if (location !== 'forest') {
    scenario({
      name: `ścieżka do miasta: ${location}`,
      state: { player: { location } },
      legacy: (player) => player.open(`${file}?action2=city`),
      modern: (player) => player.act('exploration.place.walkToTown'),
    })
  }
  scenario({
    name: `dusza wraca do miasta: ${location}`,
    state: { player: { location, hp: 0 } },
    legacy: (player) => player.open(`${file}?action=back`),
    modern: (player) => player.act('exploration.place.returnSoul'),
  })
  scenario({
    name: `pustelnik wskrzesza: ${location}`,
    state: { player: { location, hp: 0, maxHp: 80, level: 7, exp: 1234, gold: 3000 } },
    legacy: (player) => player.open(`${file}?action=hermit&action2=resurect`),
    modern: (player) => player.act('exploration.place.resurrect'),
  })
}
scenario({
  name: 'pustelnik wskrzesza: z amuletem bez straty doświadczenia',
  state: { player: { location: 'forest', hp: 0, level: 7, exp: 1234, gold: 3000, resurrectionCharm: 3 } },
  legacy: (player) => player.open('las.php?action=hermit&action2=resurect'),
  modern: (player) => player.act('exploration.place.resurrect'),
})
scenario({
  name: 'pustelnik wskrzesza: biedak musi poczekać',
  state: { player: { location: 'forest', hp: 0, level: 7, exp: 1234, gold: 500 } },
  legacy: (player) => player.open('las.php?action=hermit&action2=resurect'),
  modern: (player) => player.act('exploration.place.resurrect'),
  refused: true,
})

// --- wędrówka --------------------------------------------------------------------------------------
const wander = (player: LegacyPlayer, place: string, amount: number) =>
  remember(player, player.open(`explore.php?action=${place}`, { amount }))

for (const [place] of WILDS) {
  scenario({
    name: `wędrówka: ${place}`,
    state: { player: { location: place, level: 10, energy: 50 } },
    trials: 600,
    before: calm,
    legacy: (player) => wander(player, place, 20),
    modern: (player) => player.act('exploration.expedition.wander', { energy: 20 }),
    extra: met,
  })
  scenario({
    name: `wędrówka: ${place}, ostatnia resztka energii`,
    state: { player: { location: place, energy: 0.8 } },
    trials: 200,
    before: calm,
    legacy: (player) => wander(player, place, 0.8),
    modern: (player) => player.act('exploration.expedition.wander', { energy: 0.8 }),
    extra: met,
  })
  scenario({
    name: `wędrówka: ${place}, za mało energii`,
    state: { player: { location: place, energy: 3 } },
    legacy: (player) => wander(player, place, 4),
    modern: (player) => player.act('exploration.expedition.wander', { energy: 4 }),
    refused: true,
  })
  scenario({
    name: `wędrówka: ${place}, martwy`,
    state: { player: { location: place, hp: 0 } },
    legacy: (player) => wander(player, place, 4),
    modern: (player) => player.act('exploration.expedition.wander', { energy: 4 }),
    refused: true,
  })
}
for (const [name, fire, refused] of [
  ['pożar zamyka las', { main: 3, after: 5 }, true],
  ['po pożarze las jest otwarty', { main: 0, after: 5 }, false],
] as const) {
  scenario({
    name: `wędrówka: ${name}`,
    state: { player: { location: 'forest', energy: 50 } },
    trials: 100,
    before: () => setEvents([{ name: 'fire_in_forest', ...fire }]),
    legacy: (player) => wander(player, 'forest', 5),
    modern: (player) => player.act('exploration.expedition.wander', { energy: 5 }),
    extra: met,
    serial: true,
    refused,
  })
}
scenario({
  name: 'wędrówka: pula kawałków mapy się wyczerpała',
  state: { player: { location: 'cave', energy: 5000 } },
  trials: 60,
  before: async () => {
    await calm()
    await setTreasure({ maps: 0 })
  },
  legacy: (player) => wander(player, 'cave', 2000),
  modern: (player) => player.act('exploration.expedition.wander', { energy: 2000 }),
  extra: treasure,
  serial: true,
})
scenario({
  name: 'wędrówka: znaleziony kawałek mapy ubywa z puli',
  state: { player: { location: 'cave', energy: 5000 } },
  trials: 60,
  before: calm,
  legacy: (player) => wander(player, 'cave', 2000),
  modern: (player) => player.act('exploration.expedition.wander', { energy: 2000 }),
  extra: treasure,
  serial: true,
})
scenario({
  name: 'wędrówka: bohater nie szuka już mapy, a pełna sakwa jej nie mieści',
  state: { player: { location: 'cave', mapPieces: 20, energy: 5000 } },
  trials: 100,
  before: calm,
  legacy: (player) => wander(player, 'cave', 2000),
  modern: (player) => player.act('exploration.expedition.wander', { energy: 2000 }),
  extra: met,
})

// --- potwór na drodze ------------------------------------------------------------------------------
const FIGHT_PAGES = {
  forest: 'explore',
  mountains: 'explore',
  beach: 'explore',
  cave: 'explore',
  shaft: 'maze',
}
/** To rozstrzyga sam przebieg walki, a nie wyprawa. */
const BLOWS = {
  attack: 'nauka w walce',
  dodge: 'nauka w walce',
  hp: 'rany z walki',
}
const HERO = {
  level: 30,
  strength: 9000,
  agility: 9000,
  speed: 9000,
  endurance: 9000,
  attack: 500,
  dodge: 500,
  hp: 9000,
  maxHp: 9000,
}
/** Gołymi pięściami nie dobije się nikogo przed końcem walki. */
const SWORD: ItemState = {
  name: 'Ostrze bohatera',
  type: 'weapon',
  power: 9000,
  minLevel: 1,
  durability: 5000,
  maxDurability: 5000,
  place: 'equipped',
}
const at = (ground: keyof typeof FIGHT_PAGES): Location => (ground === 'shaft' ? 'ardulith' : ground)

for (const [ground, monster] of [
  ['forest', 40],
  ['mountains', 114],
  ['beach', 51],
  ['cave', 41],
  ['shaft', 116],
] as const) {
  const page = FIGHT_PAGES[ground]
  const facing = async (pair: Pair) => {
    await calm()
    await meet(pair, ground, monster)
  }
  scenario({
    name: `spotkanie: szybka walka wygrana, ${ground}`,
    state: { player: { ...HERO, location: at(ground), energy: 50 }, items: [SWORD] },
    trials: 100,
    before: facing,
    legacy: (player) => player.open(`${page}.php?step=battle&type=N`),
    modern: (player) => player.act('exploration.meeting.quickFight'),
    extra: interruptions,
    accepted: BLOWS,
  })
  scenario({
    name: `spotkanie: szybka walka przegrana, ${ground}`,
    state: { player: { location: at(ground), energy: 50, level: 2 } },
    trials: 40,
    before: facing,
    legacy: (player) => player.open(`${page}.php?step=battle&type=N`),
    modern: (player) => player.act('exploration.meeting.quickFight'),
    extra: interruptions,
  })
  scenario({
    name: `spotkanie: szybka walka resztką sił, ${ground}`,
    state: {
      player: { ...HERO, location: at(ground), energy: ground === 'shaft' ? 0.4 : -0.3 },
      items: [SWORD],
    },
    trials: 40,
    before: facing,
    legacy: (player) => player.open(`${page}.php?step=battle&type=N`),
    modern: (player) => player.act('exploration.meeting.quickFight'),
    extra: interruptions,
    accepted: BLOWS,
  })
  scenario({
    name: `spotkanie: ucieczka szybszego, ${ground}`,
    state: { player: { ...HERO, location: at(ground), energy: 50 } },
    before: facing,
    legacy: (player) => player.open(`${page}.php?step=run`),
    modern: (player) => player.act('exploration.meeting.run'),
    extra: interruptions,
  })
  scenario({
    name: `spotkanie: ucieczka wolniejszego, ${ground}`,
    state: { player: { ...HERO, location: at(ground), energy: 50, level: 1, speed: 1 } },
    trials: 200,
    before: async (pair) => {
      await pair.legacy.login()
      await facing(pair)
    },
    legacy: (player) => remember(player, player.open(`${page}.php?step=run`)),
    modern: (player) => player.act('exploration.meeting.run'),
    extra: met,
    accepted: BLOWS,
  })
  scenario({
    name: `spotkanie: walka turowa wygrana, ${ground}`,
    state: { player: { ...HERO, location: at(ground), energy: 50 }, items: [SWORD] },
    trials: 60,
    before: async (pair) => {
      await pair.legacy.login()
      await facing(pair)
    },
    legacy: async (player) => {
      await player.open(`${page}.php?step=battle`)
      return fightOn(player, `${page}.php?step=battle`, 'nattack')
    },
    modern: async (player) => {
      await player.act('exploration.meeting.fight')
      return fightOnModern(player, { type: 'attack', target: 0, stance: 'normal' })
    },
    extra: interruptions,
    accepted: BLOWS,
  })
  scenario({
    name: `spotkanie: walka turowa przegrana, ${ground}`,
    state: { player: { location: at(ground), energy: 50, hp: 1 } },
    trials: 60,
    before: async (pair) => {
      await pair.legacy.login()
      await facing(pair)
    },
    legacy: async (player) => {
      await player.open(`${page}.php?step=battle`)
      return fightOn(player, `${page}.php?step=battle`, 'rest')
    },
    modern: async (player) => {
      await player.act('exploration.meeting.fight')
      return fightOnModern(player, { type: 'rest' })
    },
    extra: interruptions,
  })
}

const BANDS = [
  ['dwóch lub trzech', (count: number) => count === 2 || count === 3, 100],
  ['czterech lub pięciu', (count: number) => count === 4 || count === 5, 150],
  ['sześciu lub siedmiu', (count: number) => count > 5, 300],
] as const
for (const [size, wanted, speed] of BANDS) {
  const player = { ...HERO, location: 'cave', energy: 50, level: 1, speed } as const
  const before = async (pair: Pair) => {
    await pair.legacy.login()
    await calm()
    await meetPirates(pair, { ...EMPTY, player: { ...BASE_PLAYER, ...player } }, wanted)
  }
  scenario({
    name: `piraci: ucieczka przed bandą ${size}`,
    state: { player },
    trials: 60,
    before,
    legacy: (player) => remember(player, player.open('explore.php?step=run')),
    modern: (player) => player.act('exploration.meeting.run'),
    extra: met,
    accepted: BLOWS,
  })
  scenario({
    name: `piraci: walka turowa z bandą ${size}`,
    state: { player },
    trials: 30,
    before,
    legacy: (player) => remember(player, player.open('explore.php?step=battle&type=T')),
    modern: (player) => player.act('exploration.meeting.fight'),
    extra: met,
    accepted: BLOWS,
  })
  scenario({
    name: `piraci: szybka walka z bandą ${size}`,
    state: { player },
    trials: 20,
    before,
    legacy: (player) => player.open('explore.php?step=battle&type=N'),
    modern: (player) => player.act('exploration.meeting.quickFight'),
    extra: interruptions,
    accepted: BLOWS,
  })
}

// Ucieczka przed bandą zostaje w sesji PHP, więc następny potwór zjawia się w tylu samych sztukach.
const AFTER_BAND = [
  ['walka turowa', 'step=battle&type=T', 'fight', 10_000],
  ['szybka walka', 'step=battle&type=N', 'quickFight', 10_000],
  ['ucieczka', 'step=run', 'run', 10_000],
  ['ucieczka wolniejszego', 'step=run', 'run', 1],
] as const
for (const [label, query, action, speed] of AFTER_BAND) {
  const player = { ...HERO, location: 'cave', energy: 50, level: 40 } as const
  scenario({
    name: `piraci: ${label} z następnym potworem po ucieczce przed bandą`,
    state: { player },
    trials: 60,
    before: async (pair) => {
      await pair.legacy.login()
      await calm()
      await meetPirates(pair, { ...EMPTY, player: { ...BASE_PLAYER, ...player } }, (count) => count > 1)
      await pair.legacy.open('explore.php?step=run')
      const { ok, message } = await pair.modern.act('exploration.meeting.run')
      if (!ok || !message.includes('Udało ci się uciec')) throw new Error(message)
      await legacyRun(`UPDATE players SET miejsce='Las', szyb=${speed} WHERE id=${pair.legacy.id}`)
      await modernDb
        .update(schema.players)
        .set({ location: 'forest', speed })
        .where(eq(schema.players.id, pair.modern.id))
      await meet(pair, 'forest', 40)
    },
    legacy: (player) => remember(player, player.open(`explore.php?${query}`)),
    modern: (player) => player.act(`exploration.meeting.${action}`),
    extra: met,
    after: ({ legacy }) => legacy.login(),
    accepted: BLOWS,
  })
}

// --- Most Śmierci ----------------------------------------------------------------------------------
const BRIDGE_STATE = {
  player: { location: 'mountains', level: 60, energy: 10, hp: 400, maxHp: 400 },
} as const
const letters = (text: string): string =>
  text
    .replaceAll(/<[^>]*>/g, '')
    .toLowerCase()
    .replaceAll(/[^\p{L}\d]/gu, '')
/** Zagadki, których odpowiedzi w PHP są zapisane z błędem; reszta różni się najwyżej literówką w pytaniu. */
const MISSPELT: Record<string, string> = {
  'Mroczny Paladyn': 'Mroczny Palladyn',
  'Wielki Skorpion': 'Wileki Skorpion',
}
const answers = new Map(RIDDLES.map(({ question, answer }) => [letters(question), answer]))
/** Odpowiedź na pytanie ze strony PHP, o ile nowa gra zna je w tym samym brzmieniu. */
function legacyAnswer(page: string): string | null {
  const question = /pytanie: ?<b>([\s\S]*?)<\/b>/.exec(page)?.[1] ?? ''
  const answer = answers.get(letters(question))
  return answer && question.includes('odnóży ma Aranea') ? 'Aranea' : (MISSPELT[answer!] ?? answer ?? null)
}
async function modernAnswer(player: ModernPlayer): Promise<string> {
  const { data } = await player.ask('exploration.expedition.overview')
  const { bridge } = data as { bridge: { question: string } }
  return answers.get(letters(bridge.question))!
}

/** Prowadzi obu graczy przed strażnika mostu. W PHP trzeba wędrować, aż się go spotka. */
async function reachBridge({ legacy, modern }: Pair): Promise<void> {
  await legacy.login()
  for (;;) {
    await legacyRun(`UPDATE players SET energy=1000, fight=0, hp=400 WHERE id=${legacy.id}`)
    if ((await wander(legacy, 'mountains', 100)).includes('step=first')) break
  }
  await legacy.put({ ...EMPTY, player: { ...BASE_PLAYER, ...BRIDGE_STATE.player } })
  await meetBridgeKeeper(modern)
}
/** Odpowiada dobrze na `count` pytań; w PHP zaczyna od nowa, gdy trafi na zagadkę zapisaną inaczej. */
async function answerRiddles(pair: Pair, count: number): Promise<void> {
  const { legacy, modern } = pair
  await reachBridge(pair)
  await modern.act('exploration.bridge.accept')
  for (let i = 0; i < count; i++) {
    const { message } = await modern.act('exploration.bridge.answer', { answer: await modernAnswer(modern) })
    if (message !== 'Dobra odpowiedź!') throw new Error(message)
  }
  const steps = [
    ['second', 'fanswer'],
    ['third', 'sanswer'],
  ] as const
  let page = await legacy.open('explore.php?action=mountains&step=first')
  for (const [step, field] of steps.slice(0, count)) {
    const answer = legacyAnswer(page)
    if (answer === null) return answerRiddles(pair, count)
    page = await legacy.open(`explore.php?action=mountains&step=${step}`, { [field]: answer })
  }
  if (legacyAnswer(page) === null) return answerRiddles(pair, count)
  pages.set(legacy, page)
}

scenario({
  name: 'Most Śmierci: odmowa niczego nie zmienia',
  state: BRIDGE_STATE,
  before: reachBridge,
  legacy: (player) => player.open('explore.php'),
  modern: (player) => player.act('exploration.bridge.decline'),
  refused: true,
})
for (const [answer, name] of [
  ['nie wiem', 'zła odpowiedź'],
  ['', 'brak odpowiedzi'],
] as const) {
  for (const [count, [step, field]] of [
    ['second', 'fanswer'],
    ['third', 'sanswer'],
    ['forth', 'tanswer'],
  ].entries()) {
    scenario({
      name: `Most Śmierci: ${name} na pytanie ${count + 1}`,
      state: BRIDGE_STATE,
      before: (pair) => answerRiddles(pair, count),
      legacy: (player) => player.open(`explore.php?action=mountains&step=${step}`, { [field!]: answer }),
      modern: (player) => player.act('exploration.bridge.answer', { answer }),
    })
  }
}
scenario({
  name: 'Most Śmierci: nagroda za trzy dobre odpowiedzi',
  state: BRIDGE_STATE,
  trials: 160,
  before: (pair) => answerRiddles(pair, 2),
  legacy: (player) =>
    player.open('explore.php?action=mountains&step=forth', {
      number: 1,
      tanswer: legacyAnswer(pages.get(player)!)!
        .toUpperCase()
        .replaceAll(/[ĄĆĘŁŃÓŚŹŻ]/g, (letter) => letter.toLowerCase()),
    }),
  modern: async (player) =>
    player.act('exploration.bridge.answer', {
      answer: (await modernAnswer(player))
        .toUpperCase()
        .replaceAll(/[ĄĆĘŁŃÓŚŹŻ]/g, (letter) => letter.toLowerCase()),
    }),
})

// --- podziemia -------------------------------------------------------------------------------------
for (const [name, location, file, action] of [
  ['kanały', 'altara', 'grid', 'sewers'],
  ['szyb', 'ardulith', 'maze', 'shaft'],
] as const) {
  scenario({
    name: `${name}: zwiedzanie`,
    state: { player: { location, energy: 50, level: 10 } },
    trials: 1500,
    before: calm,
    legacy: (player) => player.open(`${file}.php?action=explore`),
    modern: (player) => player.act(`exploration.${action}.explore`),
    extra: interruptions,
  })
  scenario({
    name: `${name}: ostatnia odrobina energii`,
    state: { player: { location, energy: 0.3 } },
    before: calm,
    legacy: (player) => player.open(`${file}.php?action=explore`),
    modern: (player) => player.act(`exploration.${action}.explore`),
    accepted: Object.fromEntries(
      [
        'energy',
        'gold',
        'mithril',
        'pine',
        'hazel',
        'yew',
        'elm',
        'illani',
        'illanias',
        'nutari',
        'dynallca',
      ].map((find) => [find, 'losowe znalezisko']),
    ),
  })
  scenario({
    name: `${name}: za mało energii`,
    state: { player: { location, energy: 0.29 } },
    legacy: (player) => player.open(`${file}.php?action=explore`),
    modern: (player) => player.act(`exploration.${action}.explore`),
    refused: true,
  })
  scenario({
    name: `${name}: martwy`,
    state: { player: { location, hp: 0 } },
    legacy: (player) => player.open(`${file}.php?action=explore`),
    modern: (player) => player.act(`exploration.${action}.explore`),
    refused: true,
  })
}

// --- podróże ---------------------------------------------------------------------------------------
const TOWARDS = {
  altara: 'powrot',
  ardulith: 'city2',
  town3: 'city3',
  forest: 'las',
  mountains: 'gory',
} as const
type Stop = keyof typeof TOWARDS
type Means = 'walk' | 'caravan' | 'teleport'
/** Które drogi pokonuje się pieszo i z karawaną; wszędzie indziej prowadzi tylko portal. */
const ROADS: Record<Stop, Stop[]> = {
  altara: ['mountains', 'forest', 'ardulith', 'town3'],
  ardulith: ['altara', 'forest'],
  town3: ['altara'],
  forest: ['altara', 'ardulith', 'mountains'],
  mountains: ['altara', 'forest'],
}
const PORTALS: [Stop, Stop][] = [
  ['ardulith', 'town3'],
  ['town3', 'forest'],
  ['town3', 'ardulith'],
  ['town3', 'mountains'],
  ['forest', 'town3'],
  ['mountains', 'town3'],
]
const travelPath = (to: Stop, means: Means) => `travel.php?akcja=${TOWARDS[to]}&step=${means}`
const afresh = async ({ legacy }: Pair) => {
  await legacy.login()
  await calm()
}

for (const [from, to] of [
  ...Object.entries(ROADS).flatMap(([from, stops]) => stops.map((to) => [from as Stop, to] as const)),
  ...PORTALS,
]) {
  scenario({
    name: `podróż: ${from} → ${to}, teleportacja`,
    state: { player: { location: from, gold: 6500, energy: 0 } },
    legacy: (player) => player.open(travelPath(to, 'teleport')),
    modern: (player) => player.act('exploration.stable.travel', { to, means: 'teleport' }),
  })
}
for (const [from, stops] of Object.entries(ROADS) as [Stop, Stop[]][]) {
  for (const to of stops) {
    for (const means of ['walk', 'caravan'] as const) {
      const go = {
        legacy: (player: LegacyPlayer) => player.open(travelPath(to, means)),
        modern: (player: ModernPlayer) => player.act('exploration.stable.travel', { to, means }),
      }
      scenario({
        name: `podróż: ${from} → ${to}, ${means}`,
        state: { player: { ...HERO, location: from, gold: 5000, energy: 20 } },
        trials: 40,
        before: afresh,
        ...go,
        extra: async (pair) => {
          const { legacy, modern } = await interruptions(pair)
          // Siła bandyty jest losowa, a jego życie widać tylko na stronie walki.
          return { legacy, modern: { 'potwór 99999': modern['potwór 99999'] ?? 0 } }
        },
      })
    }
  }
}
const ROAD = { to: 'mountains', means: 'walk' } as const
const takeRoad = {
  legacy: (player: LegacyPlayer) => player.open(travelPath(ROAD.to, ROAD.means)),
  modern: (player: ModernPlayer) => player.act('exploration.stable.travel', ROAD),
}
scenario({
  name: 'podróż: wyczerpany ginie w zasadzce',
  state: { player: { ...HERO, gold: 100_000, energy: 4.5 }, resources: { mithril: 5000 } },
  trials: 500,
  before: afresh,
  ...takeRoad,
})
scenario({
  name: 'podróż: pieszo można iść nawet z długami',
  state: { player: { ...HERO, gold: -500, energy: 4 } },
  trials: 100,
  before: afresh,
  ...takeRoad,
})
for (const [name, player, to, means] of [
  ['brak energii', { energy: 3.9 }, 'mountains', 'walk'],
  ['brak energii na karawanę', { energy: 0.9, gold: 5000 }, 'mountains', 'caravan'],
  ['brak złota na karawanę', { gold: 799 }, 'mountains', 'caravan'],
  ['brak złota na portal', { gold: 4999 }, 'mountains', 'teleport'],
  ['trasa, którą chodzi się bez stajni', { location: 'mountains' }, 'ardulith', 'walk'],
] satisfies [string, State['player'], Stop, Means][]) {
  scenario({
    name: `podróż: ${name}`,
    state: { player },
    legacy: (player) => player.open(travelPath(to, means)),
    modern: (player) => player.act('exploration.stable.travel', { to, means }),
    refused: true,
  })
}

/** Rusza w drogę tyle razy, aż napadną bandyci. */
async function meetBandits({ legacy, modern }: Pair, player: State['player']): Promise<void> {
  const state = { ...EMPTY, player: { ...BASE_PLAYER, ...player } }
  await calm()
  await legacy.login()
  while ((await legacy.take()).player.location !== 'travel') {
    await legacy.put(state)
    await takeRoad.legacy(legacy)
  }
  while ((await modern.take()).player.location !== 'travel') {
    await modern.put(state)
    await takeRoad.modern(modern)
  }
}
for (const [name, state, legacyMove, modernMove] of [
  ['bandyci pokonani', HERO, 'nattack', { type: 'attack', target: 0, stance: 'normal' }],
  ['ucieczka przed bandytami', { ...HERO, speed: 90_000 }, 'escape', { type: 'escape' }],
  ['bandyci wygrywają', { hp: 1, speed: 1000 }, 'rest', { type: 'rest' }],
] as const) {
  const player = { ...state, gold: 90_000, energy: 20 }
  scenario({
    name: `podróż: ${name}`,
    state: { player },
    trials: 60,
    before: (pair) => meetBandits(pair, player),
    legacy: (player) => fightOn(player, travelPath(ROAD.to, ROAD.means), legacyMove),
    modern: (player) => fightOnModern(player, modernMove),
    extra: interruptions,
    accepted: BLOWS,
  })
}

// --- starzec i Portal ------------------------------------------------------------------------------
const followOldMan = {
  legacy: (player: LegacyPlayer) => player.open('travel.php?akcja=tak'),
  modern: (player: ModernPlayer) => player.act('exploration.stable.followOldMan'),
}
scenario({
  name: 'starzec: prowadzi tego, kto ma mapę',
  state: { player: { mapPieces: 13 } },
  before: calm,
  ...followOldMan,
})
scenario({
  name: 'starzec: dziewięć kawałków to za mało',
  state: { player: { mapPieces: 9 } },
  before: calm,
  ...followOldMan,
  refused: true,
})
scenario({
  name: 'starzec: nie przychodzi, gdy skarb już zabrano',
  state: { player: { mapPieces: 13 } },
  before: () => setTreasure({ taken: true }),
  ...followOldMan,
  refused: true,
  serial: true,
})
scenario({
  name: 'starzec: nie czeka poza Meredith',
  state: { player: { mapPieces: 13, location: 'ardulith' } },
  before: calm,
  ...followOldMan,
  refused: true,
})

const PORTAL_FIGHT = 'portal.php?action1=fight'
/** Dość silny, by jednym ciosem powalić Strażnika Skarbu, i dość szybki, by zdążyć przed nim. */
const CHAMPION = {
  ...HERO,
  location: 'portal',
  strength: 900_000,
  agility: 900_000,
  speed: 900_000,
  endurance: 900_000,
  energy: 50,
} as const
/** W PHP szata Pierwszych jest typu, którego nie da się założyć ani sprzedać. */
const CAPE = Object.fromEntries(
  ['sztuk', 'stosów', 'power', 'minLevel', 'value', 'magic', 'repairCost'].flatMap((field) =>
    ['cape', 'undefined'].map((type) => [`${type} „Szata Pierwszych” ${field}`, 'właściwy typ przedmiotu']),
  ),
)
const beatGuardian = {
  legacy: async (player: LegacyPlayer) => {
    await player.open(PORTAL_FIGHT)
    return fightOn(player, PORTAL_FIGHT, 'nattack')
  },
  modern: async (player: ModernPlayer) => {
    await player.act('portal.treasure.fight')
    return fightOnModern(player, { type: 'attack', target: 0, stance: 'normal' })
  },
}
scenario({
  name: 'Portal: powrót do Meredith',
  state: { player: { location: 'portal' } },
  legacy: (player) => player.open('portal.php?action1=retreat'),
  modern: (player) => player.act('portal.treasure.retreat'),
})
scenario({
  name: 'Portal: dusza zmarłego wraca do Meredith',
  state: { player: { location: 'portal', hp: 0 } },
  legacy: (player) => player.open('portal.php'),
  modern: (player) => player.act('portal.treasure.retreat'),
})
scenario({
  name: 'Portal: bez energii nie ma walki',
  state: { player: { location: 'portal', energy: 0 } },
  legacy: (player) => player.open(PORTAL_FIGHT),
  modern: (player) => player.act('portal.treasure.fight'),
  before: afresh,
  refused: true,
})
scenario({
  name: 'Portal: śmierć z ręki Strażnika',
  state: { player: { location: 'portal' } },
  before: afresh,
  legacy: async (player) => {
    await player.open(PORTAL_FIGHT)
    return fightOn(player, PORTAL_FIGHT, 'rest')
  },
  modern: async (player) => {
    await player.act('portal.treasure.fight')
    return fightOnModern(player, { type: 'rest' })
  },
  accepted: {
    strength: 'losowa strata',
    agility: 'losowa strata',
    speed: 'losowa strata',
    endurance: 'losowa strata',
    intelligence: 'losowa strata',
    willpower: 'losowa strata',
  },
})
scenario({
  name: 'Portal: ucieczka przed Strażnikiem',
  state: { player: CHAMPION },
  before: afresh,
  legacy: async (player) => {
    await player.open(PORTAL_FIGHT)
    return fightOn(player, PORTAL_FIGHT, 'escape')
  },
  modern: async (player) => {
    await player.act('portal.treasure.fight')
    return fightOnModern(player, { type: 'escape' })
  },
  accepted: BLOWS,
})
scenario({
  name: 'Portal: zwycięstwo',
  state: { player: CHAMPION },
  before: afresh,
  ...beatGuardian,
  accepted: BLOWS,
})
scenario({
  name: 'Portal: zwycięstwo, gdy skarb już zabrano',
  state: { player: CHAMPION },
  before: async ({ legacy }) => {
    await legacy.login()
    await setTreasure({ taken: true })
  },
  ...beatGuardian,
  accepted: BLOWS,
  serial: true,
})
for (const prize of ['sword', 'armor', 'staff', 'cape'] as const) {
  scenario({
    name: `Portal: nagroda ${prize}`,
    state: { player: CHAMPION },
    before: async (pair) => {
      await calm()
      await forgetHeroes(pair)
      await seeTreasure(pair.modern)
    },
    legacy: (player) => player.open(`${PORTAL_FIGHT}&step=${prize}`),
    modern: (player) => player.act('portal.treasure.claim', { prize }),
    extra: heroes,
    serial: true,
    // W PHP szata jest typu, którego nie da się założyć ani sprzedać.
    accepted: prize === 'cape' ? CAPE : {},
  })
}
scenario({
  name: 'Portal: skarb zabrał już ktoś inny',
  state: { player: CHAMPION },
  before: async (pair) => {
    await forgetHeroes(pair)
    await setTreasure({ taken: true })
    await seeTreasure(pair.modern)
  },
  legacy: (player) => player.open(`${PORTAL_FIGHT}&step=sword`),
  modern: (player) => player.act('portal.treasure.claim', { prize: 'sword' }),
  serial: true,
  refused: true,
})
