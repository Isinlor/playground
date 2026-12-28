import { formatNumber, isTown, LOCATION_PATHS, type Location, PLACES } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { type MonsterSpec, onFightEnd, startTurnFight } from '../combat/service.ts'
import { startRandomQuest } from '../quests/service.ts'
import { exhaust } from './finds.ts'
import type { HuntingGround } from './meeting.ts'

const TRAVEL_FIGHT = 'travel'
export const STOPS = [
  'altara',
  'ardulith',
  'town3',
  'forest',
  'mountains',
] as const satisfies readonly Location[]
export type Stop = (typeof STOPS)[number]
export const MEANS = ['walk', 'caravan', 'teleport'] as const
export type Means = (typeof MEANS)[number]

export interface Fare {
  energy: number
  gold: number
}
interface Route {
  to: Stop
  /** Energia na drogę pieszo (z portu: na pokładzie kutra). Bez niej prowadzi tam tylko portal. */
  walk?: number
  /** Cena miejsca w karawanie (z portu: na statku handlowym). */
  caravan?: number
  teleport: number
}
const CARAVAN_ENERGY = 1

/** Skąd, dokąd i za ile. Ścieżką między Górami a Agarakar chodzi się bez pomocy stajni. */
const ROUTES: Record<Stop, Route[]> = {
  altara: [
    { to: 'mountains', walk: 4, caravan: 800, teleport: 5000 },
    { to: 'forest', walk: 2.5, caravan: 500, teleport: 5000 },
    { to: 'ardulith', walk: 5, caravan: 1000, teleport: 5000 },
    { to: 'town3', walk: 5, caravan: 800, teleport: 5000 },
  ],
  forest: [
    { to: 'altara', walk: 2.5, caravan: 500, teleport: 5000 },
    { to: 'ardulith', walk: 6, caravan: 1200, teleport: 5000 },
    { to: 'mountains', walk: 5, caravan: 1000, teleport: 5000 },
    { to: 'town3', teleport: 5500 },
  ],
  mountains: [
    { to: 'altara', walk: 4, caravan: 800, teleport: 5000 },
    { to: 'forest', walk: 6, caravan: 1200, teleport: 5000 },
    { to: 'town3', teleport: 6000 },
  ],
  ardulith: [
    { to: 'altara', walk: 5, caravan: 1000, teleport: 5000 },
    { to: 'forest', walk: 6, caravan: 1200, teleport: 5000 },
    { to: 'town3', teleport: 6000 },
  ],
  town3: [
    { to: 'altara', walk: 5, caravan: 800, teleport: 5000 },
    { to: 'forest', teleport: 5500 },
    { to: 'ardulith', teleport: 6000 },
    { to: 'mountains', teleport: 6000 },
  ],
}
const isStop = (location: Location): location is Stop => (STOPS as readonly Location[]).includes(location)

const fareOf = ({ walk, caravan, teleport }: Route, means: Means): Fare | null => {
  if (means === 'teleport') return { energy: 0, gold: teleport }
  if (means === 'walk') return walk === undefined ? null : { energy: walk, gold: 0 }
  return caravan === undefined ? null : { energy: CARAVAN_ENERGY, gold: caravan }
}
/** Rozkład jazdy ze stajni (albo portu) w danym miejscu. */
export const departures = (from: Location) =>
  (isStop(from) ? ROUTES[from] : []).map((route) => ({
    to: route.to,
    /** Między stolicą a Piracką Przystanią pływa się statkiem. */
    bySea: from === 'town3' || route.to === 'town3',
    walk: fareOf(route, 'walk'),
    caravan: fareOf(route, 'caravan'),
    teleport: route.teleport,
  }))

const DESTINATION: Record<Stop | HuntingGround, string> = {
  altara: 'Meredith',
  ardulith: 'Agarakar',
  town3: 'Pirackiej Przystani',
  forest: 'Lasu Krętych Ścieżek',
  mountains: 'Gór Migotliwych',
  beach: 'plaży',
  cave: 'Groty Piratów',
}
/** Przenosi gracza na miejsce. W mieście może na niego czekać przygoda. */
export async function arrive(actor: Actor, to: Stop, story: string): Promise<ActionResult> {
  await actor.update({ location: to })
  const quest = isTown(to) ? await startRandomQuest(actor, 'city') : null
  const reached = actor.gendered('Dotarłeś', 'Dotarłaś')
  return done(`${story} ${reached} do ${DESTINATION[to]}.`, { goto: quest ?? LOCATION_PATHS[to] })
}

// --- bandyci ---------------------------------------------------------------------------------
/** Co piąta podróż drogą lub morzem kończy się zasadzką. */
const AMBUSH_CHANCE = 5
/** Walka z bandytami męczy bardziej niż spokojna droga. */
const AMBUSH_ENERGY = 1
const BANDIT_MAX = 500
/** Bandyci zabierają od 5 do 15% złota i mithrilu. */
const LOOTED_PERCENT = [5, 15] as const

/** Bandyta jest dokładnie taki, jakiego wylosowano, i ma tyle życia, co wytrzymałości. */
function bandit(): MonsterSpec {
  const stat = () => rng.int(1, BANDIT_MAX)
  const endurance = stat()
  const expRoll = stat()
  const expLimit = stat()
  // Gdy drugi rzut wypadnie niżej od pierwszego, dolną granicą jest liczba o dwa od niego większa.
  const expMin = expRoll <= expLimit ? expRoll : Math.min(expLimit + 2, expRoll)
  return {
    id: null,
    name: 'Bandyta',
    level: 1,
    hp: endurance,
    endurance,
    strength: stat(),
    agility: stat(),
    speed: stat(),
    expMin,
    expMax: Math.max(expRoll, expLimit),
    goldMin: 1,
    goldMax: BANDIT_MAX,
    exact: true,
  }
}

/** Zabiera część majątku i życie. Dusza zostaje tam, skąd gracz wyruszył. */
async function robAndKill(actor: Actor, from: Stop): Promise<string> {
  const share = (owned: number) => Math.ceil((Math.max(0, owned) * rng.int(...LOOTED_PERCENT)) / 100)
  const gold = share(actor.row.gold)
  const mithril = share(await actor.amountOf('mithril'))
  await actor.take('mithril', mithril)
  await exhaust(actor, AMBUSH_ENERGY)
  await actor.update({ gold: actor.row.gold - gold, hp: 0, location: from })
  return (
    `${actor.gendered('Straciłeś', 'Straciłaś')} życie, [b]${formatNumber(gold)}[/b] sztuk złota ` +
    `oraz [b]${formatNumber(mithril)}[/b] sztuk mithrilu!`
  )
}
/** Poległy w mieście trafia do uzdrowiciela, a w dziczy na pustelnika. */
const graveAt = (from: Stop): string => (isTown(from) ? PLACES.hospital.path : LOCATION_PATHS[from])

const SLEEPY_DEATH =
  'Podróż wydaje ci się błoga i rozkoszna. Ptaszki ćwierkają, motylki fruwają, a ty masz wrażenie, że unosisz ' +
  'się w powietrzu. Hipnotyzujące ruchy konia usypiają cię. Stajesz się coraz bardziej senny... Nagle zza krzaków ' +
  'wylatuje potok strzał, z których jedna nie chybia celu. Równocześnie wybiega na ścieżkę banda złoczyńców, ' +
  'ostatecznie pozbawiając cię życia. Herszt szajki podchodzi i przeszukuje twoje ciało oraz ekwipunek.\n\n'
const AMBUSH =
  'Podróżując do celu, nagle widzisz, jak z pobocza drogi wyskakują bandyci. Po chwili rozpoczyna się walka. ' +
  'Jeden z bandytów biegnie wprost na ciebie. Szybko przygotowujesz się do walki.'
const PEACEFUL = 'Podróż przebiegała spokojnie, po pewnym czasie widzisz przed sobą cel swej podróży.'
const TELEPORTED = 'Przechodzisz przez portal i po chwili jesteś na miejscu.'

async function payFare(actor: Actor, { energy, gold }: Fare): Promise<void> {
  await exhaust(actor, energy)
  await actor.update({ gold: actor.row.gold - gold })
}

interface Journey {
  from: Stop
  to: Stop
  fare: Fare
}

export async function travel(actor: Actor, to: Stop, means: Means): Promise<ActionResult> {
  actor.requireAlive('Nie możesz podróżować, ponieważ jesteś martwy!')
  const from = actor.row.location as Stop
  const route = must(
    ROUTES[from].find((candidate) => candidate.to === to),
    'Nikt stąd tam nie jeździ.',
  )
  const fare = fareOf(route, means) ?? fail('Prowadzi tam tylko magiczny portal.')
  if (actor.row.energy < fare.energy) fail('Nie masz energii, aby podróżować!')
  // Pieszo można iść nawet z długami.
  if (fare.gold && actor.row.gold < fare.gold) fail('Nie masz tyle pieniędzy!')
  if (means !== 'teleport' && rng.int(1, AMBUSH_CHANCE) === AMBUSH_CHANCE) {
    return ambush(actor, { from, to, fare })
  }
  await payFare(actor, fare)
  return arrive(actor, to, means === 'teleport' ? TELEPORTED : PEACEFUL)
}

async function ambush(actor: Actor, journey: Journey): Promise<ActionResult> {
  const { from, fare } = journey
  if (actor.row.energy < fare.energy + AMBUSH_ENERGY) {
    const losses = await robAndKill(actor, from)
    return done(SLEEPY_DEATH + losses, { tone: 'danger', goto: graveAt(from) })
  }
  await actor.update({ location: 'travel' })
  const goto = await startTurnFight(actor, [bandit()], {
    returnTo: LOCATION_PATHS.travel,
    origin: TRAVEL_FIGHT,
    data: journey,
  })
  return done(AMBUSH, { tone: 'danger', goto })
}

onFightEnd(TRAVEL_FIGHT, async (actor, { outcome, data }) => {
  const { from, to, fare } = data as Journey
  if (outcome === 'defeat') {
    const losses = await robAndKill(actor, from)
    const story =
      'Niestety tym razem przeznaczenie okazało się silniejsze od ciebie. Ostatnim obrazem, jaki pamiętasz, ' +
      'jest spadająca na twoją głowę szabla bandyty. '
    return { message: story + losses, tone: 'danger', goto: graveAt(from) }
  }
  await payFare(actor, { ...fare, energy: fare.energy + AMBUSH_ENERGY })
  const story =
    outcome === 'victory'
      ? 'Po pokonaniu przeciwników ponownie wyruszasz w drogę. Tym razem przebiega ona bez niespodzianek.'
      : 'Bandyci zostają daleko w tyle, a ty bez dalszych niespodzianek docierasz do celu.'
  return arrive(actor, to, story)
})

/** Najbliższe miasto: dokąd prowadzi ścieżka z okolicy i dokąd wraca dusza poległego. */
export const NEAREST_TOWN: Record<HuntingGround, 'altara' | 'ardulith' | 'town3'> = {
  forest: 'altara',
  mountains: 'ardulith',
  beach: 'town3',
  cave: 'town3',
}
