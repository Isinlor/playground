import {
  formatDecimal,
  formatNumber,
  type Location,
  playerTag,
  plural,
  STATS,
  type Stat,
} from '@orodlin/shared'
import { and, eq, inArray, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { effectiveStats, equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import type { NewItem } from '../../core/inventory.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { type Player, players } from '../../core/schema.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { activeEvent, imprison } from '../../core/world.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { sleepingPlayers } from '../houses/service.ts'
import { type OffenceKind, rogueEscapes, rogueOffences } from './schema.ts'

/**
 * Wspólne zasady przestępstw łotrzyka: jego cechy, opis szansy, warunki wstępne
 * i osadzenie w lochach. Każde przestępstwo ma własny wzór na szansę i energię.
 */

/** Opis szansy powodzenia pokazywany łotrzykowi zamiast liczby (dawne `showProbablility`). */
export function chanceLabel(chance: number): string {
  if (chance <= 5) return 'wręcz niemożliwa'
  if (chance <= 20) return 'nikła szansa'
  if (chance <= 40) return 'nie będzie łatwo'
  if (chance <= 60) return 'na dwoje babka wróżyła'
  if (chance <= 80) return 'całkiem prawdopodobna'
  if (chance < 90) return 'dość łatwa'
  return 'bułka z masłem'
}

const isStat = (value: string | null): value is Stat => STATS.some((stat) => stat === value)

/** Cechy łotrzyka z premią ekwipunku i błogosławieństwa. */
export async function crimeStats(tx: Executor, player: Player): Promise<Record<Stat, number>> {
  const stats = effectiveStats(player, await equippedItems(tx, player.id))
  if (isStat(player.blessing)) stats[player.blessing] += player.blessingValue
  return stats
}
/** Udana akcja zużywa błogosławieństwo, które ją wspomogło. */
export async function spendCrimeBlessing(actor: Actor): Promise<void> {
  if (isStat(actor.row.blessing)) await actor.update({ blessing: null, blessingValue: 0 })
}

/** Mnożnik szansy każdej akcji łotrzyka podczas zaćmienia słońca. */
export async function eclipseFactor(tx: Executor): Promise<number> {
  const eclipse = await activeEvent(tx, 'eclipse')
  return eclipse?.main ? eclipse.strength : 1
}

/** Odmawia, gdy gracz nie jest łotrzykiem albo nie może teraz popełnić przestępstwa; pobiera energię. */
export async function beginCrime(actor: Actor, energy: number): Promise<void> {
  if (actor.row.class !== 'rogue') fail('Tylko łotrzyk potrafi takie rzeczy.')
  actor.requireAlive('Nie możesz wykonać tej czynności, jesteś martwy!')
  if (actor.row.immune) fail('Nie możesz wykonać tej czynności, posiadasz immunitet!')
  await actor.spendEnergy(energy, 'Jesteś zbyt zmęczony, odpocznij!')
}

/**
 * Osadza przyłapanego łotrzyka w lochach i zwraca długość wyroku w resetach.
 * Niedawnemu uciekinierowi dolicza resety, których wtedy nie odsiedział.
 */
export async function jailRogue(
  tx: Tx,
  actor: Actor,
  sentence: { verdict: string; duration: number; bail: number },
): Promise<number> {
  const [record] = await tx.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, actor.id))
  const penalty = record && record.rememberedResets > 0 ? record.unservedResets + 1 : 0
  const duration = sentence.duration + penalty
  await imprison(tx, actor, { ...sentence, duration, canEscape: true })
  return duration
}

export interface Arrest {
  verdict: string
  /** Za co: „za szpiegostwo”, „za skrytobójstwo”. */
  charge: string
  /** Wyrok w resetach. */
  duration: number
  bail: number
  /** Komunikat dla schwytanego. */
  message: string
  victimId: number
  /** Wpis w dzienniku ofiary; dostaje odnośnik do łotrzyka. */
  notice: (rogue: string) => string
}
/** Nieudane przestępstwo: łotrzyk trafia do lochów, a ofiara dowiaduje się, kto to był (dawne `go2jail`). */
export async function arrestRogue(actor: Actor, arrest: Arrest): Promise<ActionResult> {
  const { verdict, charge, bail, message, victimId, notice } = arrest
  const duration = await jailRogue(actor.tx, actor, { verdict, duration: arrest.duration, bail })
  const term = `${duration} ${plural(duration, 'reset', 'resety', 'resetów')}`
  await actor.log(
    `Zostałeś wtrącony do więzienia na ${term} za ${charge}. Możesz wyjść z więzienia za kaucją: ${bail}.`,
    'jail',
  )
  await addLog(actor.tx, victimId, notice(playerTag(actor)), 'rogue')
  return done(message, { tone: 'danger', goto: '/lochy' })
}

// --- powtórki -----------------------------------------------------------------------
/** Ile razy od ostatniego resetu łotrzyk próbował już szczęścia u każdej z ofiar. */
export async function offencesAgainst(
  tx: Executor,
  rogueId: number,
  kind: OffenceKind,
  targetIds: readonly number[],
): Promise<Map<number, number>> {
  if (!targetIds.length) return new Map()
  const rows = await tx
    .select({ targetId: rogueOffences.targetId, times: rogueOffences.times })
    .from(rogueOffences)
    .where(
      and(
        eq(rogueOffences.rogueId, rogueId),
        eq(rogueOffences.kind, kind),
        inArray(rogueOffences.targetId, [...targetIds]),
      ),
    )
  return new Map(rows.map(({ targetId, times }) => [targetId, times]))
}
/** Zapamiętuje kolejną próbę; do resetu każda następna będzie trudniejsza. */
export async function countOffence(tx: Tx, rogueId: number, kind: OffenceKind, targetId: number) {
  await tx
    .insert(rogueOffences)
    .values({ rogueId, kind, targetId })
    .onConflictDoUpdate({
      target: [rogueOffences.rogueId, rogueOffences.kind, rogueOffences.targetId],
      set: { times: sql`${rogueOffences.times} + 1` },
    })
}

// --- kradzieże ----------------------------------------------------------------------
/** Mnożniki zdarzeń świata: wzmożone patrole w danym miejscu i zaćmienie słońca. */
export interface CrimeWeather {
  patrols: number
  eclipse: number
}
export async function crimeWeather(tx: Executor, location: Location): Promise<CrimeWeather> {
  const patrols = await activeEvent(tx, 'high_crime')
  return {
    patrols: patrols?.main && patrols.location === location ? patrols.strength : 1,
    eclipse: await eclipseFactor(tx),
  }
}

/** U pasera skradziony przedmiot jest prawie nic niewart. */
export const stolenItem = (spec: NewItem): NewItem => ({ ...spec, value: 1 })

/** Jaką część zapasu (0,01–0,1) łotrzyk zdoła unieść; im lepszy złodziej, tym większy worek. */
export const haulShare = (robbery: number): number =>
  Math.min(rng.int(Math.max(1, Math.ceil(robbery / 20)), Math.max(1, Math.ceil(robbery / 5))), 10) / 100

/** Nagroda za złodziejski kunszt, wspólna dla wszystkich kradzieży. */
export const theftExp = (level: number): number => level * 20

export interface Loot {
  /** Opis udanej kradzieży dla łotrzyka. */
  message: string
  /** Wpis w dzienniku okradzionego; łotrzyk pozostaje nieznany. */
  notice: string
  exp: number
  /** O ile wzrasta złodziejstwo. */
  robbery: number
}
export interface Theft {
  energy: number
  /** Szansa powodzenia w procentach. */
  chance: number
  victimId: number
  /** Licznik powtórek, który rośnie bez względu na wynik; `targetId` to gracz albo klan. */
  offence: { kind: OffenceKind; targetId: number }
  /** Zabiera łup ofierze i oddaje go łotrzykowi. Wywoływane tylko po udanym rzucie. */
  loot: () => Promise<Loot>
  /** Co czeka łotrzyka, gdy go złapią, oraz ile się na tym nauczy. */
  failure: Omit<Arrest, 'victimId'> & { robbery: number }
}
/** Przebieg każdej kradzieży: energia, rzut, a potem łup albo lochy. */
export async function commitTheft(actor: Actor, theft: Theft): Promise<ActionResult> {
  await beginCrime(actor, theft.energy)
  await countOffence(actor.tx, actor.id, theft.offence.kind, theft.offence.targetId)
  if (rng.int(1, 100) > theft.chance) {
    await actor.raise('robbery', theft.failure.robbery)
    return arrestRogue(actor, { ...theft.failure, victimId: theft.victimId })
  }
  const { message, notice, exp, robbery } = await theft.loot()
  await addLog(actor.tx, theft.victimId, notice, 'rogue')
  await spendCrimeBlessing(actor)
  await actor.raise('robbery', robbery)
  const promotion = await actor.gainExp(exp)
  const summary =
    `Na kradzież ${actor.gendered('zużyłeś', 'zużyłaś')} energii: ${formatDecimal(theft.energy)}, ` +
    `${actor.gendered('otrzymałeś', 'otrzymałaś')} ${formatNumber(exp)} PD, ` +
    `a umiejętność złodziejstwo wzrosła o ${formatDecimal(robbery)}.`
  return done([message, summary, promotion].filter(Boolean).join('\n'))
}

// --- kramy na targowisku ------------------------------------------------------------
const STALL_CHANCE = { min: 5, max: 50 }
const STALL_SENTENCE = { levelsPerReset: 5, max: 20 }
const STALL_FAILURE_LESSON = 0.1

export const stallTheftEnergy = (level: number): number => level / 5
export const stallTheftBail = (level: number): number => 2 * (100 * level ** 2 + 5000)

export interface StallKeeper {
  level: number
  hp: number
  immune: boolean
  asleep: boolean
}
/** Szansa (w procentach) na okradzenie kramu; `times` to liczba prób u tego sprzedawcy od resetu. */
export function stallTheftChance(
  rogue: { stats: Record<Stat, number>; level: number; robbery: number },
  keeper: StallKeeper,
  times = 0,
  weather: CrimeWeather = { patrols: 1, eclipse: 1 },
): number {
  const { stats, level, robbery } = rogue
  const talent = 10 + 3 * (stats.intelligence * stats.speed * stats.agility) ** (1 / 4) + robbery
  let chance = ((keeper.asleep ? 2 : 1) * talent) / (3 * level) / 2 ** times
  if (keeper.immune) chance -= 25 * keeper.level
  if (keeper.hp <= 0) chance *= 1.25
  const best = Math.min(chance * weather.patrols, STALL_CHANCE.max) * (2 / 3) ** times
  return Math.max(0, Math.round(Math.round(Math.max(STALL_CHANCE.min - times, best)) * weather.eclipse))
}

/** Szanse łotrzyka na okradzenie kramów podanych sprzedawców. */
export async function stallTheftOdds(
  tx: Executor,
  player: Player,
  keeperIds: readonly number[],
): Promise<Map<number, number>> {
  const ids = [...new Set(keeperIds)]
  if (!ids.length) return new Map()
  const rogue = { stats: await crimeStats(tx, player), level: player.level, robbery: player.robbery }
  const weather = await crimeWeather(tx, player.location)
  const times = await offencesAgainst(tx, player.id, 'stall_theft', ids)
  const asleep = await sleepingPlayers(tx, ids)
  const keepers = await tx
    .select({ id: players.id, level: players.level, hp: players.hp, immune: players.immune })
    .from(players)
    .where(inArray(players.id, ids))
  return new Map(
    keepers.map((keeper) => [
      keeper.id,
      stallTheftChance(rogue, { ...keeper, asleep: asleep.has(keeper.id) }, times.get(keeper.id), weather),
    ]),
  )
}

/** Okrada kram gracza na dowolnym rynku; `loot` przenosi łup i opisuje go. */
export async function stealFromStall(
  actor: Actor,
  keeperId: number,
  loot: Theft['loot'],
): Promise<ActionResult> {
  const { level } = actor.row
  const odds = await stallTheftOdds(actor.tx, actor.row, [keeperId])
  return commitTheft(actor, {
    energy: stallTheftEnergy(level),
    chance: odds.get(keeperId)!,
    victimId: keeperId,
    offence: { kind: 'stall_theft', targetId: keeperId },
    loot,
    failure: {
      verdict: 'Próba kradzieży przedmiotu z rynku',
      charge: 'próbę kradzieży przedmiotu z rynku',
      duration: Math.min(Math.ceil(level / STALL_SENTENCE.levelsPerReset), STALL_SENTENCE.max),
      bail: stallTheftBail(level),
      robbery: STALL_FAILURE_LESSON,
      message:
        `Kiedy ${actor.gendered('próbowałeś', 'próbowałaś')} ukraść przedmiot z rynku, sprzedawca zauważył Cię ` +
        'i zaalarmował strażników. Błyskawicznie Cię otoczyli i zmusili do poddania. ' +
        `I tak oto ${actor.gendered('znalazłeś', 'znalazłaś')} się w lochach.`,
      notice: (rogue) =>
        `${actor.gendered('Mieszkaniec', 'Mieszkanka')} ${rogue} ${actor.gendered('próbował', 'próbowała')} ` +
        'okraść Twój kram. Na szczęście zauważyłeś to w porę i zaalarmowałeś strażników, ' +
        `którzy natychmiast ${actor.gendered('go', 'ją')} pojmali.`,
    },
  })
}

// --- chowańce -----------------------------------------------------------------------
export type CoreCrime = 'espionage' | 'assassination'
export interface CoreTarget {
  speciesId: number
  attack: number
  defence: number
  speed: number
  /** Umiejętność szpiegostwa właściciela; utrudnia tylko szpiegowanie. */
  ownerEspionage?: number
}

export const coreCrimeEnergy = (crime: CoreCrime, speciesId: number): number =>
  crime === 'espionage' ? speciesId / 2 : speciesId * 3

const clamp = (value: number, min: number, max: number) => Math.round(Math.max(min, Math.min(value, max)))

/** Szansa (w procentach) na wyszpiegowanie lub zabicie chowańca innego gracza. */
export function coreCrimeChance(
  crime: CoreCrime,
  rogue: { stats: Record<Stat, number>; level: number; espionage: number },
  core: CoreTarget,
  eclipse = 1,
): number {
  const { stats } = rogue
  if (crime === 'espionage') {
    const cunning = 10 + 2 * (stats.intelligence ** 2 * stats.willpower) ** (1 / 4)
    const chance =
      cunning / (1 + core.speciesId / 2.5) + rogue.espionage - (core.ownerEspionage ?? 0) - core.speed
    return Math.round(clamp(chance, 5, 90) * eclipse)
  }
  const finesse = (stats.intelligence + stats.speed + stats.agility) / (rogue.level + core.speciesId)
  return Math.round(clamp(finesse - (core.attack + core.defence + core.speed), 5, 80) * eclipse)
}

/** Szanse łotrzyka wobec wielu chowańców naraz, do listy na arenie lub rynku. */
export async function coreCrimeOdds(tx: Executor, player: Player) {
  const rogue = { stats: await crimeStats(tx, player), level: player.level, espionage: player.espionage }
  const eclipse = await eclipseFactor(tx)
  return (crime: CoreCrime, core: CoreTarget): number => coreCrimeChance(crime, rogue, core, eclipse)
}

/** Ile z pięciu informacji o chowańcu zdobędzie szpieg. */
export function coreFactsLearned(espionage: number, speciesId: number): 1 | 3 | 5 {
  const factor = espionage / speciesId
  return factor > 20 ? 5 : factor > 10 ? 3 : 1
}

/**
 * Czy na graczu dokonano udanego zamachu: do najbliższego resetu nikt nie zdoła go wskrzesić.
 * Zamachy należą do cechu złodziei; dopóki nie zapisuje on ich nigdzie, nikt nie jest ofiarą.
 */
export async function isAssassinated(_tx: Executor, _playerId: number): Promise<boolean> {
  return false
}
