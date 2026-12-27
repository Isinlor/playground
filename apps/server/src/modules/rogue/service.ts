import { playerTag, plural, STATS, type Stat } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { effectiveStats, equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import type { Player } from '../../core/schema.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { activeEvent, imprison } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'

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
  const { verdict, charge, duration, bail, message, victimId, notice } = arrest
  await imprison(actor.tx, actor, { verdict, duration, bail, canEscape: true })
  const term = `${duration} ${plural(duration, 'reset', 'resety', 'resetów')}`
  await actor.log(
    `Zostałeś wtrącony do więzienia na ${term} za ${charge}. Możesz wyjść z więzienia za kaucją: ${bail}.`,
    'jail',
  )
  await addLog(actor.tx, victimId, notice(playerTag(actor)), 'rogue')
  return done(message, { tone: 'danger', goto: '/lochy' })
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
