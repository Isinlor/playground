import type { Stat } from '@orodlin/shared'
import type { Player } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { crimeStats, eclipseFactor } from './common.ts'

/** Szpiegowanie i zabijanie chowańców innych graczy. */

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
