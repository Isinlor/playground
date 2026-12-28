import { formatDecimal, formatNumber } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { rng } from '../../core/rng.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { type Arrest, arrestRogue } from './arrest.ts'
import { type CrimeStats, countOffence, drainEnergy, spendCrimeBlessing } from './common.ts'
import type { OffenceKind } from './schema.ts'

/** Wspólny przebieg wywiadu: u graczy, w strażnicach i w klanach. */

/** Tylu prób w ciągu jednego resetu nie warto przekraczać: ofiara ma się już na baczności. */
export const MAX_ESPIONAGES = 3

/** Spryt szpiega, od którego zaczyna się każdy wzór na szansę wywiadu. */
export const cunning = ({ intelligence, willpower }: Pick<CrimeStats, 'intelligence' | 'willpower'>) =>
  10 + 2 * (intelligence ** 2 * willpower) ** (1 / 4)

export interface Intelligence {
  /** Treść raportu (BBCode); trafia też do dziennika łotrzyka. */
  report: string
  exp: number
  /** O ile wzrasta szpiegostwo. */
  gain: number
}
export interface Espionage {
  energy: number
  /** Szansa powodzenia w procentach. */
  chance: number
  offence: { kind: OffenceKind; targetId: number }
  investigate: () => Promise<Intelligence>
  failure: Omit<Arrest, 'charge' | 'verdict'> & { verdict?: string; gain: number }
}

/** Przebieg każdego wywiadu; warunki sprawdza wywołujący. */
export async function commitEspionage(
  actor: Actor,
  { energy, chance, offence, investigate, failure }: Espionage,
): Promise<ActionResult & { report: string | null }> {
  await drainEnergy(actor, energy)
  await countOffence(actor.tx, actor.id, offence.kind, offence.targetId)
  if (rng.int(1, 100) > chance) {
    await actor.raise('espionage', failure.gain)
    const arrest = await arrestRogue(actor, { verdict: 'Szpiegostwo', charge: 'szpiegostwo', ...failure })
    return { ...arrest, report: null }
  }
  const { report, exp, gain } = await investigate()
  await spendCrimeBlessing(actor)
  await actor.log(report, 'espionage')
  await actor.raise('espionage', gain)
  const promotion = await actor.gainExp(exp)
  const summary =
    `Podczas szpiegowania ${actor.gendered('zużyłeś', 'zużyłaś')} energii: ${formatDecimal(energy)}, ` +
    `${actor.gendered('otrzymałeś', 'otrzymałaś')} ${formatNumber(exp)} PD, ` +
    `a umiejętność szpiegostwa wzrosła o ${formatDecimal(gain)}.`
  return done(['Twoje obserwacje nie poszły na marne!', summary, promotion].filter(Boolean).join('\n'), {
    report,
  })
}

/** Losuje, czego szpieg zdołał się dowiedzieć; `count` obejmujący wszystko zachowuje kolejność. */
export function learnSome<T>(facts: readonly T[], count: number): T[] {
  if (count >= facts.length) return [...facts]
  const left = [...facts]
  return Array.from({ length: count }, () => left.splice(rng.int(0, left.length - 1), 1)[0]!)
}

/** Ilu faktów dowiaduje się szpieg: progi przewagi malejąco, a na końcu wynik zupełnego nowicjusza. */
export function factsLearned(
  advantage: number,
  steps: readonly (readonly [above: number, facts: number])[],
  least: number,
): number {
  return steps.find(([above]) => advantage > above)?.[1] ?? least
}
