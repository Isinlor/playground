import { formatDecimal, formatNumber, type LogCategory, phpRound } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import type { NewItem } from '../../core/inventory.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { type CrimeWeather, countOffence, drainEnergy, spendCrimeBlessing } from './common.ts'
import type { OffenceKind } from './schema.ts'

/** U pasera skradziony przedmiot jest prawie nic niewart. */
export const stolenItem = (spec: NewItem): NewItem => ({ ...spec, value: 1 })

/** Ile punktów złodziejstwa daje jeden procent zapasu: w najgorszym i w najlepszym razie. */
export interface Grip {
  worst: number
  best: number
}
/** Garść monet z sakiewki. */
const LIGHT_GRIP: Grip = { worst: 20, best: 5 }
/** Kilkaset sztuk naraz wynosi się trudniej niż garść monet z sakiewki. */
export const HEAVY_GRIP: Grip = { worst: 30, best: 10 }
const MAX_HAUL_PERCENT = 10
/** Jaką część zapasu (0,01–0,1) łotrzyk zdoła unieść; im lepszy złodziej, tym większy worek. */
export function haulShare(robbery: number, { worst, best }: Grip = LIGHT_GRIP): number {
  const percent = (points: number) => Math.max(1, Math.ceil(robbery / points))
  return Math.min(rng.int(percent(worst), percent(best)), MAX_HAUL_PERCENT) / 100
}
/** Ile sztuk z zapasu znika w worku. */
export const haulOf = (stock: number, robbery: number, grip?: Grip): number =>
  Math.ceil(stock * haulShare(robbery, grip))

/** Z każdą próbą u tej samej ofiary szansa spada do dwóch trzecich poprzedniej. */
export const fading = (value: number, times: number): number => value * (2 / 3) ** times
/** Szansa kradzieży u ofiary, którą łotrzyk nachodził już `times` razy; do piątej próby nigdy zerowa. */
export function repeatedTheftChance(
  chance: number,
  times: number,
  max: number,
  { patrols, eclipse }: CrimeWeather,
): number {
  const likely = Math.min(chance * patrols, max)
  return Math.max(0, phpRound(phpRound(Math.max(5 - times, likely)) * eclipse))
}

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
  /** Dział dziennika, do którego trafi wpis okradzionego. */
  category?: LogCategory
  /** Licznik powtórek; `targetId` to gracz albo klan. */
  offence: { kind: OffenceKind; targetId: number }
  /** Zabiera łup ofierze i oddaje go łotrzykowi. Wywoływane tylko po udanym rzucie. */
  loot: () => Promise<Loot>
  failure: Failure
}
/**
 * Co czeka łotrzyka, gdy go złapią (zwykle `arrestRogue`). Wpadka uczy złodziejstwa i zapada
 * w pamięć ofierze, chyba że nikt się nią nie przejął.
 */
export interface Failure {
  robbery: number | null
  /** Co zapamięta ofiara, jeśli coś innego niż po udanej kradzieży. */
  kind?: OffenceKind
  caught: () => Promise<ActionResult>
}
/** Przebieg każdej kradzieży: energia, rzut, a potem łup albo lochy. Warunki sprawdza wywołujący. */
export async function commitTheft(actor: Actor, theft: Theft): Promise<ActionResult> {
  const { kind, targetId } = theft.offence
  await drainEnergy(actor, theft.energy)
  if (rng.int(1, 100) > theft.chance) {
    const { robbery, caught } = theft.failure
    if (robbery !== null) {
      await countOffence(actor.tx, actor.id, theft.failure.kind ?? kind, targetId)
      await actor.raise('robbery', robbery)
    }
    return caught()
  }
  await countOffence(actor.tx, actor.id, kind, targetId)
  const { message, notice, exp, robbery } = await theft.loot()
  await addLog(actor.tx, theft.victimId, notice, theft.category ?? 'rogue')
  await spendCrimeBlessing(actor)
  await actor.raise('robbery', robbery)
  const promotion = await actor.gainExp(exp)
  const summary =
    `Na kradzież ${actor.gendered('zużyłeś', 'zużyłaś')} energii: ${formatDecimal(theft.energy)}, ` +
    `${actor.gendered('otrzymałeś', 'otrzymałaś')} ${formatNumber(exp)} PD, ` +
    `a umiejętność złodziejstwo wzrosła o ${formatDecimal(robbery)}.`
  return done([message, summary, promotion].filter(Boolean).join('\n'))
}
