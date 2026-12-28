import { escapeBBCode, formatDecimal, formatNumber, type Stat } from '@orodlin/shared'
import { inArray } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { items } from '../../core/schema.ts'
import {
  type CombatSkill,
  dodgeGain,
  type Fighter,
  type GearSlot,
  type Ring,
  ringBreaks,
  statLoss,
} from './engine.ts'
import type { WearReport } from './fighter.ts'

/** Skutki walki dla jednego gracza; w serii walk sumują się, a zapisuje je na końcu `settle`. */
export interface Aftermath {
  gold: number
  exp: number
  gains: Record<CombatSkill | 'dodge', number>
  wear: WearReport
  brokenRings: Ring[]
  lostStat: { stat: Stat; amount: number } | null
  /** Opisy zdobytych poziomów. */
  levelUps: string[]
}
export const newAftermath = (): Aftermath => ({
  gold: 0,
  exp: 0,
  gains: { attack: 0, shooting: 0, magic: 0, dodge: 0 },
  wear: {},
  brokenRings: [],
  lostStat: null,
  levelUps: [],
})

/** Przepisuje do skutków to, czego gracz nauczył się w walce; w następnej walce z serii już to umie. */
export function learn(aftermath: Aftermath, fighter: Pick<Fighter, 'skills' | 'gains' | 'dodges'>): void {
  const gains = { ...fighter.gains, dodge: dodgeGain(fighter.dodges) }
  for (const [skill, gain] of Object.entries(gains) as [CombatSkill | 'dodge', number][]) {
    aftermath.gains[skill] += gain
    fighter.skills[skill] += gain
  }
  fighter.gains = { attack: 0, shooting: 0, magic: 0 }
  fighter.dodges = 0
}
/** Po walce każdy noszony pierścień może pęknąć. */
export function testRings(aftermath: Aftermath, rings: readonly Ring[]): void {
  aftermath.brokenRings.push(
    ...rings.filter((ring) => ringBreaks(ring) && !aftermath.brokenRings.includes(ring)),
  )
}
/** Śmierć w walce odbiera część losowej cechy. */
export function mourn(aftermath: Aftermath, fallen: Parameters<typeof statLoss>[0]): void {
  aftermath.lostStat = statLoss(fallen)
}

/** Zapisuje zdobycze i straty: złoto, doświadczenie, umiejętności, pierścienie i utraconą cechę. */
export async function settle(actor: Actor, aftermath: Aftermath): Promise<void> {
  const { gold, exp, gains, brokenRings, lostStat } = aftermath
  await actor.earn(gold)
  const levelUp = await actor.gainExp(exp)
  if (levelUp) aftermath.levelUps.push(levelUp)
  for (const [skill, gain] of Object.entries(gains) as [CombatSkill | 'dodge', number][]) {
    await actor.raise(skill, gain)
  }
  if (brokenRings.length) {
    const ids = brokenRings.map(({ id }) => id)
    await actor.tx.delete(items).where(inArray(items.id, ids))
  }
  if (lostStat) {
    const left = Math.max(0, actor.row[lostStat.stat] - lostStat.amount)
    await actor.update({ [lostStat.stat]: Math.round(left * 1000) / 1000 })
  }
}

// --- opis ------------------------------------------------------------------------------
const GAIN_LABELS: Record<CombatSkill | 'dodge', string> = {
  dodge: 'uniki',
  attack: 'walka bronią',
  shooting: 'strzelanie',
  magic: 'rzucanie czarów',
}
const STAT_LOSS_LABELS: Record<Stat, string> = {
  strength: 'siły',
  agility: 'zręczności',
  intelligence: 'inteligencji',
  willpower: 'siły woli',
  speed: 'szybkości',
  endurance: 'wytrzymałości',
}
const wearLine = (loses: string, breaks: string) => (points: number, gone: boolean) =>
  gone ? `${breaks} zniszczeniu!` : `${loses} [b]${points}[/b] wytrzymałości.`
const WEAR_LINES: Record<GearSlot, (points: number, gone: boolean) => string> = {
  weapon: wearLine('Twoja broń traci', 'Twoja broń ulega'),
  bow: wearLine('Twój łuk traci', 'Twój łuk ulega'),
  arrows: (points, gone) =>
    `Tracisz [b]${points}[/b] strzał z kołczanu.${gone ? ' Twój kołczan jest pusty!' : ''}`,
  armor: wearLine('Twoja zbroja traci', 'Twoja zbroja ulega'),
  shield: wearLine('Twoja tarcza traci', 'Twoja tarcza ulega'),
  legs: wearLine('Twoje nagolenniki tracą', 'Twoje nagolenniki ulegają'),
  helmet: wearLine('Twój hełm traci', 'Twój hełm ulega'),
  staff: wearLine('Twoja różdżka traci', 'Twoja różdżka ulega'),
}
export const describeWear = (wear: WearReport): string[] =>
  (Object.entries(wear) as [GearSlot, { points: number; gone: boolean }][]).map(([slot, { points, gone }]) =>
    WEAR_LINES[slot](points, gone),
  )

export const describeLostStat = ({ stat, amount }: NonNullable<Aftermath['lostStat']>): string =>
  `[b]${formatDecimal(amount)}[/b] ${STAT_LOSS_LABELS[stat]}`

/** Zdobycze i straty jako kolejne linie BBCode. */
export function describeAftermath(actor: Actor, aftermath: Aftermath): string[] {
  const lines: string[] = []
  const { gold, exp, gains, wear, brokenRings, lostStat, levelUps } = aftermath
  if (gold || exp) {
    lines.push(
      `[b]${escapeBBCode(actor.name)}[/b] otrzymuje [b]${formatNumber(exp)}[/b] PD oraz ` +
        `[b]${formatNumber(gold)}[/b] sztuk złota.`,
    )
  }
  const learnt = (Object.entries(gains) as [CombatSkill | 'dodge', number][])
    .filter(([, gain]) => gain >= 0.0005)
    .map(([skill, gain]) => `[b]${formatDecimal(gain)}[/b] w umiejętności ${GAIN_LABELS[skill]}`)
  if (learnt.length) lines.push(`${actor.gendered('Zdobyłeś', 'Zdobyłaś')}: ${learnt.join(', ')}.`)
  lines.push(...levelUps, ...describeWear(wear))
  for (const { name } of brokenRings) lines.push(`Twój [b]${escapeBBCode(name)}[/b] ulega zniszczeniu!`)
  if (lostStat) lines.push(`${actor.gendered('Straciłeś', 'Straciłaś')} ${describeLostStat(lostStat)}.`)
  return lines
}
