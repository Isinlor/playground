import { escapeBBCode, formatDecimal, formatNumber, type Stat } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { items } from '../../core/schema.ts'
import { type CombatSkill, dodgeGain, type Fighter, type GearSlot, ringBreaks, statLoss } from './engine.ts'
import type { WearReport } from './fighter.ts'

/** Skutki walki dla jednego gracza; kolejne walki z tej samej akcji sumują się. */
export interface Aftermath {
  gold: number
  exp: number
  gains: Record<CombatSkill | 'dodge', number>
  wear: WearReport
  brokenRings: string[]
  lostStats: Partial<Record<Stat, number>>
  /** Opisy zdobytych poziomów. */
  levelUps: string[]
}
export const newAftermath = (): Aftermath => ({
  gold: 0,
  exp: 0,
  gains: { attack: 0, shooting: 0, magic: 0, dodge: 0 },
  wear: {},
  brokenRings: [],
  lostStats: {},
  levelUps: [],
})

export function addWear(aftermath: Aftermath, wear: WearReport): void {
  for (const [slot, { points, gone }] of Object.entries(wear) as [
    GearSlot,
    WearReport[GearSlot] & object,
  ][]) {
    aftermath.wear[slot] = { points: (aftermath.wear[slot]?.points ?? 0) + points, gone }
  }
}

/** Umiejętności rosną od celnych ciosów i udanych uników. */
export async function applyGains(
  actor: Actor,
  aftermath: Aftermath,
  { gains, dodges }: Pick<Fighter, 'gains' | 'dodges'>,
): Promise<void> {
  const all = { ...gains, dodge: dodgeGain(dodges) }
  for (const [skill, gain] of Object.entries(all) as [CombatSkill | 'dodge', number][]) {
    await actor.raise(skill, gain)
    aftermath.gains[skill] += gain
  }
}

export async function applyReward(
  actor: Actor,
  aftermath: Aftermath,
  { gold, exp }: { gold: number; exp: number },
): Promise<void> {
  aftermath.gold += gold
  aftermath.exp += exp
  await actor.earn(gold)
  const levelUp = await actor.gainExp(exp)
  if (levelUp) aftermath.levelUps.push(levelUp)
}

/** Śmierć w walce odbiera część losowej cechy. */
export async function applyStatLoss(actor: Actor, aftermath: Aftermath): Promise<void> {
  const { strength, agility, intelligence, willpower, speed, endurance, level } = actor.row
  const loss = statLoss(level, { strength, agility, intelligence, endurance, speed, willpower })
  if (!loss) return
  await actor.update({ [loss.stat]: Math.round((actor.row[loss.stat] - loss.amount) * 1000) / 1000 })
  aftermath.lostStats[loss.stat] = (aftermath.lostStats[loss.stat] ?? 0) + loss.amount
}

/** Po każdej walce noszony pierścień może pęknąć. */
export async function applyRingWear(actor: Actor, aftermath: Aftermath): Promise<void> {
  const rings = await actor.tx
    .select()
    .from(items)
    .where(and(eq(items.ownerId, actor.id), eq(items.place, 'equipped'), eq(items.type, 'ring')))
    .orderBy(items.id)
  for (const ring of rings) {
    if (!ringBreaks(ring)) continue
    await actor.tx.delete(items).where(eq(items.id, ring.id))
    aftermath.brokenRings.push(ring.name)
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

export const describeLostStats = (lost: Aftermath['lostStats']): string[] =>
  (Object.entries(lost) as [Stat, number][]).map(
    ([stat, amount]) => `[b]${formatDecimal(amount)}[/b] ${STAT_LOSS_LABELS[stat]}`,
  )

/** Zdobycze i straty jako kolejne linie BBCode. */
export function describeAftermath(actor: Actor, aftermath: Aftermath): string[] {
  const lines: string[] = []
  const { gold, exp, gains, wear, brokenRings, lostStats, levelUps } = aftermath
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
  for (const ring of brokenRings) lines.push(`Twój [b]${escapeBBCode(ring)}[/b] ulega zniszczeniu!`)
  const lost = describeLostStats(lostStats)
  if (lost.length) lines.push(`${actor.gendered('Straciłeś', 'Straciłaś')} ${lost.join(', ')}.`)
  return lines
}
