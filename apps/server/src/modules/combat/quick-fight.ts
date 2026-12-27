import { escapeBBCode } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import {
  addWear,
  applyGains,
  applyReward,
  applyRingWear,
  applyStatLoss,
  describeAftermath,
  newAftermath,
} from './aftermath.ts'
import {
  type Beast,
  DEFAULT_RULES,
  escapes,
  type FightRules,
  fightOut,
  type MonsterSpec,
  spoils,
  summon,
} from './engine.ts'
import { hpWithoutBlessing, loadFighter, saveFighter, takeBlessing } from './fighter.ts'

export type Outcome = 'victory' | 'defeat' | 'draw'
/** Najwięcej walk rozgrywanych jednym kliknięciem. */
export const MAX_REPEATS = 100

export interface QuickFightOptions extends Partial<Omit<FightRules, 'maxRounds'>> {
  /** Ile razy z rzędu walczyć z tymi samymi przeciwnikami; przerywa porażka albo remis. */
  repeat?: number
}
export interface FightResult {
  outcome: Outcome
  /** Liczba stoczonych walk; wygrane są wszystkie oprócz ostatniej, o której mówi `outcome`. */
  fights: number
  gold: number
  exp: number
  /** Przebieg cios po ciosie (BBCode); pusty, gdy walk było więcej niż jedna. */
  report: string[]
  /** Wynik, zdobycze i straty (BBCode), linia po linii. */
  summary: string[]
}

export const DEFEAT_PROSE =
  '[i]Oślepiająca gwiazda bólu eksploduje w twojej głowie. Powoli padasz na kolana przed przeciwnikiem. ' +
  'Ostatkiem sił widzisz w zwolnionym tempie, jak jego cios spada na twe ciało. ' +
  'Potem następuje już tylko ciemność…[/i]'

/** Łączy stojących obok siebie jednakowych przeciwników w stada. */
export function musterHerds(specs: readonly MonsterSpec[]): Beast[] {
  const herds: { spec: MonsterSpec; size: number }[] = []
  for (const spec of specs) {
    const last = herds.at(-1)
    if (last?.spec === spec) last.size++
    else herds.push({ spec, size: 1 })
  }
  return herds.map(({ spec, size }) => summon(spec, size))
}
export function listFoes(foes: readonly Pick<Beast, 'name' | 'size'>[]): string {
  const counts = new Map<string, number>()
  for (const { name, size } of foes) counts.set(name, (counts.get(name) ?? 0) + size)
  return [...counts].map(([name, size]) => `[b]${size} × ${escapeBBCode(name)}[/b]`).join(', ')
}

export const describeOutcome = (actor: Actor, foes: string, outcome: Outcome): string => {
  const fought = `${actor.gendered('Walczyłeś', 'Walczyłaś')} z: ${foes} `
  if (outcome === 'victory') return `${fought}i ${actor.gendered('zwyciężyłeś', 'zwyciężyłaś')}!`
  if (outcome === 'defeat') return `${fought}i niestety ${actor.gendered('przegrałeś', 'przegrałaś')}.`
  return `${fought}jednak walka pozostała nierozstrzygnięta.`
}

/**
 * Rozgrywa od razu całą walkę z podanymi potworami i zapisuje jej skutki: życie, manę, zużycie
 * ekwipunku, umiejętności, nagrody albo śmierć i utratę cech. Energię pobiera wywołujący.
 */
export async function quickFight(
  actor: Actor,
  enemies: readonly MonsterSpec[],
  { repeat = 1, ...options }: QuickFightOptions = {},
): Promise<FightResult> {
  actor.requireAlive('Nie możesz walczyć, ponieważ jesteś martwy!')
  if (!enemies.length || repeat < 1 || repeat > MAX_REPEATS)
    throw new Error('quickFight: nieprawidłowa walka')
  const rules: FightRules = { ...DEFAULT_RULES, ...options }
  const aftermath = newAftermath()
  const foes = listFoes(enemies.map(({ name }) => ({ name, size: 1 })))
  let report: string[] = []
  let outcome: Outcome = 'victory'
  let fights = 0
  while (fights < repeat && outcome === 'victory') {
    fights++
    const blessing = await takeBlessing(actor)
    const fighter = await loadFighter(actor.tx, actor.row, { blessing })
    const herds = musterHerds(enemies)
    report = []
    fightOut([fighter], herds, rules, (line) => report.push(line))
    fighter.hp = hpWithoutBlessing(fighter.hp, blessing)
    outcome = fighter.hp <= 0 ? 'defeat' : herds.some(({ hp }) => hp > 0) ? 'draw' : 'victory'

    addWear(aftermath, await saveFighter(actor, fighter))
    await applyGains(actor, aftermath, fighter)
    if (outcome === 'victory' && rules.rewards) {
      await applyReward(actor, aftermath, spoils(actor.row.level, herds))
    }
    if (outcome === 'defeat' && rules.statLoss) await applyStatLoss(actor, aftermath)
    await applyRingWear(actor, aftermath)
  }
  const summary = [describeOutcome(actor, foes, outcome)]
  if (fights > 1) summary.push(`Stoczone walki: [b]${fights}[/b].`)
  if (outcome === 'defeat') summary.push(DEFEAT_PROSE)
  summary.push(...describeAftermath(actor, aftermath))
  return {
    outcome,
    fights,
    gold: aftermath.gold,
    exp: aftermath.exp,
    report: fights === 1 ? report : [],
    summary,
  }
}

/** Ile razy na 10 uda się umknąć, zanim dojdzie do walki, niezależnie od szybkości. */
const LUCKY_ESCAPES = 2
/**
 * Próba ucieczki przed walką, gdy potwór dopiero staje na drodze. Udana daje nieco
 * doświadczenia; po nieudanej wywołujący powinien rozpocząć walkę.
 */
export async function escapeBeforeFight(
  actor: Actor,
  enemies: readonly MonsterSpec[],
): Promise<{ escaped: boolean; exp: number; message: string }> {
  const { stats } = await loadFighter(actor.tx, actor.row)
  const pursuit = Math.max(...enemies.map(({ speed }) => speed))
  const names = listFoes(enemies.map(({ name }) => ({ name, size: 1 })))
  if (!escapes({ level: actor.row.level, speed: stats.speed }, pursuit, LUCKY_ESCAPES)) {
    return { escaped: false, exp: 0, message: `Nie udało ci się uciec! Ścigają cię: ${names}.` }
  }
  const exp = enemies.reduce((sum, { level }) => sum + Math.max(2, Math.ceil(level / 10)), 0)
  const levelUp = await actor.gainExp(exp)
  const message = `Udało ci się uciec! Zdobywasz za to [b]${exp}[/b] PD. ${levelUp}`.trim()
  return { escaped: true, exp, message }
}
