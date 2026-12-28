import { escapeBBCode } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { describeAftermath, learn, mourn, newAftermath, settle, testRings } from './aftermath.ts'
import {
  type Beast,
  clash,
  endBlessing,
  enlist,
  enlistAgain,
  escapes,
  type FightRules,
  herdSpoils,
  type MonsterSpec,
  pirateStat,
  summon,
  summonAgain,
  wipedWeapon,
} from './engine.ts'
import { recruit, saveVitals, saveWear, wipePoison } from './fighter.ts'

export type Outcome = 'victory' | 'defeat' | 'draw'

export interface QuickFightOptions extends Partial<Omit<FightRules, 'maxRounds'>> {
  /** Ile razy z rzędu walczyć z tymi samymi przeciwnikami. */
  repeat?: number
}
export interface FightResult {
  outcome: Outcome
  /** Liczba stoczonych walk. `outcome` mówi o całej serii: porażka kończy ją zawsze. */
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
 * Rozgrywa od razu serię walk ze stadem jednakowych potworów i zapisuje jej skutki: życie, manę, zużycie
 * ekwipunku, umiejętności, nagrody albo śmierć i utratę cech. Serię przerywa dopiero śmierć gracza; po walce
 * nierozstrzygniętej przychodzi następne stado. Energię pobiera wywołujący.
 */
export async function quickFight(
  actor: Actor,
  enemies: readonly MonsterSpec[],
  { repeat = 1, criticals = true, statLoss = true }: QuickFightOptions = {},
): Promise<FightResult> {
  actor.requireAlive('Nie możesz walczyć, ponieważ jesteś martwy!')
  const [spec] = enemies
  if (!spec || enemies.some((enemy) => enemy !== spec)) throw new Error('quickFight: to nie jest stado')
  const fighter = enlist(await recruit(actor.tx, actor.row))
  const herd = summon(spec, enemies.length)
  const aftermath = newAftermath()
  const tally = { victory: 0, defeat: 0, draw: 0 }
  let report: string[] = []
  let fights = 0
  while (fights < repeat && fighter.hp > 0) {
    if (fights++) {
      enlistAgain(fighter)
      summonAgain(herd)
    }
    report = []
    clash(fighter, herd, criticals, (line) => report.push(line))
    tally[fighter.hp <= 0 ? 'defeat' : herd.hp > 0 ? 'draw' : 'victory']++
    if (fighter.hp > 0 && herd.hp <= 0) {
      const { gold, exp } = herdSpoils(fighter.level, herd)
      aftermath.gold += gold
      aftermath.exp += exp
    }
    endBlessing(fighter)
    learn(aftermath, fighter)
    testRings(aftermath, fighter.rings)
  }
  // Kto przeżył serię, zdążył jeszcze raz przygotować broń, więc trucizna została na ostrzu.
  const wiped = fighter.hp < 0 && wipedWeapon(fighter)
  if (fighter.hp <= 0 && statLoss) mourn(aftermath, fighter)
  await actor.update({ blessing: null, blessingValue: 0 })
  await saveVitals(actor, fighter)
  aftermath.wear = await saveWear(actor, fighter)
  if (wiped) await wipePoison(actor, wiped)
  await settle(actor, aftermath)

  const outcome = tally.defeat ? 'defeat' : tally.victory ? 'victory' : 'draw'
  const foes = listFoes([{ name: spec.name, size: enemies.length }])
  const summary = [describeOutcome(actor, foes, outcome)]
  if (fights > 1) {
    const draws = tally.draw ? `, nierozstrzygnięte: [b]${tally.draw}[/b]` : ''
    summary.push(`Stoczone walki: [b]${fights}[/b]${draws}.`)
  }
  if (outcome === 'defeat') summary.push(DEFEAT_PROSE)
  summary.push(...describeAftermath(actor, aftermath))
  const { gold, exp } = aftermath
  return { outcome, fights, gold, exp, report: fights === 1 ? report : [], summary }
}

/** Ile razy na 10 uda się umknąć, zanim dojdzie do walki, niezależnie od szybkości. */
const LUCKY_ESCAPES = 2
/** Gromada piratów ściga szybciej niż pojedynczy pirat. */
const pirateChase = (count: number): number => (count > 5 ? 3 : count > 3 ? 1.5 : 1)
/**
 * Próba ucieczki przed walką, gdy potwór dopiero staje na drodze. Udana daje nieco
 * doświadczenia; po nieudanej wywołujący powinien rozpocząć walkę.
 */
export async function escapeBeforeFight(
  actor: Actor,
  enemies: readonly MonsterSpec[],
): Promise<{ escaped: boolean; exp: number; message: string }> {
  const [foe] = enemies
  if (!foe) throw new Error('escapeBeforeFight: nie ma przed kim uciekać')
  const { stats } = await recruit(actor.tx, actor.row)
  const speed = foe.pirate ? pirateStat(foe.level) * pirateChase(enemies.length) : foe.speed
  const names = listFoes([{ name: foe.name, size: enemies.length }])
  if (!escapes({ level: actor.row.level, speed: stats.speed }, speed, LUCKY_ESCAPES)) {
    return { escaped: false, exp: 0, message: `Nie udało ci się uciec! Ścigają cię: ${names}.` }
  }
  const exp = Math.max(2, Math.ceil(foe.level / 10) * enemies.length)
  const levelUp = await actor.gainExp(exp)
  const message = `Udało ci się uciec! Zdobywasz za to [b]${exp}[/b] PD. ${levelUp}`.trim()
  return { escaped: true, exp, message }
}
