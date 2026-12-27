import { escapeBBCode } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { ownItem } from '../../core/inventory.ts'
import type { ActionResult, Tone } from '../../core/trpc.ts'
import { endEncounter, getEncounter, saveEncounter } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { equipItem } from '../equipment/service.ts'
import {
  applyGains,
  applyReward,
  applyRingWear,
  applyStatLoss,
  describeAftermath,
  describeWear,
  newAftermath,
} from './aftermath.ts'
import {
  attack,
  type Beast,
  DEFAULT_RULES,
  escapes,
  extraTurns,
  type Fighter,
  type FightRules,
  fullActionPoints,
  type MonsterSpec,
  type Report,
  refresh,
  type Stance,
  spoils,
  summon,
} from './engine.ts'
import {
  type FighterState,
  hpWithoutBlessing,
  knownBattleSpells,
  loadFighter,
  saveFighter,
  takeBlessing,
} from './fighter.ts'
import { drinkPotion } from './healing.ts'
import { DEFEAT_PROSE, describeOutcome, listFoes, type Outcome } from './quick-fight.ts'

export const FIGHT_KIND = 'fight'
export const FIGHT_PATH = '/walka'
/** Tyle czasu bez żadnego ruchu wystarczy, by walczącego mógł zaatakować inny gracz. */
const IDLE_AFTER_MS = 15 * 60_000
/** Część siły, którą przywraca chwila oddechu. */
const REST_PART = 0.1
/** Ile razy na 10 uda się wymknąć z trwającej walki, niezależnie od szybkości. */
const LUCKY_ESCAPES = 1

export type TurnFightOutcome = Outcome | 'escape'
export interface TurnFightResult {
  outcome: TurnFightOutcome
  gold: number
  exp: number
  summary: string[]
}
export interface TurnFight extends FighterState {
  foes: Beast[]
  round: number
  /** Akcje, które zostały graczowi w tej rundzie. */
  points: number
  /** Potwory (numery z `foes`), które w tej rundzie już atakowały. */
  acted: number[]
  rules: FightRules
  gains: Fighter['gains']
  dodges: number
  /** Opis wydarzeń od poprzedniej decyzji gracza (BBCode). */
  log: string[]
  /** Kiedy gracz ostatnio wykonał ruch (ISO). */
  activeAt: string
  returnTo: string
  origin: string | null
  data: unknown
  /** Wynik zakończonej walki, której opis gracz jeszcze czyta. */
  result: TurnFightResult | null
}

// --- kontynuacje ---------------------------------------------------------------------------
export interface FightEnd extends TurnFightResult {
  /** To, co przekazano do `startTurnFight` w `data`. */
  data: unknown
  foes: { id: number | null; name: string; level: number }[]
}
export type FightEndHandler = (actor: Actor, end: FightEnd) => Promise<Partial<ActionResult>>
const handlers = new Map<string, FightEndHandler>()

/**
 * Rejestruje dalszy ciąg walk rozpoczętych z danym `origin` (wędrówka, zadanie, portal…).
 * Funkcja działa w tej samej transakcji, gdy gracz zamyka opis zakończonej walki: przebieg
 * `fight` jest już usunięty, więc może zapisać własny (`saveEncounter`), rozpocząć następną
 * walkę i wskazać stronę w `goto`. Domyślnie gracz wraca na `returnTo`.
 */
export function onFightEnd(origin: string, handler: FightEndHandler): void {
  if (handlers.has(origin)) throw new Error(`onFightEnd: „${origin}” ma już swoją funkcję`)
  handlers.set(origin, handler)
}

// --- początek ------------------------------------------------------------------------------
export interface TurnFightOptions {
  /** Strona, na którą gracz wraca po walce. */
  returnTo: string
  /** Klucz funkcji zarejestrowanej w `onFightEnd`. */
  origin?: string
  /** Dane dla tej funkcji; muszą dać się zapisać jako JSON. */
  data?: unknown
  rules?: Partial<FightRules>
}

/**
 * Rozpoczyna walkę turową z jednym lub kilkoma potworami i zwraca stronę walki do `goto`.
 * Zastępuje dotychczasowy przebieg gracza, więc wywołujący powinien przekazać swój stan w `data`.
 */
export async function startTurnFight(
  actor: Actor,
  enemies: readonly MonsterSpec[],
  { returnTo, origin, data = null, rules }: TurnFightOptions,
): Promise<string> {
  actor.requireAlive('Nie możesz walczyć, ponieważ jesteś martwy!')
  if (!enemies.length) throw new Error('startTurnFight: brak przeciwników')
  if (origin && !handlers.has(origin)) throw new Error(`startTurnFight: brak onFightEnd dla „${origin}”`)
  const blessing = await takeBlessing(actor)
  const fighter = await loadFighter(actor.tx, actor.row, { blessing })
  const fight: TurnFight = {
    blessing,
    staffRolls: fighter.staffRolls,
    exhaustion: 0,
    stance: 'normal',
    foes: enemies.map((spec) => summon(spec)),
    round: 1,
    points: 0,
    acted: [],
    rules: { ...DEFAULT_RULES, ...rules },
    gains: { attack: 0, shooting: 0, magic: 0 },
    dodges: 0,
    log: [],
    activeAt: '',
    returnTo,
    origin: origin ?? null,
    data,
    result: null,
  }
  beginRound(fight, fighter, (line) => fight.log.push(line))
  await conclude(
    actor,
    fight,
    fighter,
    advance(fight, fighter, (line) => fight.log.push(line)),
  )
  return FIGHT_PATH
}

// --- przebieg rund ---------------------------------------------------------------------------
const isStanding = (foe: Beast) => foe.hp > 0

function foesAttack(
  fight: TurnFight,
  fighter: Fighter,
  report: Report,
  joins: (foe: Beast) => boolean,
): void {
  const order = fight.foes
    .map((foe, index) => ({ foe, index }))
    .sort((a, b) => b.foe.values.speed - a.foe.values.speed)
  for (const { foe, index } of order) {
    if (!isStanding(foe) || fight.acted.includes(index) || !joins(foe)) continue
    fight.acted.push(index)
    const attacks = 1 + extraTurns(foe.values.speed, fighter.values.speed)
    for (let i = 0; i < attacks && fighter.hp > 0; i++) {
      rested(foe)
      attack(foe, fighter, fight.rules, report)
    }
  }
}
/** W walce turowej potwory się nie męczą. */
const rested = (foe: Beast): void => {
  foe.actionPoints = Math.max(1, foe.values.defence)
}

/** Szybsi od gracza atakują, zanim zdąży cokolwiek zrobić. */
function beginRound(fight: TurnFight, fighter: Fighter, report: Report): void {
  fight.acted = []
  foesAttack(fight, fighter, report, (foe) => foe.values.speed > fighter.values.speed)
  const fastest = Math.max(...fight.foes.filter(isStanding).map((foe) => foe.values.speed))
  fight.points = 1 + extraTurns(fighter.values.speed, fastest)
}

/** Rozgrywa ruchy potworów aż do następnej decyzji gracza (null) albo końca walki. */
function advance(fight: TurnFight, fighter: Fighter, report: Report): Outcome | null {
  for (;;) {
    if (fighter.hp <= 0) return 'defeat'
    if (!fight.foes.some(isStanding)) return 'victory'
    if (fight.points > 0) return null
    foesAttack(fight, fighter, report, () => true)
    if (fighter.hp <= 0) return 'defeat'
    if (fight.rules.maxRounds !== null && fight.round >= fight.rules.maxRounds) return 'draw'
    fight.round++
    beginRound(fight, fighter, report)
  }
}

/** Zapisuje stan po akcji, a jeśli walka się skończyła, także jej skutki. */
async function conclude(
  actor: Actor,
  fight: TurnFight,
  fighter: Fighter,
  outcome: TurnFightOutcome | null,
  epilogue: { lines: string[]; exp: number; mourned?: boolean } = { lines: [], exp: 0 },
): Promise<ActionResult> {
  if (outcome) fighter.hp = hpWithoutBlessing(fighter.hp, fight.blessing)
  fight.log.push(...describeWear(await saveFighter(actor, fighter)))
  fight.exhaustion = Math.max(0, fullActionPoints(fighter) - fighter.actionPoints)
  for (const skill of ['attack', 'shooting', 'magic'] as const) fight.gains[skill] += fighter.gains[skill]
  fight.dodges += fighter.dodges
  fight.activeAt = new Date().toISOString()
  if (outcome) {
    const aftermath = newAftermath()
    const summary = [...epilogue.lines]
    if (outcome !== 'escape') summary.push(describeOutcome(actor, listFoes(fight.foes), outcome))
    if (outcome === 'defeat') summary.push(DEFEAT_PROSE)
    await applyGains(actor, aftermath, fight)
    if (outcome === 'victory' && fight.rules.rewards) {
      await applyReward(actor, aftermath, spoils(actor.row.level, fight.foes))
    }
    const levelUp = await actor.gainExp(epilogue.exp)
    if (levelUp) aftermath.levelUps.push(levelUp)
    if (outcome === 'defeat' && fight.rules.statLoss && !epilogue.mourned)
      await applyStatLoss(actor, aftermath)
    await applyRingWear(actor, aftermath)
    summary.push(...describeAftermath(actor, aftermath))
    fight.result = { outcome, gold: aftermath.gold, exp: aftermath.exp + epilogue.exp, summary }
  }
  await saveEncounter(actor.tx, actor.id, { kind: FIGHT_KIND, path: FIGHT_PATH, state: fight })
  // W trakcie walki o wszystkim mówi jej strona, więc komunikat pojawia się dopiero na końcu.
  return outcome ? { message: OUTCOME_FLASH[outcome], tone: outcomeTone(outcome) } : { message: '' }
}
const outcomeTone = (outcome: TurnFightOutcome): Tone =>
  outcome === 'victory' ? 'success' : outcome === 'defeat' ? 'danger' : 'info'
const OUTCOME_FLASH: Record<TurnFightOutcome, string> = {
  victory: 'Zwycięstwo!',
  defeat: 'Giniesz w walce…',
  draw: 'Walka nie została rozstrzygnięta!',
  escape: 'Udało ci się uciec!',
}

// --- decyzje gracza ----------------------------------------------------------------------------
export type FightAction =
  | { type: 'attack'; target: number; stance: Stance }
  | { type: 'cast'; target: number; spellId: number }
  | { type: 'drink'; potionId: number }
  | { type: 'reload'; itemId: number }
  | { type: 'weapon'; itemId: number }
  | { type: 'rest' }
  | { type: 'escape' }

/** Punkty akcji, które kosztuje decyzja. Odpoczynek i ucieczka kończą rundę. */
export const actionCost = (action: FightAction): number =>
  action.type === 'weapon' || (action.type === 'attack' && action.stance === 'rage') ? 2 : 1

/** Postawy dostępne przy obecnej broni i klasie. */
export function allowedStances(fighter: Pick<Fighter, 'class' | 'gear'>): Stance[] {
  const { weapon, bow } = fighter.gear
  if (fighter.class === 'artisan' || (!weapon && !bow)) return ['normal']
  const berserk = (fighter.class === 'warrior' || fighter.class === 'barbarian') && weapon
  return ['normal', 'defensive', 'aggressive', ...(berserk ? (['rage'] as const) : [])]
}

export async function getFight(tx: Executor, playerId: number): Promise<TurnFight | null> {
  const encounter = await getEncounter(tx, playerId)
  return encounter?.kind === FIGHT_KIND ? (encounter.state as TurnFight) : null
}
/** Czy gracz właśnie walczy z potworem (a nie porzucił walki jakiś czas temu). */
export async function isBusyFighting(tx: Executor, playerId: number): Promise<boolean> {
  const fight = await getFight(tx, playerId)
  return fight !== null && !fight.result && Date.now() - Date.parse(fight.activeAt) < IDLE_AFTER_MS
}

const targetOf = (fight: TurnFight, index: number): Beast => {
  const foe = fight.foes[index]
  if (!foe || !isStanding(foe)) fail('Ten przeciwnik już nie walczy. Wybierz innego.')
  return foe
}

/** Przygotowania: zmiana broni, kołczanu albo mikstura. Zmieniają ekwipunek, zanim ruszą potwory. */
async function prepare(actor: Actor, action: FightAction): Promise<string | null> {
  if (action.type === 'drink') return drinkPotion(actor, action.potionId)
  if (action.type !== 'reload' && action.type !== 'weapon') return null
  const { type } = await ownItem(actor.tx, actor.id, action.itemId, 'backpack')
  const fits = action.type === 'reload' ? type === 'arrows' : type === 'weapon' || type === 'bow'
  if (!fits) fail('Tego nie da się teraz użyć.')
  return equipItem(actor, action.itemId)
}

export async function actInFight(actor: Actor, action: FightAction): Promise<ActionResult> {
  const fight = must(await getFight(actor.tx, actor.id), 'Z nikim teraz nie walczysz.')
  if (fight.result) fail('Ta walka już się skończyła.')
  if (!actor.alive) return dieBetweenRounds(actor, fight)
  const cost = actionCost(action)
  if (fight.points < cost) fail('Masz za mało punktów akcji w tej rundzie.')

  fight.log = []
  const report: Report = (line) => fight.log.push(line)
  const prepared = await prepare(actor, action)
  if (prepared) report(prepared)
  fight.stance = action.type === 'attack' ? action.stance : 'normal'
  const fighter = await loadFighter(actor.tx, actor.row, fight)
  fight.points -= cost

  if (action.type === 'attack') {
    if (!allowedStances(fighter).includes(action.stance)) fail('Nie potrafisz tak walczyć.')
    const foe = targetOf(fight, action.target)
    // Zwykły atak to broń lub pięści; czar rzuca się osobną akcją.
    fighter.spells.battle = null
    refresh(fighter)
    rested(foe)
    attack(fighter, foe, fight.rules, report)
  }
  if (action.type === 'cast') await castSpell(actor, fight, fighter, action, report)
  if (action.type === 'rest') {
    fight.points = 0
    fighter.actionPoints = Math.min(
      fullActionPoints(fighter),
      fighter.actionPoints + fighter.stats.endurance * REST_PART,
    )
    report('Udało ci się nieco odpocząć.')
  }
  if (action.type === 'escape') {
    fight.points = 0
    const escaped = tryToFlee(actor, fight, fighter)
    if (escaped) return conclude(actor, fight, fighter, 'escape', escaped)
    report(`Nie udało ci się uciec przed: ${listFoes(fight.foes.filter(isStanding))}!`)
  }
  return conclude(actor, fight, fighter, advance(fight, fighter, report))
}

async function castSpell(
  actor: Actor,
  fight: TurnFight,
  fighter: Fighter,
  { spellId, target }: Extract<FightAction, { type: 'cast' }>,
  report: Report,
): Promise<void> {
  if (fighter.class !== 'mage') fail('Tylko mag może walczyć, używając czarów!')
  if (fighter.mana <= 0) fail('Nie masz już punktów magii!')
  const known = await knownBattleSpells(actor.tx, actor.id)
  const foe = targetOf(fight, target)
  fighter.casting = must(
    known.find(({ id }) => id === spellId),
    'Nie znasz takiego czaru.',
  )
  refresh(fighter)
  rested(foe)
  attack(fighter, foe, fight.rules, report)
  // Do rzucenia czaru wystarczy chwila; broni się znów tym, co ma w ręku.
  fighter.casting = null
  refresh(fighter)
}

/** Ucieczka przed najszybszym stojącym przeciwnikiem; daje odrobinę doświadczenia. */
function tryToFlee(
  actor: Actor,
  fight: TurnFight,
  fighter: Fighter,
): { lines: string[]; exp: number } | null {
  const [pursuer] = fight.foes.filter(isStanding).sort((a, b) => b.values.speed - a.values.speed)
  const { level, stats } = fighter
  if (!escapes({ level, speed: stats.speed }, pursuer!.values.hit, LUCKY_ESCAPES)) return null
  const exp = Math.ceil(fight.round === 1 ? pursuer!.level / 10 : pursuer!.exp / 100)
  const line = `Udało ci się uciec przed: [b]${escapeBBCode(pursuer!.name)}[/b]! Zdobywasz za to [b]${exp}[/b] PD.`
  return { lines: [line], exp }
}

/** Ktoś zabił gracza, gdy ten odszedł od walki. Potworom nie zostaje nic do roboty. */
async function dieBetweenRounds(actor: Actor, fight: TurnFight): Promise<ActionResult> {
  fight.log = []
  const fighter = await loadFighter(actor.tx, actor.row, fight)
  return conclude(actor, fight, fighter, 'defeat', { lines: [], exp: 0, mourned: true })
}

/** Zamyka opis zakończonej walki i oddaje głos temu, kto ją rozpoczął. */
export async function leaveFight(actor: Actor): Promise<ActionResult> {
  const fight = must(await getFight(actor.tx, actor.id), 'Z nikim teraz nie walczysz.')
  const result = fight.result ?? fail('Ta walka jeszcze trwa.')
  await endEncounter(actor.tx, actor.id)
  const next = await (fight.origin ? handlers.get(fight.origin) : undefined)?.(actor, {
    ...result,
    data: fight.data,
    foes: fight.foes.map(({ monsterId, name, level }) => ({ id: monsterId, name, level })),
  })
  return { message: '', goto: fight.returnTo, ...next }
}
