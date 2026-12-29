import { escapeBBCode } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { ownItem } from '../../core/inventory.ts'
import type { ActionResult, Tone } from '../../core/trpc.ts'
import { endEncounter, getEncounter, saveEncounter } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { drinkPotion, rearm } from '../equipment/service.ts'
import {
  describeAftermath,
  describeWear,
  learn,
  mourn,
  newAftermath,
  settle,
  testRings,
} from './aftermath.ts'
import {
  attack,
  type Beast,
  DEFAULT_RULES,
  enlist,
  escapes,
  extraTurns,
  type Fighter,
  type FightRules,
  type GearSlot,
  groupSpoils,
  type MonsterSpec,
  type Recruit,
  type Report,
  type Stance,
  summon,
  takeGuard,
  takeSpell,
  takeStance,
  wipedWeapon,
} from './engine.ts'
import { knownBattleSpells, recruit, saveVitals, saveWear, wipePoison } from './fighter.ts'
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
/** Miejsce gracza w kolejności ruchów. */
const PLAYER = -1
export interface TurnFight {
  foes: Beast[]
  /**
   * Tempo ustala się raz, na początku walki: kolejność w rundzie (numery z `foes`, od najszybszego,
   * i `PLAYER`), liczba ciosów każdego potwora i liczba akcji gracza.
   */
  order: number[]
  blows: number[]
  actions: number
  round: number
  /** Akcje, które zostały graczowi w tej rundzie. */
  points: number
  /** Potwory (numery z `foes`), które w tej rundzie już atakowały. */
  acted: number[]
  /** Postawa z ostatniego ciosu. Liczy się przy obronie przed pierwszym potworem, który po nim zaatakuje. */
  guard: Exclude<Stance, 'normal'> | null
  /** Zużyte punkty akcji: ciosy i uniki, ale nie otrzymane rany. */
  exhaustion: number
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
  /**
   * Na arenie (`arena`) tempo potworów wynika z ich wzorca, a nie z formy dnia. W zadaniach (`quest`) najwolniejszy
   * z walczących nie dochodzi do głosu: słabszy szybkością potwór tylko stoi, a zbyt powolny gracz tylko obrywa.
   */
  pace?: 'arena' | 'quest'
  /** Gromada jednakowych potworów spotkana na wyprawie; w PHP jej życie mnoży się dwa razy. */
  pack?: boolean
}

/** Gracz w trakcie jednej akcji: przed każdym ciosem i każdym atakiem potwora staje do walki od nowa. */
interface Hero {
  recruit: Recruit
  hp: number
  mana: number
  wear: Partial<Record<GearSlot, number>>
  /** Czy w tej akcji zrobił użytek z broni lub odpoczywał; tylko wtedy mogą pęknąć mu pierścienie. */
  active: boolean
}
const heroOf = (recruit: Recruit): Hero => ({
  recruit,
  hp: recruit.hp,
  mana: recruit.mana,
  wear: {},
  active: false,
})
/** Błogosławieństwo życia nie działa w walce turowej. */
const ready = ({ recruit, hp, mana }: Hero): Fighter => ({ ...enlist({ ...recruit, mana }), hp })
/** Zapamiętuje, co cios lub seria ataków zostawiły w graczu i na jego ekwipunku. */
function remember(fight: TurnFight, hero: Hero, { hp, mana, exertion, wear }: Fighter): void {
  hero.hp = Math.max(0, hp)
  hero.mana = mana
  fight.exhaustion += exertion
  for (const [slot, points] of Object.entries(wear) as [GearSlot, number][]) {
    hero.wear[slot] = (hero.wear[slot] ?? 0) + points
  }
}

/** Przeciwnicy z szybkością, od której zależy tempo; jednakowe potwory nadążają za pierwszym z nich. */
function gather(
  enemies: readonly MonsterSpec[],
  { pace, pack }: Pick<TurnFightOptions, 'pace' | 'pack'>,
): { foes: Beast[]; paces: number[] } {
  const paceOf = new Map<MonsterSpec, number>()
  const foes = enemies.map((spec) => {
    const foe = summon(spec)
    if (!paceOf.has(spec)) paceOf.set(spec, pace === 'arena' ? foe.spec.speed : foe.values.speed)
    return foe
  })
  const [spec] = enemies
  if (pack && spec) {
    // Każdy z gromady ma tyle życia, ile powinni mieć wszyscy razem, a pierwszy z nich także tyle sił.
    const hp = summon(spec).unitHp * enemies.length
    for (const foe of foes) Object.assign(foe, { hp, unitHp: hp })
    foes[0]!.actionPoints *= enemies.length
  }
  return { foes, paces: enemies.map((enemy) => paceOf.get(enemy)!) }
}

/**
 * Rozpoczyna walkę turową z jednym lub kilkoma potworami i zwraca stronę walki do `goto`.
 * Zastępuje dotychczasowy przebieg gracza, więc wywołujący powinien przekazać swój stan w `data`.
 */
export async function startTurnFight(
  actor: Actor,
  enemies: readonly MonsterSpec[],
  { returnTo, origin, data = null, rules, pace, pack }: TurnFightOptions,
): Promise<string> {
  actor.requireAlive('Nie możesz walczyć, ponieważ jesteś martwy!')
  if (!enemies.length) throw new Error('startTurnFight: brak przeciwników')
  if (origin && !handlers.has(origin)) throw new Error(`startTurnFight: brak onFightEnd dla „${origin}”`)
  const hero = heroOf(await recruit(actor.tx, actor.row))
  const { speed } = ready(hero).stats
  const { foes, paces } = gather(enemies, { pace, pack })
  const slower = paces.filter((one) => one <= speed).length
  const order = foes.map((_, index) => index).sort((a, b) => paces[b]! - paces[a]!)
  order.splice(foes.length - slower, 0, PLAYER)
  if (pace === 'quest') order.pop()
  const actions = 1 + extraTurns(speed, paces.at(-1)!)
  const fight: TurnFight = {
    foes,
    order,
    blows: paces.map((one) => 1 + extraTurns(one, speed)),
    actions,
    round: 1,
    points: actions,
    acted: [],
    guard: null,
    exhaustion: 0,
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
  const outcome = advance(fight, hero, (line) => fight.log.push(line))
  await conclude(actor, fight, hero, outcome)
  return FIGHT_PATH
}

// --- przebieg rund ---------------------------------------------------------------------------
const isStanding = (foe: Beast) => foe.hp > 0

/** Jeden potwór wyprowadza wszystkie swoje ciosy w rundzie. */
function foeAttacks(fight: TurnFight, hero: Hero, index: number, report: Report): void {
  const defender = ready(hero)
  defender.actionPoints -= fight.exhaustion
  for (let i = 0; i < fight.blows[index]! && defender.hp > 0; i++) {
    if (fight.guard) takeGuard(defender, fight.guard)
    fight.guard = null
    attack({ ...fight.foes[index]! }, defender, false, report)
  }
  fight.acted.push(index)
  fight.dodges += defender.dodges
  remember(fight, hero, defender)
}

/** Rozgrywa ruchy potworów aż do następnej decyzji gracza (null) albo końca walki. */
function advance(fight: TurnFight, hero: Hero, report: Report): Outcome | null {
  if (!fight.foes.some(isStanding)) return 'victory'
  for (;;) {
    for (const turn of fight.order) {
      if (hero.hp <= 0) return 'defeat'
      if (turn === PLAYER) {
        if (fight.points > 0) return null
      } else if (isStanding(fight.foes[turn]!) && !fight.acted.includes(turn)) {
        foeAttacks(fight, hero, turn, report)
      }
    }
    if (hero.hp <= 0) return 'defeat'
    if (fight.round === fight.rules.maxRounds) return 'draw'
    fight.round++
    fight.points = fight.actions
    fight.acted = []
  }
}

/** Zapisuje stan po akcji, a jeśli walka się skończyła, także jej skutki. */
async function conclude(
  actor: Actor,
  fight: TurnFight,
  hero: Hero,
  outcome: TurnFightOutcome | null,
  epilogue: { lines: string[]; exp: number; mourned?: boolean } = { lines: [], exp: 0 },
): Promise<ActionResult> {
  const { gear, blessing, level, rings } = hero.recruit
  fight.log.push(...describeWear(await saveWear(actor, { gear, wear: hero.wear })))
  fight.activeAt = new Date().toISOString()
  if (outcome) {
    const aftermath = newAftermath()
    const summary = [...epilogue.lines]
    if (outcome !== 'escape') summary.push(describeOutcome(actor, listFoes(fight.foes), outcome))
    if (outcome === 'defeat') {
      summary.push(DEFEAT_PROSE)
      if (fight.rules.statLoss && !epilogue.mourned) mourn(aftermath, hero.recruit)
    }
    if (outcome === 'victory') Object.assign(aftermath, groupSpoils(level, fight.foes))
    learn(aftermath, { ...fight, skills: { ...hero.recruit.skills } })
    if (hero.active) testRings(aftermath, rings)
    // Błogosławieństwo życia nic nie dało, ale po walce i tak odbiera to, co miało dać.
    if (blessing?.kind === 'hp') hero.hp -= blessing.value
    await actor.update({ blessing: null, blessingValue: 0 })
    await settle(actor, { ...aftermath, exp: aftermath.exp + epilogue.exp })
    summary.push(...describeAftermath(actor, aftermath))
    fight.result = { outcome, gold: aftermath.gold, exp: aftermath.exp + epilogue.exp, summary }
  }
  await saveVitals(actor, hero)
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
export function allowedStances(fighter: Pick<Recruit, 'class' | 'gear'>): Stance[] {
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
  if (action.type === 'drink') return (await drinkPotion(actor, action.potionId)).message
  if (action.type !== 'reload' && action.type !== 'weapon') return null
  const { type } = await ownItem(actor.tx, actor.id, action.itemId, 'backpack')
  const fits = action.type === 'reload' ? type === 'arrows' : type === 'weapon' || type === 'bow'
  if (!fits) fail('Tego nie da się teraz użyć.')
  return rearm(actor, action.itemId)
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
  const hero = heroOf(await recruit(actor.tx, actor.row))
  fight.points -= cost

  if (action.type === 'attack' || action.type === 'cast') await strike(actor, fight, hero, action, report)
  if (action.type === 'rest') {
    hero.active = true
    fight.points = 0
    fight.exhaustion = Math.max(0, fight.exhaustion - ready(hero).stats.endurance * REST_PART)
    report('Udało ci się nieco odpocząć.')
  }
  if (action.type === 'escape') {
    fight.points = 0
    const pursuer = pursuerIn(fight)
    const speed = actor.row.speed
    if (escapes({ level: actor.row.level, speed }, pursuer.values.hit, LUCKY_ESCAPES)) {
      const exp = Math.ceil(fight.round === 1 ? pursuer.level / 10 : pursuer.exp / 100)
      const from = `[b]${escapeBBCode(pursuer.name)}[/b]`
      const lines = [`Udało ci się uciec przed: ${from}! Zdobywasz za to [b]${exp}[/b] PD.`]
      return conclude(actor, fight, hero, 'escape', { lines, exp })
    }
    report(`Nie udało ci się uciec przed: ${listFoes(fight.foes.filter(isStanding))}!`)
  }
  return conclude(actor, fight, hero, advance(fight, hero, report))
}
/** Najszybszy z potworów, które jeszcze stoją. */
const pursuerIn = ({ order, foes }: TurnFight): Beast =>
  foes[order.find((turn) => turn !== PLAYER && isStanding(foes[turn]!))!]!

/** Cios bronią lub pięścią w wybranej postawie albo czar z księgi. */
async function strike(
  actor: Actor,
  fight: TurnFight,
  hero: Hero,
  action: Extract<FightAction, { type: 'attack' | 'cast' }>,
  report: Report,
): Promise<void> {
  hero.active = true
  const foe = targetOf(fight, action.target)
  const attacker = ready(hero)
  if (action.type === 'attack') {
    if (!allowedStances(hero.recruit).includes(action.stance)) fail('Nie potrafisz tak walczyć.')
    takeStance(attacker, action.stance)
    fight.guard = action.stance === 'normal' ? null : action.stance
  } else {
    if (attacker.class !== 'mage') fail('Tylko mag może walczyć, używając czarów!')
    const known = await knownBattleSpells(actor.tx, actor.id)
    const spell = known.find(({ id }) => id === action.spellId)
    takeSpell(attacker, must(spell, 'Nie znasz takiego czaru.'))
  }
  // Potwory się tu nie męczą, a cios krytyczny może zabić je niezależnie od tego, ile mają życia.
  const target = { ...foe, unitHp: foe.hp, actionPoints: foe.values.defence }
  attack(attacker, target, fight.rules.criticals, report)
  foe.hp = target.hp
  remember(fight, hero, attacker)

  if (action.type === 'cast') {
    // Mag z mieczem w ręku tępi go, ale uczy się tylko rzucania czarów.
    fight.gains.magic += attacker.gains.magic
    return
  }
  fight.gains.attack += attacker.gains.attack
  fight.gains.shooting += attacker.gains.shooting
  const wiped = wipedWeapon(attacker)
  if (wiped) {
    await wipePoison(actor, wiped)
    Object.assign(wiped, { poison: 0, poisonKind: null })
  }
}

/** Ktoś zabił gracza, gdy ten odszedł od walki. Potworom nie zostaje nic do roboty. */
async function dieBetweenRounds(actor: Actor, fight: TurnFight): Promise<ActionResult> {
  fight.log = []
  const hero = heroOf(await recruit(actor.tx, actor.row))
  return conclude(actor, fight, hero, 'defeat', { lines: [], exp: 0, mourned: true })
}

/** Zamyka opis zakończonej walki i oddaje głos temu, kto ją rozpoczął. */
export async function leaveFight(actor: Actor): Promise<ActionResult> {
  const fight = must(await getFight(actor.tx, actor.id), 'Z nikim teraz nie walczysz.')
  const result = fight.result ?? fail('Ta walka jeszcze trwa.')
  await endEncounter(actor.tx, actor.id)
  const next = await (fight.origin ? handlers.get(fight.origin) : undefined)?.(actor, {
    ...result,
    data: fight.data,
    foes: fight.foes.map(({ spec, name, level }) => ({ id: spec.id, name, level })),
  })
  return { message: '', goto: fight.returnTo, ...next }
}
