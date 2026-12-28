import { type CharacterClass, escapeBBCode, type PoisonKind, type Stat } from '@orodlin/shared'
import { rng } from '../../core/rng.ts'
import type { Item } from '../../core/schema.ts'

/**
 * Silnik walki. Nie zna bazy danych ani graczy: dostaje uczestników, rozgrywa ciosy
 * i zmienia ich stan (życie, mana, zmęczenie, zużycie ekwipunku). Losuje przez `rng`.
 *
 * Odwzorowuje klasy `Fighter` i `Monster` oraz `doattack` z PHP, razem z ich osobliwościami:
 * wartości bojowe są liczone przed walką, a w jej trakcie zmieniają się tylko niektóre z nich
 * (np. po pęknięciu miecza obrażenia, ale nie trafienie).
 */

/** Najdłuższa walka; potem obie strony się rozchodzą. */
export const MAX_ROUNDS = 24
/** Najwięcej ciosów w turze szybkiej walki, jakie daje przewaga szybkości. */
const MAX_ATTACKS_PER_TURN = 5
const ACTION_POINTS_PER_ENDURANCE = 1.5
const MIN_HIT_CHANCE = 5
const MAX_HIT_CHANCE = 97
const MAX_CRITICAL_CHANCE = 50
const MIN_MISFIRE_CHANCE = 3
/** Premia za starcie barbarzyńcy z magią: do obrażeń i do obrony. */
const BARBARIAN_ANTIMAGIC = 1.5

export type CombatSkill = 'attack' | 'shooting' | 'magic'
export const COMBAT_SKILL_KEYS = ['attack', 'shooting', 'magic'] as const satisfies readonly CombatSkill[]

const ARMOUR = ['armor', 'shield', 'legs', 'helmet'] as const
export const GEAR_SLOTS = ['weapon', 'bow', 'arrows', ...ARMOUR, 'staff'] as const
export type GearSlot = (typeof GEAR_SLOTS)[number]
export type Gear = Pick<
  Item,
  | 'id'
  | 'name'
  | 'power'
  | 'minLevel'
  | 'agilityPenalty'
  | 'speedBonus'
  | 'durability'
  | 'poison'
  | 'poisonKind'
>
export interface SpellPower {
  name: string
  level: number
  /** Mnożnik inteligencji (czar bojowy) lub siły woli (czar obronny). */
  power: number
}

/** Sposób zadania ciosu w walce turowej. */
export const STANCES = {
  normal: { damage: 1, hit: 1 },
  defensive: { damage: 0.85, hit: 0.9 },
  aggressive: { damage: 1.15, hit: 1.1 },
  rage: { damage: 2, hit: 1 },
} as const
export type Stance = keyof typeof STANCES
/** Ślad po ostatnim ciosie: tak gracz broni się przed pierwszym atakiem, który po nim przyjdzie. */
const GUARDS: Record<Exclude<Stance, 'normal'>, { defence: number; dodge: number }> = {
  defensive: { defence: 1.15, dodge: 1.1 },
  aggressive: { defence: 0.85, dodge: 0.9 },
  rage: { defence: 0, dodge: 1 },
}

/** Wartości, od których zależy wynik ciosu. */
interface CombatValues {
  damage: number
  hit: number
  dodge: number
  speed: number
  defence: number
  /** Punkty akcji, które kosztuje cios i unik. */
  attackCost: number
  dodgeCost: number
}
interface FighterValues extends CombatValues {
  /** Rzut na obrażenia, który dolicza pięść albo strzał. */
  swing: readonly [from: number, to: number]
  /** Walka na pięści nie zna ciosów krytycznych. Kto raz stracił broń, bije nimi do końca walki. */
  unarmed: boolean
  melee: boolean
  shooting: boolean
  /** Poziom rzucanego czaru wraz z różdżką; tyle many kosztuje. 0 = walka bez czaru. */
  castCost: number
  /** Poziom czaru obronnego. Zostaje do końca walki, nawet gdy skończy się mana. */
  shieldLevel: number
  poison: { kind: PoisonKind; power: number } | null
  /** Umiejętność używanej broni, z której liczone są ciosy krytyczne. */
  criticalSkill: number
  criticalChance: number
  misfireChance: number
}

interface Combatant {
  name: string
  level: number
  hp: number
  /** Siły na kolejne ciosy i uniki. Wyczerpany nie atakuje i nie potrafi się bronić. */
  actionPoints: number
}

export interface CombatBlessing {
  /** Błogosławieństwo rzemieślnicze w walce działa jak dar zręczności. */
  kind: Stat | CombatSkill | 'dodge' | 'hp'
  value: number
}
export type Ring = Pick<Item, 'id' | 'name' | 'power' | 'minLevel'> & { stat: Stat | null }
/** Gracz z tym, co ma na sobie, zanim przygotuje się do walki. */
export interface Recruit {
  id: number
  name: string
  level: number
  class: CharacterClass
  hp: number
  mana: number
  /** Cechy z pierścieniami, ale bez błogosławieństwa. */
  stats: Record<Stat, number>
  rings: readonly Ring[]
  skills: Record<CombatSkill | 'dodge', number>
  antidotes: Record<PoisonKind, number>
  gear: Partial<Record<GearSlot, Gear>>
  spells: { battle: SpellPower | null; defence: SpellPower | null }
  blessing: CombatBlessing | null
  /** Premia maga do trafienia i ciosów krytycznych w czasie magicznego przełomu. */
  magicSurge: number
  /** Ile razy częściej zawodzą czary w miejscu, gdzie gracz stoi. */
  misfireFactor: number
}
export interface Fighter extends Recruit, Combatant {
  kind: 'player'
  values: FighterValues
  /** Zmęczenie własnymi ciosami i unikami. Otrzymane rany też męczą, ale walka turowa ich nie pamięta. */
  exertion: number
  gains: Record<CombatSkill, number>
  /** Liczba udanych uników, z których po walce rośnie umiejętność. */
  dodges: number
  /** Punkty wytrzymałości (i strzały) stracone od ostatniego sprawdzenia. */
  wear: Partial<Record<GearSlot, number>>
}

export interface Beast extends Combatant {
  kind: 'monster'
  spec: MonsterSpec
  values: CombatValues
  /** Życie jednego potwora; `hp` jest wspólną pulą całego stada. */
  unitHp: number
  size: number
  gold: number
  exp: number
}
export type Participant = Fighter | Beast

export interface FightRules {
  /** Ciosy krytyczne graczy. Portal i zdarzenia globalne ich nie znają. */
  criticals: boolean
  /** Limit rund; null = walka na śmierć i życie (tylko walka turowa). */
  maxRounds: number | null
  /** Czy przegrana odbiera część cech. */
  statLoss: boolean
}
export const DEFAULT_RULES: FightRules = { criticals: true, maxRounds: MAX_ROUNDS, statLoss: true }
/** Odbiera kolejne linie opisu walki (BBCode). */
export type Report = (line: string) => void

const clamp = (value: number, min: number, max: number) => Math.min(max, Math.max(min, value))
const bold = (value: string | number) => `[b]${typeof value === 'string' ? escapeBBCode(value) : value}[/b]`
const isSoldier = ({ class: profession }: Recruit) => profession === 'warrior' || profession === 'barbarian'

/**
 * `rand()` z PHP 5: obcina granice do liczb całkowitych, a gdy podano je w odwrotnej kolejności, losuje w dół
 * od pierwszej z nich i nie sięga dwóch ostatnich wartości. Tak strzela łucznik zręczny, ale słaby.
 */
export function roll(from: number, to: number): number {
  const [first, last] = [Math.trunc(from), Math.trunc(to)]
  if (first <= last) return rng.int(first, last)
  return first - last >= 2 ? rng.int(last + 2, first) : first
}

// --- przygotowanie gracza ----------------------------------------------------------
/** Pęknięta część ekwipunku nie działa, choć do końca walki zostaje na graczu. */
const usable = (gear: Gear | undefined): gear is Gear => gear !== undefined && gear.durability !== 0
const pieces = (fighter: Recruit) =>
  ARMOUR.flatMap((slot) => {
    const piece = fighter.gear[slot]
    return usable(piece) ? [{ ...piece, slot }] : []
  })

/** Ile „ścianek” ma rzut mocy różdżki: słabe różdżki są bardziej kapryśne. */
export const staffDice = (staff: Pick<Gear, 'minLevel'>): number =>
  Math.max(1, 6 - Math.floor(staff.minLevel / 20))
function staffPower({ gear: { staff }, level }: Fighter): number {
  if (!staff) return 0
  const dice = staffDice(staff)
  return (10 / dice) * level * rng.int(1, dice)
}
/** Metal tłumi magię: każda część zbroi osłabia czar o swój poziom w procentach. */
const throughArmour = (fighter: Fighter, power: number): number =>
  pieces(fighter).reduce((left, piece) => left * (1 - piece.minLevel / 100), power)

/** Wojownik i barbarzyńca doliczają do ciosu poziom, a rzemieślnik traci ćwierć siły. */
function trained(fighter: Fighter, damage: number): number {
  if (isSoldier(fighter)) return damage + fighter.level
  return fighter.class === 'artisan' ? damage - damage / 4 : damage
}
const envenom = (values: FighterValues, { poison, poisonKind }: Gear): void => {
  if (poison && poisonKind) values.poison = { power: poison, kind: poisonKind }
}

function clenchFists({ values, stats }: Fighter): void {
  values.castCost = 0
  values.melee = false
  values.shooting = false
  values.unarmed = true
  values.attackCost = 1
  values.damage = 0
  values.swing = [stats.strength / 4, stats.strength / 2]
}
function wieldWeapon(fighter: Fighter): void {
  const { values, stats } = fighter
  const { weapon } = fighter.gear
  values.damage = 0
  if (!usable(weapon)) return
  values.melee = true
  values.attackCost = weapon.minLevel
  envenom(values, weapon)
  values.damage = trained(fighter, stats.strength + weapon.power)
}
function drawBow(fighter: Fighter): void {
  const { values, stats } = fighter
  const { bow, arrows } = fighter.gear
  values.damage = 0
  if (!usable(bow) || !usable(arrows)) return
  values.shooting = true
  values.attackCost = bow.minLevel
  envenom(values, arrows)
  values.damage = trained(fighter, bow.power + arrows.power)
  values.swing = [stats.agility / 2, stats.strength * 2]
}
function focusMagic(fighter: Fighter, spell: SpellPower | null): void {
  const { values, stats, gear } = fighter
  values.damage = 0
  if (!spell || fighter.mana <= 0) return
  values.attackCost = 0
  values.castCost = spell.level + (gear.staff?.minLevel ?? 0)
  values.damage = throughArmour(fighter, stats.intelligence * spell.power + staffPower(fighter))
}
/** Sięga po to, czym gracz walczy: miecz, łuk, czar, a w ostateczności pięści. */
function arm(fighter: Fighter): void {
  const { weapon, bow } = fighter.gear
  if (usable(weapon)) wieldWeapon(fighter)
  else if (usable(bow)) drawBow(fighter)
  else focusMagic(fighter, fighter.spells.battle)
  if (!fighter.values.damage) clenchFists(fighter)
}

function raiseGuard(fighter: Fighter): void {
  const { values, stats, spells } = fighter
  values.defence = stats.endurance
  if (spells.defence && fighter.mana > 0) {
    values.shieldLevel = spells.defence.level
    const shield = stats.willpower * spells.defence.power + staffPower(fighter)
    values.defence = throughArmour(fighter, values.defence + shield)
  }
  let burden = 0
  for (const piece of pieces(fighter)) {
    values.defence += piece.power
    // Elfia robota nie krępuje ruchów.
    if (!/elf/i.test(piece.name)) burden += piece.slot === 'armor' ? 2 * piece.minLevel : piece.minLevel / 4
  }
  values.dodgeCost = Math.max(1, burden)
  if (isSoldier(fighter)) values.defence += fighter.level
  if (fighter.class === 'artisan') values.defence -= values.defence / 4
}

/** Umiejętność, na której gracz polega z tym, co trzyma w ręku. */
function relevantSkill(fighter: Fighter): CombatSkill | null {
  const { gear, spells } = fighter
  if (usable(gear.weapon)) return 'attack'
  if (usable(gear.bow) && usable(gear.arrows)) return 'shooting'
  return spells.battle ? 'magic' : null
}
/** Zręczność w zbroi: kara działa procentowo, a ujemna jest liczbową premią. */
const agilityInArmour = ({ gear, stats }: Fighter): number =>
  [gear.armor, gear.legs]
    .filter(usable)
    .reduce(
      (agility, { agilityPenalty }) =>
        agilityPenalty > -1 ? agility - (agility * agilityPenalty) / 100 : agility - agilityPenalty,
      stats.agility,
    )

function assess(fighter: Fighter): void {
  const { values, gear, stats, skills, spells } = fighter
  const skill = relevantSkill(fighter)
  const experience = isSoldier(fighter) ? fighter.level : 0
  const agility = agilityInArmour(fighter)
  values.speed = [gear.weapon, gear.bow]
    .filter(usable)
    .reduce((speed, { speedBonus }) => speed + speedBonus, stats.speed)
  values.criticalSkill = skill ? skills[skill] + fighter.magicSurge : 0
  values.criticalChance = clamp((2 * values.criticalSkill) ** (1 / 3), 0, MAX_CRITICAL_CHANCE)
  const outOfMana = skill === 'magic' && fighter.mana <= 0
  values.hit = agility + (outOfMana ? 0 : values.criticalSkill) + experience
  const parry = usable(gear.weapon) ? skills.attack : 0
  values.dodge = (agility + values.speed) / 2 + parry + skills.dodge + experience
  values.misfireChance =
    fighter.class === 'mage' && spells.battle
      ? Math.max(MIN_MISFIRE_CHANCE, (spells.battle.level - skills.magic) * fighter.misfireFactor)
      : 0
}

function prepare(fighter: Fighter): void {
  arm(fighter)
  raiseGuard(fighter)
  assess(fighter)
}
const unprepared = (): FighterValues => ({
  damage: 0,
  hit: 0,
  dodge: 0,
  speed: 0,
  defence: 0,
  attackCost: 1,
  dodgeCost: 1,
  swing: [0, 0],
  unarmed: false,
  melee: false,
  shooting: false,
  castCost: 0,
  shieldLevel: 0,
  poison: null,
  criticalSkill: 0,
  criticalChance: 0,
  misfireChance: 0,
})
export const fullActionPoints = ({ stats }: Pick<Fighter, 'stats'>): number =>
  stats.endurance * ACTION_POINTS_PER_ENDURANCE

function changeBlessed(fighter: Fighter, { kind }: CombatBlessing, by: number): void {
  if (kind === 'hp') fighter.hp += by
  else if (kind in fighter.stats) fighter.stats[kind as Stat] += by
  else fighter.skills[kind as CombatSkill | 'dodge'] += by
}

/** Gracz staje do walki. Mistrzowska różdżka i tarcza dostają moc wylosowaną tylko na tę okazję. */
export function enlist(recruit: Recruit): Fighter {
  const fighter: Fighter = {
    ...recruit,
    kind: 'player',
    stats: { ...recruit.stats },
    skills: { ...recruit.skills },
    values: unprepared(),
    actionPoints: 0,
    exertion: 0,
    gains: { attack: 0, shooting: 0, magic: 0 },
    dodges: 0,
    wear: {},
  }
  if (recruit.blessing) changeBlessed(fighter, recruit.blessing, recruit.blessing.value)
  fighter.actionPoints = fullActionPoints(fighter)
  prepare(fighter)
  return fighter
}
/** Zdejmuje błogosławieństwo; dodatkowe życie też, choćby miało to zabić. */
export function endBlessing(fighter: Fighter): void {
  if (fighter.blessing) changeBlessed(fighter, fighter.blessing, -fighter.blessing.value)
  fighter.blessing = null
}
/** Odpoczęty gracz staje do następnej walki z serii, mądrzejszy o to, czego się nauczył. */
export function enlistAgain(fighter: Fighter): void {
  endBlessing(fighter)
  fighter.values = unprepared()
  fighter.actionPoints = fullActionPoints(fighter)
  prepare(fighter)
}

/** Zmienia trzymaną broń w cios wybranego rodzaju. Czaru bojowego trzeba użyć osobno. */
export function takeStance(fighter: Fighter, stance: Stance): void {
  const { values } = fighter
  wieldWeapon(fighter)
  if (!values.damage) drawBow(fighter)
  if (!values.damage) clenchFists(fighter)
  const { damage, hit } = STANCES[stance]
  values.damage *= damage
  values.swing = [values.swing[0] * damage, values.swing[1] * damage]
  values.hit *= hit
}
/** Rzuca wybrany czar z księgi niezależnie od tego, co gracz ma w ręku. */
export function takeSpell(fighter: Fighter, spell: SpellPower): void {
  fighter.spells = { ...fighter.spells, battle: spell }
  focusMagic(fighter, spell)
  if (!fighter.values.damage) clenchFists(fighter)
}
export function takeGuard({ values }: Fighter, stance: Exclude<Stance, 'normal'>): void {
  const { defence, dodge } = GUARDS[stance]
  values.defence *= defence
  values.dodge *= dodge
}

// --- pojedynczy cios ---------------------------------------------------------------
const hpLeft = (target: Participant) => `(zostało ${Math.max(0, target.hp)})`

/** Przyrost umiejętności za celny cios zależy od poziomu pokonywanego przeciwnika. */
export const skillGain = (target: Participant): number =>
  0.01 * (1 + target.level / (target.kind === 'monster' ? 5 : 10)) * (1 + target.level / 150)

function wearOut(fighter: Fighter, slot: GearSlot): void {
  fighter.gear[slot]!.durability--
  fighter.wear[slot] = (fighter.wear[slot] ?? 0) + 1
}

/** Czar może się nie udać: przepada wtedy tura i mana, którą kosztował. */
function misfires(mage: Fighter, report: Report): boolean {
  const { misfireChance, castCost } = mage.values
  if (rng.int(1, 100) >= misfireChance) return false
  report(
    `${bold(mage.name)} próbuje rzucić czar, ale nie udaje się opanować mocy. Traci przez to ` +
      `${bold(castCost)} punktów magii.`,
  )
  mage.mana -= castCost
  return true
}

/** Dodatkowe obrażenia ciosu krytycznego albo „deadly”, gdy cios zabija na miejscu. */
function rollCritical(attacker: Fighter, target: Participant): number | 'deadly' {
  const { criticalChance, criticalSkill, damage, unarmed } = attacker.values
  if (unarmed || rng.int(1, 1000) / 10 >= criticalChance) return 0
  const kind = rng.int(1, 100)
  if (kind < 60) return 2 * criticalSkill
  if (kind < 90) return 2 * criticalSkill + damage
  return kind < 100 ? target.values.defence : 'deadly'
}

function killOutright(attacker: Fighter, target: Participant, report: Report): void {
  const { melee, shooting, castCost } = attacker.values
  target.hp = target.kind === 'monster' ? target.hp - target.unitHp : 0
  report(
    `${bold(attacker.name)} atakuje ${bold(target.name)} jednym potężnym ` +
      `${castCost ? 'zaklęciem' : 'ciosem'} i zabija! ${hpLeft(target)}`,
  )
  const skill = melee ? 'attack' : shooting ? 'shooting' : castCost ? 'magic' : null
  if (skill) attacker.gains[skill] += skillGain(target)
}

const resisted = (target: Participant, kind: PoisonKind, power: number): number =>
  (power * (100 - (target.kind === 'player' ? target.antidotes[kind] : 0))) / 100

function damageOf(attacker: Participant, target: Participant, critical: number): number {
  const spell = attacker.kind === 'player' ? attacker.values.castCost : 0
  let { damage } = attacker.values
  if (attacker.kind === 'player') {
    const { unarmed, shooting, swing } = attacker.values
    if (unarmed || shooting) damage += roll(...swing)
    if (attacker.class === 'barbarian' && target.kind === 'player' && target.values.shieldLevel) {
      damage *= BARBARIAN_ANTIMAGIC
    }
  }
  damage += rng.int(1, 10 * attacker.level) + critical
  if (target.actionPoints > 0) {
    const resistsMagic = target.kind === 'player' && target.class === 'barbarian' && spell > 0
    damage -= target.values.defence * (resistsMagic ? BARBARIAN_ANTIMAGIC : 1)
    damage -= rng.int(1, 10 * target.level)
  }
  damage = Math.max(0, damage)
  const poison = attacker.kind === 'player' ? attacker.values.poison : null
  if (poison && poison.kind !== 'nutari') damage += resisted(target, poison.kind, poison.power)
  if (target.kind === 'monster') damage = Math.min(damage, target.unitHp)
  return Math.trunc(Math.max(1, damage))
}

export function hitChance(attacker: Participant, target: Participant): number {
  if (target.actionPoints <= 0) return MAX_HIT_CHANCE
  const { hit } = attacker.values
  return clamp((100 * hit) / (hit + target.values.dodge), MIN_HIT_CHANCE, MAX_HIT_CHANCE)
}

function land(attacker: Participant, target: Participant, damage: number, report: Report): void {
  const poison = attacker.kind === 'player' ? attacker.values.poison : null
  if (target.kind === 'player' && poison?.kind === 'nutari') {
    target.mana -= resisted(target, 'nutari', poison.power)
  }
  target.hp -= damage
  report(
    `${bold(attacker.name)} atakuje ${bold(target.name)} i zadaje ${bold(damage)} obrażeń! ${hpLeft(target)}`,
  )
  if (target.kind === 'player') absorb(target, attacker.values.attackCost)
  if (attacker.kind === 'player') practise(attacker, target, damage)
  if (target.kind === 'player') dentArmour(target)
}
/** Tarcza z magii płaci za cios maną obrońcy, a zwykła obrona jego siłami. */
function absorb(target: Fighter, attackCost: number): void {
  const { values, skills } = target
  if (!values.shieldLevel) {
    target.actionPoints -= attackCost
    return
  }
  target.mana -= Math.max(1, Math.ceil(values.shieldLevel / 2 - skills.magic / 50))
  if (target.mana > 0) return
  if (values.castCost) arm(target)
  raiseGuard(target)
}
/** Każdy cios, który zranił mocniej niż zadrapaniem, uczy; miecz przy tym się tępi. */
function practise(attacker: Fighter, target: Participant, damage: number): void {
  const { values, gains } = attacker
  const lesson = damage > 1 ? skillGain(target) : 0
  if (values.shooting) gains.shooting += lesson
  if (values.castCost) gains.magic += lesson
  if (!values.melee) return
  gains.attack += lesson
  wearOut(attacker, 'weapon')
  if (attacker.gear.weapon!.durability <= 0) arm(attacker)
  // Trucizna ściera się z ostrza z szansą 1/10 przy każdym trafieniu.
  if (values.poison && rng.int(1, 10) === 1) values.poison = null
}
function dentArmour(target: Fighter): void {
  const struck = ARMOUR[rng.int(0, ARMOUR.length)]
  if (!struck || (target.gear[struck]?.durability ?? 0) <= 0) return
  wearOut(target, struck)
  if (target.gear[struck]!.durability <= 0) raiseGuard(target)
}

function evade(attacker: Participant, target: Participant, report: Report): void {
  report(`${bold(target.name)} unika ataku ${bold(attacker.name)}.`)
  if (target.kind === 'player' && target.actionPoints > 0) target.dodges++
  tire(target, target.values.dodgeCost)
}

function tire(one: Participant, cost: number): void {
  one.actionPoints -= cost
  if (one.kind === 'player') one.exertion += cost
}

/** Cios męczy, czar kosztuje manę, a strzał - strzałę i nieco łuku. */
function payForAttack(attacker: Participant): void {
  tire(attacker, attacker.values.attackCost)
  if (attacker.kind === 'monster') return
  const { gear, skills, values } = attacker
  if (values.castCost) {
    attacker.mana -= Math.max(1, Math.ceil(values.castCost - skills.magic / 100))
    if (attacker.mana <= 0) arm(attacker)
  }
  if (values.shooting) {
    wearOut(attacker, 'arrows')
    wearOut(attacker, 'bow')
    if (gear.arrows!.durability <= 0 || gear.bow!.durability <= 0) arm(attacker)
  }
}

export function attack(attacker: Participant, target: Participant, criticals: boolean, report: Report): void {
  const critical = criticals && attacker.kind === 'player' ? rollCritical(attacker, target) : 0
  if (critical === 'deadly') killOutright(attacker as Fighter, target, report)
  else if (attacker.kind === 'monster' || !attacker.values.castCost || !misfires(attacker, report)) {
    const damage = damageOf(attacker, target, critical)
    if (rng.int(1, 100) < hitChance(attacker, target)) land(attacker, target, damage, report)
    else evade(attacker, target, report)
  }
  payForAttack(attacker)
}

/** Broń, z której w tej walce starła się trucizna. */
export function wipedWeapon({ gear: { weapon }, values }: Fighter): Gear | null {
  return weapon && weapon.durability > 0 && weapon.poison > 0 && !values.poison ? weapon : null
}

// --- szybka walka ------------------------------------------------------------------
/** Ilu z danej strony jeszcze stoi: stado atakuje tyle razy, ile potworów przeżyło. */
const headcount = (one: Participant): number =>
  one.kind === 'monster' ? Math.max(1, Math.ceil(one.hp / one.unitHp)) : 1

/**
 * Rozgrywa całą walkę. Zaczyna `first` i to on, jeśli jest dość szybki, uderza w turze kilka razy;
 * wolniejszemu zostaje jeden cios.
 */
function fightOut(first: Participant, second: Participant, criticals: boolean, report: Report): void {
  const advantage = Math.min(MAX_ATTACKS_PER_TURN, Math.floor(first.values.speed / second.values.speed))
  let standing = headcount(first.kind === 'monster' ? first : second)
  const takeTurn = (one: Participant, other: Participant, attacks: number) => {
    const heads = headcount(one)
    // Gdy stado się przerzedzi, traci jedną część sił, choćby zginęło więcej potworów naraz.
    if (one.kind === 'monster' && heads < standing) {
      one.actionPoints -= Math.max(0, one.actionPoints / standing)
      standing = heads
    }
    for (let i = 0; i < attacks * heads && one.hp > 0 && other.hp > 0 && one.actionPoints > 0; i++) {
      attack(one, other, criticals, report)
    }
  }
  for (let round = 0; round < MAX_ROUNDS && first.hp > 0 && second.hp > 0; round++) {
    takeTurn(first, second, advantage)
    takeTurn(second, first, 1)
  }
}
/** Walka do końca albo do ostatniej rundy. Przy równej szybkości zaczyna ten, kto zaatakował. */
export function clash(challenger: Fighter, opponent: Participant, criticals: boolean, report: Report): void {
  if (opponent.values.speed > challenger.values.speed) fightOut(opponent, challenger, criticals, report)
  else fightOut(challenger, opponent, criticals, report)
}

// --- walka turowa --------------------------------------------------------------------
/** Dodatkowe akcje w rundzie za przewagę szybkości. */
export function extraTurns(speed: number, opponentSpeed: number): number {
  if (speed < opponentSpeed) return 0
  const ratio = speed / opponentSpeed
  if (ratio <= 1.3) return 1
  if (ratio <= 1.6) return 2
  return ratio <= 1.9 ? 3 : 4
}

/** Próba ucieczki: rzut 1..100×poziom plus szybkość przeciw pogoni albo łut szczęścia. */
export function escapes(
  player: { level: number; speed: number },
  pursuit: number,
  luckyRolls: number,
): boolean {
  const lead = rng.int(1, player.level * 100) + player.speed - pursuit
  return rng.int(1, 10) <= luckyRolls || lead > 0
}

// --- potwory -------------------------------------------------------------------------
/** Wzorzec potwora: z tabeli `monsters` albo wymyślony na potrzeby zadania czy portalu. */
export interface MonsterSpec {
  id: number | null
  name: string
  level: number
  hp: number
  strength: number
  agility: number
  speed: number
  endurance: number
  expMin: number
  expMax: number
  goldMin: number
  goldMax: number
  /** Strażnicy portali i bandyci są zawsze dokładnie tacy, jak ich wzorzec. */
  exact?: boolean
  /** Pirat jest zawsze godnym przeciwnikiem: każdy ma cechy wylosowane na miarę gracza. */
  pirate?: boolean
}
/** Najwyższa cecha pirata; najniższa jest dwa razy mniejsza. */
const pirateLimit = (level: number) => (10 + level) * 15
export const pirateStat = (level: number): number =>
  rng.int(Math.floor(pirateLimit(level) / 2), pirateLimit(level))
function rollPirate(spec: MonsterSpec): MonsterSpec {
  const roll = () => pirateStat(spec.level)
  const [strength, agility, speed, endurance] = [roll(), roll(), roll(), roll()]
  return { ...spec, strength, agility, speed, endurance, hp: Math.floor(endurance * 1.5) }
}

/** Losuje potworowi łup i formę dnia: każda cecha jest o maksymalnie 10% słabsza lub silniejsza. */
function rollBeast(spec: MonsterSpec): Pick<Beast, 'gold' | 'exp' | 'values'> {
  const { strength, agility, speed, endurance, exact } = spec
  const form = () => (exact ? 1 : 1 + rng.int(-10, 10) / 100)
  const gold = roll(spec.goldMin, spec.goldMax)
  const exp = roll(spec.expMin, spec.expMax)
  const defence = endurance * form()
  const damage = strength * form()
  const skill = form()
  return {
    gold,
    exp,
    values: {
      damage,
      hit: agility * skill,
      dodge: exact ? agility : ((agility + speed) * skill) / 2,
      speed: speed * form(),
      defence,
      attackCost: 1,
      dodgeCost: 1,
    },
  }
}
/** Powołuje do walki stado `size` jednakowych potworów. */
export function summon(template: MonsterSpec, size = 1): Beast {
  const spec = template.pirate ? rollPirate(template) : template
  const rolled = rollBeast(spec)
  return {
    kind: 'monster',
    spec,
    name: spec.name,
    level: spec.level,
    unitHp: spec.hp,
    hp: spec.hp * size,
    size,
    actionPoints: rolled.values.defence * size,
    ...rolled,
  }
}
/** Następne takie samo stado. Od drugiej walki w serii ma tylko tyle sił, co jeden potwór. */
export function summonAgain(herd: Beast): void {
  Object.assign(herd, rollBeast(herd.spec))
  herd.hp = herd.unitHp * herd.size
  herd.actionPoints = herd.values.defence
}

// --- po walce ------------------------------------------------------------------------
export interface Spoils {
  gold: number
  exp: number
}
const worthOf = (beast: Beast) => 1 + beast.level / 5
/** Słabszych od siebie bije się prawie za darmo, a silniejsi dają najwyżej podwójne doświadczenie. */
const challenge = (beast: Beast, playerLevel: number) => Math.min(2, beast.level / playerLevel)
/** Większe grupy są warte nieco więcej doświadczenia. */
const crowd = (size: number) => (size + 37) / 38

/** Nagroda za stado pokonane w szybkiej walce. */
export function herdSpoils(playerLevel: number, herd: Beast): Spoils {
  const { size, gold, exp } = herd
  const each = challenge(herd, playerLevel) * exp * worthOf(herd)
  return { gold: Math.ceil(gold * size * worthOf(herd)), exp: Math.ceil(size * crowd(size) * each) }
}
/** Nagroda za potwory pokonane w walce turowej, jeden po drugim. */
export function groupSpoils(playerLevel: number, foes: readonly Beast[]): Spoils {
  const total = { gold: 0, exp: 0 }
  for (const foe of foes) {
    total.gold += Math.ceil(foe.gold * worthOf(foe))
    total.exp += Math.ceil(challenge(foe, playerLevel) * crowd(foes.length) * foe.exp * worthOf(foe))
  }
  return total
}

/** Kolejne setne uników przychodzą coraz trudniej: po 1, 2, 3, 5, 8… udanych unikach. */
export function dodgeGain(dodges: number): number {
  let gain = 0
  for (let previous = 1, next = 1; next <= dodges; [previous, next] = [next, previous + next]) gain++
  return gain / 100
}

const round3 = (value: number) => Math.round(value * 1000) / 1000
/** Kolejność losowania cechy, którą odbiera śmierć. */
const MORTAL_STATS = ['strength', 'agility', 'intelligence', 'endurance', 'speed', 'willpower'] as const
/**
 * Śmierć w walce odbiera cesze setną część punktu za każdy poziom, najniżej do 1. Pierścień liczy się tu
 * podwójnie, więc noszona przy nim cecha może spaść poniżej tej granicy.
 */
export function statLoss({ level, stats, rings }: Recruit): { stat: Stat; amount: number } | null {
  const seeming = (stat: Stat) =>
    rings.reduce((sum, ring) => sum + (ring.stat === stat ? ring.power : 0), stats[stat])
  const candidates = MORTAL_STATS.filter((stat) => seeming(stat) !== 1)
  if (!candidates.length) return null
  const stat = rng.pick(candidates)
  const loss = round3(level * 0.01)
  const amount = seeming(stat) - loss < 1 ? round3(seeming(stat) - 1) : loss
  return amount > 0 ? { stat, amount } : null
}

/** Szansa na pęknięcie pierścienia: 1 do 1000 × poziom, a elitarnego dwa razy mniejsza. */
export function ringBreaks(ring: Pick<Item, 'name' | 'minLevel'>): boolean {
  const elite = /elfi |krasnoludzki |gnomi |boski /i.test(ring.name)
  return rng.int(1, (elite ? 2 : 1) * 1000 * Math.max(1, ring.minLevel)) === 1
}
