import { type CharacterClass, escapeBBCode, type PoisonKind, type Stat } from '@orodlin/shared'
import { rng } from '../../core/rng.ts'
import type { Item } from '../../core/schema.ts'

/**
 * Silnik walki. Nie zna bazy danych ani graczy: dostaje uczestników, rozgrywa ciosy
 * i zmienia ich stan (życie, mana, zmęczenie, zużycie ekwipunku). Losuje przez `rng`.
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
/** Rzemieślnik nie jest wojownikiem: traci ćwierć obrażeń i obrony. */
const ARTISAN_WEAKNESS = 0.75

export type WeaponKind = 'fists' | 'melee' | 'bow' | 'spell' | 'claws'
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

/** Sposób walki w turze; zmienia obrażenia, trafienie, obronę i uniki. */
export const STANCES = {
  normal: { damage: 1, hit: 1, defence: 1, dodge: 1 },
  defensive: { damage: 0.85, hit: 0.9, defence: 1.15, dodge: 1.1 },
  aggressive: { damage: 1.15, hit: 1.1, defence: 0.85, dodge: 0.9 },
  rage: { damage: 2, hit: 1, defence: 0, dodge: 1 },
} as const
export type Stance = keyof typeof STANCES

/** Wartości bojowe wyliczone z cech, umiejętności i ekwipunku. */
export interface CombatValues {
  weapon: WeaponKind
  damage: number
  /** Dodatkowy rzut na obrażenia (pięści i łuk). */
  damageRoll: readonly [min: number, max: number] | null
  hit: number
  dodge: number
  speed: number
  defence: number
  /** Punkty akcji, które kosztuje cios i unik. */
  attackCost: number
  dodgeCost: number
  /** Umiejętność używanej broni, z której liczone są ciosy krytyczne. */
  criticalSkill: number
  criticalChance: number
  misfireChance: number
  /** Poziom rzucanego czaru wraz z różdżką; tyle many kosztuje. 0 = walka bez czaru. */
  spellCost: number
  shieldLevel: number
}

interface Combatant {
  name: string
  level: number
  hp: number
  /** Siły na kolejne ciosy i uniki. Wyczerpany nie atakuje i nie potrafi się bronić. */
  actionPoints: number
  values: CombatValues
}

export interface Fighter extends Combatant {
  kind: 'player'
  id: number
  class: CharacterClass
  mana: number
  /** Cechy z pierścieniami i błogosławieństwem. */
  stats: Record<Stat, number>
  skills: Record<CombatSkill | 'dodge', number>
  antidotes: Record<PoisonKind, number>
  gear: Partial<Record<GearSlot, Gear>>
  spells: { battle: SpellPower | null; defence: SpellPower | null }
  /** Moc różdżki wylosowana na tę walkę, osobno dla ataku i obrony. */
  staffRolls: { attack: number; defence: number }
  stance: Stance
  /** Czar rzucany w tej chwili niezależnie od trzymanej broni (walka turowa). */
  casting: SpellPower | null
  /** Premia zdarzeń świata do umiejętności bojowych. */
  skillBonus: number
  misfireFactor: number
  weaponWearFactor: number
  gains: Record<CombatSkill, number>
  /** Liczba udanych uników, z których po walce rośnie umiejętność. */
  dodges: number
  wear: Partial<Record<GearSlot, { itemId: number; points: number; left: number }>>
  /** Broń, z której starła się trucizna. */
  poisonSpentOn: number | null
}

/** Gracz przed wyliczeniem wartości bojowych. */
export type FighterDraft = Omit<Fighter, 'values' | 'actionPoints'>

export interface Beast extends Combatant {
  kind: 'monster'
  monsterId: number | null
  /** Życie jednego potwora; `hp` jest wspólną pulą całego stada. */
  unitHp: number
  size: number
  /** Ile sztuk padło na siły stada; maleje, gdy potwory giną. */
  standing: number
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
  /** Czy zwycięstwo daje złoto i doświadczenie. */
  rewards: boolean
}
export const DEFAULT_RULES: FightRules = {
  criticals: true,
  maxRounds: MAX_ROUNDS,
  statLoss: true,
  rewards: true,
}
/** Odbiera kolejne linie opisu walki (BBCode). */
export type Report = (line: string) => void

const clamp = (value: number, min: number, max: number) => Math.min(max, Math.max(min, value))
const bold = (value: string | number) => `[b]${typeof value === 'string' ? escapeBBCode(value) : value}[/b]`
const isSoldier = (fighter: FighterDraft) => fighter.class === 'warrior' || fighter.class === 'barbarian'

// --- wartości bojowe gracza ------------------------------------------------------
const pieces = (fighter: FighterDraft): Gear[] =>
  ARMOUR.map((slot) => fighter.gear[slot]).filter((gear) => gear !== undefined)

/** Ile „ścianek” ma rzut mocy różdżki: słabe różdżki są bardziej kapryśne. */
export const staffDice = (staff: Pick<Gear, 'minLevel'>): number =>
  Math.max(1, 6 - Math.floor(staff.minLevel / 20))
const staffPower = (fighter: FighterDraft, roll: number): number => {
  const { staff } = fighter.gear
  return staff ? (10 / staffDice(staff)) * fighter.level * roll : 0
}
/** Metal tłumi magię: każda część zbroi osłabia czar o swój poziom w procentach. */
const throughArmour = (fighter: FighterDraft, power: number): number =>
  pieces(fighter).reduce((left, piece) => left * Math.max(0, 1 - piece.minLevel / 100), power)

function offence(
  fighter: FighterDraft,
): Pick<CombatValues, 'weapon' | 'damage' | 'damageRoll' | 'attackCost' | 'spellCost'> {
  const { gear, stats, level } = fighter
  const trained = (damage: number) =>
    fighter.class === 'artisan' ? damage * ARTISAN_WEAKNESS : damage + (isSoldier(fighter) ? level : 0)
  const spell = fighter.casting ?? (gear.weapon || gear.bow ? null : fighter.spells.battle)
  if (spell && fighter.mana > 0) {
    const power = stats.intelligence * spell.power + staffPower(fighter, fighter.staffRolls.attack)
    return {
      weapon: 'spell',
      damage: throughArmour(fighter, power),
      damageRoll: null,
      attackCost: 0,
      spellCost: spell.level + (gear.staff?.minLevel ?? 0),
    }
  }
  if (!fighter.casting && gear.weapon) {
    return {
      weapon: 'melee',
      damage: trained(stats.strength + gear.weapon.power),
      damageRoll: null,
      attackCost: gear.weapon.minLevel,
      spellCost: 0,
    }
  }
  if (!fighter.casting && gear.bow && gear.arrows) {
    return {
      weapon: 'bow',
      damage: trained(gear.bow.power + gear.arrows.power),
      damageRoll: [stats.agility / 2, stats.strength * 2],
      attackCost: gear.bow.minLevel,
      spellCost: 0,
    }
  }
  return {
    weapon: 'fists',
    damage: 0,
    damageRoll: [stats.strength / 4, stats.strength / 2],
    attackCost: 1,
    spellCost: 0,
  }
}

function defence(fighter: FighterDraft): Pick<CombatValues, 'defence' | 'dodgeCost' | 'shieldLevel'> {
  const { stats, level, spells } = fighter
  const shield = fighter.mana > 0 ? spells.defence : null
  let total = stats.endurance
  if (shield) {
    const power = stats.willpower * shield.power + staffPower(fighter, fighter.staffRolls.defence)
    total = throughArmour(fighter, total + power)
  }
  let dodgeCost = 0
  for (const slot of ARMOUR) {
    const piece = fighter.gear[slot]
    if (!piece) continue
    total += piece.power
    // Elfia robota nie krępuje ruchów.
    if (!/elf/i.test(piece.name)) dodgeCost += slot === 'armor' ? 2 * piece.minLevel : piece.minLevel / 4
  }
  if (isSoldier(fighter)) total += level
  if (fighter.class === 'artisan') total *= ARTISAN_WEAKNESS
  return { defence: total, dodgeCost: Math.max(1, dodgeCost), shieldLevel: shield?.level ?? 0 }
}

/** Zręczność w zbroi: dodatnia kara działa procentowo, ujemna jest liczbową premią. */
const agilityInArmour = (fighter: FighterDraft): number =>
  [fighter.gear.armor, fighter.gear.legs].reduce(
    (agility, piece) =>
      !piece
        ? agility
        : piece.agilityPenalty > 0
          ? agility * (1 - piece.agilityPenalty / 100)
          : agility - piece.agilityPenalty,
    fighter.stats.agility,
  )

export const skillFor = (weapon: WeaponKind): CombatSkill | null =>
  weapon === 'melee' ? 'attack' : weapon === 'bow' ? 'shooting' : weapon === 'spell' ? 'magic' : null

export function combatValues(fighter: FighterDraft): CombatValues {
  const { gear, stats, skills } = fighter
  const attacking = offence(fighter)
  const defending = defence(fighter)
  const stance = STANCES[fighter.stance]
  const skill = skillFor(attacking.weapon)
  const criticalSkill = skill ? skills[skill] + fighter.skillBonus : 0
  const experience = isSoldier(fighter) ? fighter.level : 0
  const agility = agilityInArmour(fighter)
  const speed = stats.speed + (gear.weapon?.speedBonus ?? 0) + (gear.bow?.speedBonus ?? 0)
  const parry = gear.weapon ? skills.attack + fighter.skillBonus : 0
  const spell = fighter.casting ?? fighter.spells.battle
  return {
    ...attacking,
    ...defending,
    damage: attacking.damage * stance.damage,
    damageRoll: attacking.damageRoll && [
      attacking.damageRoll[0] * stance.damage,
      attacking.damageRoll[1] * stance.damage,
    ],
    defence: defending.defence * stance.defence,
    hit: (agility + criticalSkill + experience) * stance.hit,
    dodge: ((agility + speed) / 2 + parry + skills.dodge + experience) * stance.dodge,
    speed,
    criticalSkill,
    criticalChance: clamp(Math.cbrt(2 * criticalSkill), 0, MAX_CRITICAL_CHANCE),
    misfireChance:
      attacking.weapon === 'spell' && spell
        ? Math.max(MIN_MISFIRE_CHANCE, (spell.level - skills.magic) * fighter.misfireFactor)
        : 0,
  }
}
export const refresh = (fighter: Fighter): void => {
  fighter.values = combatValues(fighter)
}

export const fullActionPoints = (fighter: Pick<Fighter, 'stats'>): number =>
  fighter.stats.endurance * ACTION_POINTS_PER_ENDURANCE

// --- pojedynczy cios ---------------------------------------------------------------
const hpLeft = (target: Participant) => `(zostało ${Math.max(0, target.hp)})`

/** Przyrost umiejętności za celny cios zależy od poziomu pokonywanego przeciwnika. */
export const skillGain = (target: Participant): number =>
  0.01 * (1 + target.level / (target.kind === 'monster' ? 5 : 10)) * (1 + target.level / 150)

function learn(attacker: Participant, target: Participant): void {
  const skill = attacker.kind === 'player' ? skillFor(attacker.values.weapon) : null
  if (skill) (attacker as Fighter).gains[skill] += skillGain(target)
}

/** Zużywa ekwipunek; zniszczona część przestaje działać od razu. */
function wearOut(fighter: Fighter, slot: GearSlot, points: number): void {
  const gear = fighter.gear[slot]
  if (!gear) return
  gear.durability -= points
  const worn = fighter.wear[slot]
  fighter.wear[slot] = {
    itemId: gear.id,
    points: (worn?.points ?? 0) + points,
    left: Math.max(0, gear.durability),
  }
  if (gear.durability > 0) return
  delete fighter.gear[slot]
  refresh(fighter)
}

function drainMana(fighter: Fighter, points: number): void {
  if (fighter.mana <= 0) return
  fighter.mana = Math.max(0, fighter.mana - Math.round(points))
  if (fighter.mana === 0) refresh(fighter)
}

/** Czar może się wymknąć spod kontroli: zabiera wtedy manę albo rani samego maga. */
function misfires(mage: Fighter, report: Report): boolean {
  const { values } = mage
  if (rng.int(1, 100) >= values.misfireChance) return false
  const outcome = rng.int(1, 100)
  const name = bold(mage.name)
  if (outcome <= 70) {
    report(
      `${name} próbuje rzucić czar, ale nie udaje się opanować mocy. Traci przez to ` +
        `${bold(values.spellCost)} punktów magii.`,
    )
    drainMana(mage, values.spellCost)
  } else if (outcome <= 90) {
    report(`${name} próbuje rzucić czar, ale traci koncentrację, a z nią wszystkie punkty magii.`)
    drainMana(mage, mage.mana)
  } else {
    const damage = Math.max(1, Math.floor(values.damage))
    mage.hp -= damage
    report(
      `${name} całkowicie traci panowanie nad czarem! Czar wybucha prosto w twarz i zabiera ` +
        `${bold(damage)} punktów życia! ${hpLeft(mage)}`,
    )
  }
  return true
}

/** Dodatkowe obrażenia ciosu krytycznego albo „deadly”, gdy cios zabija na miejscu. */
function rollCritical(attacker: Participant, target: Participant): number | 'deadly' {
  const { criticalChance, criticalSkill, damage, weapon } = attacker.values
  if (attacker.kind === 'monster' || weapon === 'fists') return 0
  if (rng.int(1, 1000) / 10 >= criticalChance) return 0
  const kind = rng.int(1, 100)
  if (kind < 60) return 2 * criticalSkill
  if (kind < 90) return 2 * criticalSkill + damage
  return kind < 100 ? target.values.defence : 'deadly'
}

function killOutright(attacker: Participant, target: Participant, report: Report): void {
  target.hp = target.kind === 'monster' ? target.hp - target.unitHp : 0
  const means = attacker.values.weapon === 'spell' ? 'zaklęciem' : 'ciosem'
  report(
    `${bold(attacker.name)} atakuje ${bold(target.name)} jednym potężnym ${means} i zabija! ${hpLeft(target)}`,
  )
  learn(attacker, target)
}

const poisonOf = (attacker: Participant): Pick<Gear, 'poison' | 'poisonKind'> | null => {
  if (attacker.kind === 'monster') return null
  const { weapon } = attacker.values
  const source =
    weapon === 'melee' ? attacker.gear.weapon : weapon === 'bow' ? attacker.gear.arrows : undefined
  return source?.poison && source.poisonKind ? source : null
}
const resisted = (target: Participant, kind: PoisonKind, poison: number): number =>
  (poison * (100 - (target.kind === 'player' ? Math.min(100, target.antidotes[kind]) : 0))) / 100

function damageAgainst(attacker: Participant, target: Participant, critical: number): number {
  const { values } = attacker
  let damage = values.damage + (values.damageRoll ? rng.int(...values.damageRoll) : 0)
  if (attacker.kind === 'player' && attacker.class === 'barbarian' && target.values.shieldLevel > 0) {
    damage *= BARBARIAN_ANTIMAGIC
  }
  damage += rng.int(1, 10 * attacker.level) + critical
  if (target.actionPoints > 0) {
    const resistsMagic = target.kind === 'player' && target.class === 'barbarian' && values.weapon === 'spell'
    damage -= target.values.defence * (resistsMagic ? BARBARIAN_ANTIMAGIC : 1) + rng.int(1, 10 * target.level)
  }
  damage = Math.max(0, damage)
  const poison = poisonOf(attacker)
  if (poison && poison.poisonKind !== 'nutari') damage += resisted(target, poison.poisonKind!, poison.poison)
  if (target.kind === 'monster') damage = Math.min(damage, target.unitHp)
  return Math.max(1, Math.floor(damage))
}

export function hitChance(attacker: Participant, target: Participant): number {
  if (target.actionPoints <= 0) return MAX_HIT_CHANCE
  const { hit } = attacker.values
  const total = hit + target.values.dodge
  return clamp(total > 0 ? (100 * hit) / total : MIN_HIT_CHANCE, MIN_HIT_CHANCE, MAX_HIT_CHANCE)
}

function land(attacker: Participant, target: Participant, damage: number, report: Report): void {
  const poison = poisonOf(attacker)
  target.hp -= damage
  report(
    `${bold(attacker.name)} atakuje ${bold(target.name)} i zadaje ${bold(damage)} obrażeń! ${hpLeft(target)}`,
  )
  if (damage - (poison && poison.poisonKind !== 'nutari' ? poison.poison : 0) > 1) learn(attacker, target)
  if (attacker.kind === 'player' && attacker.values.weapon === 'melee') {
    // Trucizna ściera się z ostrza z szansą 1/10 przy każdym trafieniu.
    if (poison && rng.int(1, 10) === 1) {
      attacker.poisonSpentOn = attacker.gear.weapon!.id
      attacker.gear.weapon!.poison = 0
    }
    wearOut(attacker, 'weapon', attacker.weaponWearFactor)
  }
  if (target.kind === 'monster') return
  if (poison?.poisonKind === 'nutari') drainMana(target, resisted(target, 'nutari', poison.poison))
  if (target.values.shieldLevel > 0) {
    drainMana(target, Math.max(1, Math.ceil(target.values.shieldLevel / 2 - target.skills.magic / 50)))
  } else {
    target.actionPoints -= attacker.values.attackCost
  }
  const struck = ARMOUR[rng.int(0, ARMOUR.length)]
  if (struck) wearOut(target, struck, 1)
}

function evade(attacker: Participant, target: Participant, report: Report): void {
  report(`${bold(target.name)} unika ataku ${bold(attacker.name)}.`)
  if (target.kind === 'player' && target.actionPoints > 0) target.dodges++
  target.actionPoints -= target.values.dodgeCost
}

/** Cios męczy, czar kosztuje manę, a strzał - strzałę i nieco łuku. */
function payForAttack(attacker: Participant, values: CombatValues): void {
  attacker.actionPoints -= values.attackCost
  if (attacker.kind === 'monster') return
  if (values.weapon === 'spell') {
    drainMana(attacker, Math.max(1, Math.ceil(values.spellCost - attacker.skills.magic / 100)))
  }
  if (values.weapon === 'bow') {
    wearOut(attacker, 'arrows', 1)
    wearOut(attacker, 'bow', 1)
  }
}

export function attack(attacker: Participant, target: Participant, rules: FightRules, report: Report): void {
  // Zużycie w trakcie ciosu może zmienić wartości bojowe, a płaci się za to, co zadało cios.
  const used = attacker.values
  const critical = rules.criticals ? rollCritical(attacker, target) : 0
  if (critical === 'deadly') killOutright(attacker, target, report)
  else if (attacker.kind === 'monster' || used.weapon !== 'spell' || !misfires(attacker, report)) {
    const damage = damageAgainst(attacker, target, critical)
    if (rng.int(1, 100) < hitChance(attacker, target)) land(attacker, target, damage, report)
    else evade(attacker, target, report)
  }
  payForAttack(attacker, used)
}

// --- szybka walka ------------------------------------------------------------------
const alive = (side: readonly Participant[]) => side.some((one) => one.hp > 0)
/** Ilu z danej strony jeszcze stoi: stado atakuje tyle razy, ile potworów przeżyło. */
export const headcount = (one: Participant): number =>
  one.kind === 'monster' ? Math.max(1, Math.ceil(one.hp / one.unitHp)) : 1

/** Polegli zabierają ze sobą swoją część sił stada. */
function closeRanks(herd: Beast): void {
  const left = headcount(herd)
  if (left >= herd.standing) return
  herd.actionPoints *= left / herd.standing
  herd.standing = left
}

function takeTurn(one: Participant, enemies: readonly Participant[], rules: FightRules, report: Report) {
  const first = enemies.find((enemy) => enemy.hp > 0)
  if (!first) return
  if (one.kind === 'monster') closeRanks(one)
  const ratio = first.values.speed > 0 ? one.values.speed / first.values.speed : MAX_ATTACKS_PER_TURN
  const attacks = clamp(Math.floor(ratio), 1, MAX_ATTACKS_PER_TURN) * headcount(one)
  for (let i = 0; i < attacks && one.hp > 0 && one.actionPoints > 0; i++) {
    const target = enemies.find((enemy) => enemy.hp > 0)
    if (!target) return
    attack(one, target, rules, report)
  }
}

/** Rozgrywa całą walkę. Przy równej szybkości zaczyna strona `first`. */
export function fightOut(
  first: readonly Participant[],
  second: readonly Participant[],
  rules: FightRules,
  report: Report,
): void {
  const order = [...first, ...second].sort((a, b) => b.values.speed - a.values.speed)
  const rounds = rules.maxRounds ?? MAX_ROUNDS
  for (let round = 0; round < rounds && alive(first) && alive(second); round++) {
    for (const one of order) {
      if (one.hp > 0) takeTurn(one, first.includes(one) ? second : first, rules, report)
    }
  }
}

// --- walka turowa --------------------------------------------------------------------
/** Dodatkowe akcje w rundzie za przewagę szybkości. */
export function extraTurns(speed: number, opponentSpeed: number): number {
  if (speed < opponentSpeed) return 0
  const ratio = opponentSpeed > 0 ? speed / opponentSpeed : Number.POSITIVE_INFINITY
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
}

/** Każdy potwór jest o maksymalnie 10% słabszy lub silniejszy od wzorca. */
const variation = () => 1 + rng.int(-10, 10) / 100

/** Powołuje do walki stado `size` jednakowych potworów. */
export function summon(spec: MonsterSpec, size = 1): Beast {
  const gold = rng.int(spec.goldMin, spec.goldMax)
  const exp = rng.int(spec.expMin, spec.expMax)
  const endurance = spec.endurance * variation()
  const strength = spec.strength * variation()
  const skill = variation()
  return {
    kind: 'monster',
    monsterId: spec.id,
    name: spec.name,
    level: spec.level,
    unitHp: spec.hp,
    hp: spec.hp * size,
    size,
    standing: size,
    actionPoints: endurance * size,
    gold,
    exp,
    values: {
      weapon: 'claws',
      damage: strength,
      damageRoll: null,
      hit: spec.agility * skill,
      dodge: ((spec.agility + spec.speed) / 2) * skill,
      speed: spec.speed * variation(),
      defence: endurance,
      attackCost: 1,
      dodgeCost: 1,
      criticalSkill: 0,
      criticalChance: 0,
      misfireChance: 0,
      spellCost: 0,
      shieldLevel: 0,
    },
  }
}

// --- po walce ------------------------------------------------------------------------
/** Nagroda za pokonane potwory; większe grupy są warte nieco więcej doświadczenia. */
export function spoils(playerLevel: number, defeated: readonly Beast[]): { gold: number; exp: number } {
  const crowd = (defeated.reduce((sum, beast) => sum + beast.size, 0) + 37) / 38
  let gold = 0
  let exp = 0
  for (const beast of defeated) {
    const worth = 1 + beast.level / 5
    gold += Math.ceil(beast.gold * beast.size * worth)
    exp += Math.ceil(beast.size * crowd * Math.min(2, beast.level / playerLevel) * beast.exp * worth)
  }
  return { gold, exp }
}

/** Kolejne setne uników przychodzą coraz trudniej: po 1, 2, 3, 5, 8… udanych unikach. */
export function dodgeGain(dodges: number): number {
  let gain = 0
  for (let previous = 1, next = 1; next <= dodges; [previous, next] = [next, previous + next]) gain++
  return gain / 100
}

/** Śmierć w walce odbiera cesze setną część punktu za każdy poziom, najniżej do 1. */
export function statLoss(level: number, stats: Record<Stat, number>): { stat: Stat; amount: number } | null {
  const candidates = (Object.keys(stats) as Stat[]).filter((stat) => stats[stat] > 1)
  if (!candidates.length) return null
  const stat = rng.pick(candidates)
  return { stat, amount: Math.round(Math.min(level * 0.01, stats[stat] - 1) * 1000) / 1000 }
}

/** Szansa na pęknięcie pierścienia: 1 do 1000 × poziom, a elitarnego dwa razy mniejsza. */
export function ringBreaks(ring: Pick<Item, 'name' | 'minLevel'>): boolean {
  const elite = /elfi|krasnoludzki|gnomi|boski/i.test(ring.name)
  return rng.int(1, (elite ? 2 : 1) * 1000 * Math.max(1, ring.minLevel)) === 1
}
