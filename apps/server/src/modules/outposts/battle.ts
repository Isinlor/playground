import { OUTPOST_UNITS, type OutpostArmy, type OutpostUnit, phpRound, VETERAN_MORALE } from '@orodlin/shared'

/** Czysta mechanika bitwy strażnic: bez bazy i bez własnej losowości. */
export type Roll = (min: number, max: number) => number

export interface Special {
  id: number
  name: string
  attack: number
  defence: number
}
export interface Force extends OutpostArmy {
  size: number
  gold: number
  morale: number
  fatigue: number
  attackBonus: number
  defenceBonus: number
  lossesBonus: number
  beasts: (Special & { coreId: number; morale: number })[]
  veterans: Special[]
  /** O tyle śmierć własnych bestii w tej wyprawie podniosła na duchu przeciwnika. */
  relief?: number
}
export interface Casualties {
  units: OutpostArmy
  beasts: Force['beasts']
  veterans: Special[]
}
export interface SideResult {
  /** Stan wojsk po starciu. */
  force: Force
  lost: Casualties
  /** Zysk albo strata złota. */
  gold: number
  leadership: number
}
export interface RoundResult {
  attack: number
  defence: number
  attackerWon: boolean
  attacker: SideResult
  defender: SideResult
}

const MAX_FATIGUE = 130
const FATIGUE_PER_FIGHT = 10
const MAX_SPECIAL_DEATHS = 3
const LOSER_EXTRA_LOSSES = 5
const UNITS = Object.keys(OUTPOST_UNITS) as OutpostUnit[]

const round1 = (value: number) => Math.round(value * 10) / 10
const total = (list: readonly Special[], key: 'attack' | 'defence') =>
  list.reduce((sum, one) => sum + one[key], 0)

/** Siła wojsk przed uwzględnieniem morale; jeden rzut decyduje o dyspozycji dnia. */
export function forceStrength(force: Force, roll: Roll): { attack: number; defence: number } {
  const base = (key: 'attack' | 'defence') =>
    UNITS.reduce((sum, unit) => sum + force[unit] * OUTPOST_UNITS[unit][key], 0) +
    total(force.beasts, key) +
    total(force.veterans, key)
  const luck = roll(-5, 5)
  return {
    attack: base('attack') * (1 + (luck + force.attackBonus) / 100),
    defence: base('defence') * (1 + (luck + force.defenceBonus) / 100),
  }
}

/** Procentowa premia lub kara za morale i zmęczenie. Żywe bestie nikogo nie straszą, dopiero martwe cieszą wroga. */
export function moralePercent(force: Force, enemy: Force): number {
  const morale = force.morale + VETERAN_MORALE * force.veterans.length + (enemy.relief ?? 0)
  let percent = 0
  if (morale > 0) percent = Math.min(Math.floor(morale / 15) + 1, 80)
  if (morale < 0) percent = Math.max(Math.floor(morale / 15) - 1, -75)
  return percent - (force.fatigue / 20) ** 2 * 2
}

const headcount = (force: Force, barricades: boolean) =>
  force.warriors +
  force.archers +
  force.catapults +
  (barricades ? force.barricades : 0) +
  force.beasts.length +
  force.veterans.length

const casualties = (force: Force, percent: number, barricades: boolean): OutpostArmy => {
  const lost = (count: number) => Math.min(count, phpRound((count * Math.max(percent, 0)) / 100))
  return {
    warriors: lost(force.warriors),
    archers: lost(force.archers),
    catapults: lost(force.catapults),
    // Atakujący zostawia barykady w domu.
    barricades: barricades ? lost(force.barricades) : 0,
  }
}
const unitCount = (army: OutpostArmy) => UNITS.reduce((sum, unit) => sum + army[unit], 0)

/** Bestie i weterani giną rzadko: jeden na tysiąc, najwyżej trzech w starciu. */
function fallen<T extends Special>(list: readonly T[], roll: Roll): T[] {
  const dead: T[] = []
  for (const one of list) {
    if (roll(1, 1000) === 1) dead.push(one)
    if (dead.length === MAX_SPECIAL_DEATHS) break
  }
  return dead
}

/** Jedno starcie. Kolejność rzutów: dyspozycja atakującego i obrońcy, straty obu stron, zgony. */
export function fightRound(attacker: Force, defender: Force, roll: Roll): RoundResult {
  const mine = forceStrength(attacker, roll)
  const theirs = forceStrength(defender, roll)

  const scale = Math.max(Math.log(headcount(attacker, false) + headcount(defender, true)), 0)
  const clash = Math.max(mine.attack + theirs.defence, 1)
  const lossPercent = (enemyPower: number) => {
    const base = (enemyPower / clash) * 1.5 * scale
    return roll(Math.floor(base), Math.floor(2 * base))
  }
  let attackerLosses = ((lossPercent(theirs.defence) + 1.5) * (100 - attacker.lossesBonus)) / 100
  let defenderLosses = (lossPercent(mine.attack) * (100 - defender.lossesBonus)) / 100

  const spirited = (power: number, percent: number) => Math.trunc(power * (1 + percent / 100))
  const attack = spirited(mine.attack, moralePercent(attacker, defender))
  const defence = spirited(theirs.defence, moralePercent(defender, attacker))
  const attackerWon = attack > defence
  if (attackerWon) defenderLosses += LOSER_EXTRA_LOSSES
  else attackerLosses += LOSER_EXTRA_LOSSES

  const attackerLost = casualties(attacker, attackerLosses, false)
  const defenderLost = casualties(defender, defenderLosses, true)

  // Różnicę sił po uwzględnieniu morale odnosi się do sił sprzed niego.
  const evenness = 1 - Math.abs(attack - defence) / clash
  const leadership = Math.max((evenness * (scale / 5 + (attacker.size + defender.size) / 50)) / 75, 0.01)
  const ransom = Math.round((attackerWon ? defender : attacker).gold / 10)
  const prize = ransom + 20 * unitCount(attackerLost) + 30 * unitCount(defenderLost)

  const settle = (force: Force, lost: OutpostArmy, won: boolean, enemyPower: number): SideResult => {
    const gold = won ? prize : -ransom
    const beasts = enemyPower > 0 ? fallen(force.beasts, roll) : []
    const veterans = enemyPower > 0 ? fallen(force.veterans, roll) : []
    return {
      gold,
      leadership: won ? leadership : Math.max(leadership / 3, 0.01),
      lost: { units: lost, beasts, veterans },
      force: {
        ...force,
        warriors: force.warriors - lost.warriors,
        archers: force.archers - lost.archers,
        catapults: force.catapults - lost.catapults,
        barricades: force.barricades - lost.barricades,
        gold: force.gold + gold,
        morale: round1(force.morale + (won ? 0.5 : -0.3)),
        fatigue: Math.min(MAX_FATIGUE, force.fatigue + FATIGUE_PER_FIGHT),
        beasts: force.beasts.filter((beast) => !beasts.includes(beast)),
        relief: beasts.reduce((sum, beast) => sum + beast.morale, force.relief ?? 0),
        veterans: force.veterans.filter((veteran) => !veterans.includes(veteran)),
      },
    }
  }
  return {
    attack,
    defence,
    attackerWon,
    attacker: settle(attacker, attackerLost, attackerWon, defence),
    defender: settle(defender, defenderLost, !attackerWon, attack),
  }
}
