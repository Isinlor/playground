import type { Resource } from '@orodlin/shared'
import { phpRound } from '@orodlin/shared'
import { rng } from '../../core/rng.ts'
import type { Arena, CoreGender, CoreSpecies, CoreStat } from './schema.ts'

/** Wzory Polany Chowańców. Funkcje nie dotykają bazy; losują tylko przez `rng`. */

export type CoreStats = Record<CoreStat, number>
type Tiered = Pick<CoreSpecies, 'arena' | 'tier'>
export type Minerals = Partial<Record<Resource, number>>
export interface Cost {
  gold?: number
  energy?: number
  minerals: Minerals
}

export const LICENCE_COST = 500
export const MAX_FIGHTS_PER_RESET = 3
export const FIGHT_ENERGY = 0.5
/** Utrata cech i zdrowia po skrytobójstwie. */
export const ASSASSINATION_LOSS = 0.025

const MAX_CHANCE = 90
export const statSum = (core: CoreStats): number => core.attack + core.defence + core.speed
const percentRoll = (chance: number): boolean => rng.int(1, 100) <= chance

// --- koszty -------------------------------------------------------------------------
/** Opłata za zapisanie na arenę i tyle samo za wypisanie z niej. */
export function arenaFee(species: Pick<CoreSpecies, 'id' | 'arena'>): Cost {
  return species.arena === 'normal'
    ? { gold: species.id * 100, minerals: { mithril: species.id } }
    : {
        gold: species.id * 500,
        minerals: { mithril: species.id * 2, adamantium: species.id, crystal: species.id },
      }
}

export function healCost(core: CoreStats & Pick<CoreSpecies, 'tier'>): Cost {
  return { gold: Math.ceil((statSum(core) * core.tier) / 2), minerals: {} }
}

/** Wartość pokonanego chowańca; od niej zależy nagroda za walkę i cena wskrzeszenia. */
const worth = (core: CoreStats & Pick<CoreSpecies, 'tier'>) => statSum(core) * (1 + Math.log(core.tier))

export function resurrectionCost(core: CoreStats & Pick<CoreSpecies, 'tier'>): Cost {
  const mithril = Math.floor(Math.sqrt(worth(core)) / 3)
  const rest = Math.floor(mithril / 2)
  return { gold: Math.ceil(worth(core) / 2), minerals: { mithril, adamantium: rest, crystal: rest } }
}

// --- przywoływanie --------------------------------------------------------------------
/** Tyle minerałów trzeba mieć przed każdą próbą, żeby wystarczyło na ofiarę za każdy gatunek. */
export const SUMMON_RESERVE = { adamantium: 50, crystal: 25, meteor: 10 }
export const SUMMON_OFFERING: Record<Arena, typeof SUMMON_RESERVE> = {
  normal: { adamantium: 30, crystal: 15, meteor: 5 },
  magic: SUMMON_RESERVE,
}
export const SUMMON_EXP: Record<Arena, number> = { normal: 2, magic: 5 }
const SUMMON_ROLL = 10_000

/** Gatunek, który odpowiedział na przywołanie, albo null. `species` uporządkowane po id. */
export function summon<S extends Pick<CoreSpecies, 'summonChance'>>(species: readonly S[]): S | null {
  let roll = rng.int(1, SUMMON_ROLL)
  for (const candidate of species) {
    if (roll <= candidate.summonChance) return candidate
    roll -= candidate.summonChance
  }
  return null
}

export interface NewCore extends CoreStats {
  speciesId: number
  gender: CoreGender
  hp: number
  maxHp: number
  age: number
}
const randomGender = (): CoreGender => (rng.int(1, 2) === 1 ? 'male' : 'female')

/** Dziki chowaniec: cechy gatunku ±5%, wiek najwyżej dwa razy większy od wieku dojrzałości. */
export function wildCore(species: CoreSpecies): NewCore {
  const vary = (value: number) => Math.round((value * rng.int(950, 1050)) / 1000)
  const stats = { attack: vary(species.attack), defence: vary(species.defence), speed: vary(species.speed) }
  const hp = vary(species.maxHp)
  const age = rng.int(0, species.maturity * 2)
  return { speciesId: species.id, ...stats, hp, maxHp: hp, age, gender: randomGender() }
}

// --- trening --------------------------------------------------------------------------
const TRAINING_MINERALS: Record<Arena, Minerals> = {
  normal: { adamantium: 1, crystal: 1 },
  magic: { adamantium: 3, crystal: 2, mithril: 1 },
}
export const trainingCost = (species: Tiered): Cost => ({
  energy: species.tier,
  minerals: TRAINING_MINERALS[species.arena],
})
const ATTEMPTS_PER_TRAINING = 10
const TALENT_BONUS = 1.5

export interface TrainingResult {
  gain: number
  breeding: number
  exp: number
}
/**
 * Trening jednej cechy. Szansa każdej próby maleje z siłą chowańca, a rośnie
 * z umiejętnością hodowcy, która przyrasta już w trakcie treningu.
 */
export function train(
  core: CoreStats & Pick<CoreSpecies, 'tier' | 'talents'>,
  stat: CoreStat,
  breeding: number,
  times: number,
): TrainingResult {
  const { tier } = core
  const bonus = core.talents.includes(stat) ? TALENT_BONUS : 1
  const difficulty = statSum(core) + core[stat]
  let skill = breeding
  let gain = 0
  let successes = 0
  for (let attempt = 0; attempt < times * ATTEMPTS_PER_TRAINING; attempt++) {
    const chance = Math.min(MAX_CHANCE, (2000 * skill) / (difficulty + gain * 2) - 5 * tier)
    if (percentRoll(chance)) {
      gain += (tier + skill / 1000) * bonus
      skill += tier / 500
      successes++
    } else {
      skill += tier / 1000
    }
  }
  return {
    gain: phpRound(gain, 3),
    // Zaokrągla się całą umiejętność, a nie sam przyrost.
    breeding: phpRound(phpRound(skill, 2) - breeding, 2),
    exp: Math.floor(successes * 0.5 * tier * tier),
  }
}

// --- rozmnażanie ----------------------------------------------------------------------
export function breedingCost(species: Tiered, parentsSum: number): Cost {
  return {
    energy: species.tier,
    minerals: {
      mithril: Math.floor(parentsSum / 100),
      adamantium: Math.floor(parentsSum / 200),
      crystal: Math.floor(parentsSum / 200),
      ...(species.arena === 'magic' ? { meteor: Math.floor(parentsSum / 400) } : {}),
    },
  }
}
const breedingChance = (tier: number, parentsSum: number, breeding: number): number =>
  Math.min(MAX_CHANCE, (1000 * breeding) / parentsSum - 5 * tier)
export const restAfterBreeding = (maturity: number): number => Math.ceil(maturity / 2)

type Parent = CoreStats & { maxHp: number }
export interface BreedingResult {
  child: Omit<NewCore, 'speciesId'> | null
  breeding: number
  exp: number
}
/**
 * Losuje cechę młodego między cechami rodziców. Gdy ojciec jest lepszy od matki, młode nie zejdzie
 * do jej poziomu: najsłabszy wynik jest o dwa punkty lepszy od niej.
 */
function between(male: number, female: number): number {
  const [from, to] = [Math.trunc(male), Math.trunc(female)]
  return from > to ? rng.int(Math.min(from, to + 2), from) : rng.int(from, to)
}
/** Cechy młodego pochodzą od rodziców, pomniejszone o najwyżej jedną czwartą. */
export function breed(male: Parent, female: Parent, tier: number, breeding: number): BreedingResult {
  if (!percentRoll(breedingChance(tier, statSum(male) + statSum(female), breeding))) {
    return { child: null, breeding: phpRound(0.01 * tier, 2), exp: 0 }
  }
  const inherit = (stat: keyof Parent) => (between(male[stat], female[stat]) * rng.int(75, 100)) / 100
  const stats = { attack: inherit('attack'), defence: inherit('defence'), speed: inherit('speed') }
  const hp = inherit('maxHp')
  return {
    child: { ...stats, hp, maxHp: hp, age: 0, gender: randomGender() },
    breeding: phpRound(0.03 * tier, 2),
    exp: tier * tier * 10,
  }
}

// --- walka ----------------------------------------------------------------------------
const MAX_ROUNDS = 24
const MAX_ATTACKS_PER_ROUND = 5
export type Side = 'attacker' | 'defender'
export interface Blow {
  by: Side
  damage: number
  /** Życie, które zostało trafionemu. */
  left: number
}
export interface FightResult {
  blows: Blow[]
  hp: Record<Side, number>
  winner: Side | null
}
type Fighter = CoreStats & { hp: number }

/** Szybszy uderza pierwszy, tyle razy, ile razy jest szybszy; wolniejszy oddaje raz na rundę. */
export function fight(attacker: Fighter, defender: Fighter): FightResult {
  const fighters = { attacker, defender }
  const hp = { attacker: attacker.hp, defender: defender.hp }
  const [fast, slow]: [Side, Side] =
    attacker.speed < defender.speed ? ['defender', 'attacker'] : ['attacker', 'defender']
  const ratio = fighters[fast].speed / Math.max(fighters[slow].speed, 1)
  const attacks = Math.min(Math.max(Math.floor(ratio), 1), MAX_ATTACKS_PER_ROUND)
  const blows: Blow[] = []
  const strike = (by: Side, target: Side) => {
    const force = (fighters[by].attack * rng.int(90, 110)) / 100
    const damage = Math.max(0, Math.floor(force - fighters[target].defence))
    hp[target] = Math.max(0, phpRound(hp[target] - damage, 3))
    blows.push({ by, damage, left: hp[target] })
  }
  for (let round = 0; round < MAX_ROUNDS && hp[fast] > 0 && hp[slow] > 0; round++) {
    for (let i = 0; i < attacks && hp[slow] > 0; i++) strike(fast, slow)
    if (hp[slow] > 0) strike(slow, fast)
  }
  const winner = hp.attacker <= 0 ? 'defender' : hp.defender <= 0 ? 'attacker' : null
  return { blows, hp, winner }
}

const VICTORY_BONUS = 1.2
/** Nagroda dla właściciela zwycięzcy, taka sama na obu arenach. */
export function fightReward(loser: CoreStats & Pick<CoreSpecies, 'tier'>): { gold: number; mithril: number } {
  return {
    gold: Math.ceil((worth(loser) / 2) * VICTORY_BONUS),
    mithril: Math.floor((Math.sqrt(worth(loser)) / 3) * VICTORY_BONUS),
  }
}
/** Zwycięzca hartuje się: im wyższy stopień pokonanego gatunku, tym więcej maksymalnego życia. */
export const victoryHp = (loserTier: number): number => rng.int(1, loserTier) / 10
