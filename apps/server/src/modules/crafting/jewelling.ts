import { STAT_GENITIVE, type Stat } from '@orodlin/shared'
import { ringStat } from '../../core/bonuses.ts'
import type { NewItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import type { Item } from '../../core/schema.ts'
import type { CraftPlan } from './schema.ts'

export const PLAIN_RING: NewItem = { name: 'pierścień', type: 'ring', minLevel: 1, power: 0, value: 3 }
const MAX_CHANCE = 95

/** Pierścienie, które wzmacniają cechy jubilera; siły woli wśród nich nie ma. */
export const JEWELLER_RINGS: readonly Stat[] = ['strength', 'intelligence', 'agility', 'speed', 'endurance']

// --- artefakty: pierścienie z premią do cechy --------------------------------------
/** Surowce i energia na jeden artefakt. */
export const artefactCosts = (level: number) => ({
  adamantium: level,
  crystal: Math.ceil(level / 2),
  meteor: Math.ceil(level / 4),
  energy: level * 2,
})
/** Kto ma czterokrotność poziomu pierścienia, sam wybiera cechę. */
export const canChooseStat = (skill: number, level: number): boolean => skill >= level * 4
export const artefactChance = (skill: number, level: number): number =>
  Math.min(MAX_CHANCE, (skill / level) * 50)
export const ARTEFACT_EXP = 120

export const artefactName = (plan: Pick<CraftPlan, 'name'>, stat: Stat): string =>
  `${plan.name} ${STAT_GENITIVE[stat]}`

/** Gotowy artefakt; premia zależy od umiejętności, a cecha jubilera dodaje 1/50 swojej wartości. */
export function shapeArtefact(plan: CraftPlan, stat: Stat, skill: number, statValue: number): NewItem {
  const roll = rng.int(Math.floor(skill / 2), Math.floor(skill))
  return {
    name: artefactName(plan, stat),
    type: 'ring',
    minLevel: plan.level,
    power: Math.min(Math.max(roll, 1), plan.maxBonus) + Math.floor(statValue / 50),
    value: Math.ceil(plan.price / 200),
  }
}

// --- relikty: artefakty przekute na elfie, krasnoludzkie, gnomie albo boskie ---------
export const relicCosts = (level: number) => ({ meteor: Math.ceil(level / 2), energy: level * 1.5 })
export const relicChance = (skill: number): number => Math.min(15, Math.floor(skill / 100) + 5)

const GOD_PREFIX = 'Boski'
const RELIC_PREFIXES: Record<Stat, string> = {
  agility: 'Elfi',
  speed: 'Elfi',
  strength: 'Krasnoludzki',
  endurance: 'Krasnoludzki',
  intelligence: 'Gnomi',
  willpower: 'Gnomi',
}
/** Przekuć można każdy pierścień oprócz zwykłego i gotowego reliktu. */
export const canReforge = (name: string): boolean =>
  name !== PLAIN_RING.name &&
  ![GOD_PREFIX, ...Object.values(RELIC_PREFIXES)].some((prefix) => name.startsWith(`${prefix} `))

/** Mnożniki energii: ile doświadczenia i umiejętności daje próba przekucia. */
const RELIC_REWARDS = {
  god: { power: 4, exp: 500, skill: 0.28 },
  relic: { power: 2, exp: 250, skill: 0.14 },
  failure: { power: 0, exp: 0, skill: 0.01 },
} as const
export interface RelicOutcome {
  item: NewItem | null
  exp: number
  skill: number
}

function rollRelic(skill: number): keyof typeof RELIC_REWARDS {
  const roll = rng.int(1, 100)
  if (roll === 1 && rng.int(1, 2) === 1) return 'god'
  return roll <= relicChance(skill) ? 'relic' : 'failure'
}

/** Jedna próba przekucia pierścienia. Pierścień przepada także wtedy, gdy się nie uda. */
export function reforgeRing(
  ring: Pick<Item, 'name' | 'power' | 'minLevel' | 'value'>,
  skill: number,
): RelicOutcome {
  const { energy } = relicCosts(ring.minLevel)
  const outcome = rollRelic(skill)
  const reward = RELIC_REWARDS[outcome]
  const prefix = outcome === 'god' ? GOD_PREFIX : RELIC_PREFIXES[ringStat(ring.name) ?? 'agility']
  const item: NewItem = {
    name: `${prefix} ${ring.name}`,
    type: 'ring',
    minLevel: ring.minLevel,
    power: ring.power * reward.power,
    value: Math.ceil(ring.value / 10),
  }
  return {
    item: outcome === 'failure' ? null : item,
    exp: energy * reward.exp,
    skill: energy * reward.skill,
  }
}
