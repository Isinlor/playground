import type { ItemType, Resource } from '@orodlin/shared'
import type { NewItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import type { CraftPlan } from './schema.ts'
import {
  BONUS_LIMIT,
  CRAFTED_REPAIR_COST,
  isSpecial,
  type Maker,
  type Product,
  rollBonus,
  traitBonus,
} from './special.ts'

export const METALS = ['copper', 'bronze', 'brass', 'iron', 'steel'] as const satisfies readonly Resource[]
export type Metal = (typeof METALS)[number]

interface MetalTraits {
  /** Dopisek w nazwie przedmiotu, np. „Bastard ze stali”. */
  suffix: string
  /** Im wyższa jakość, tym trudniejsza praca, ale wyższa wartość i większe premie. */
  quality: number
  /** Wytrzymałość broni i zbroi. Lżejszy ekwipunek ma połowę. */
  durability: number
  /** To samo dla przedmiotu, który powstawał na raty. */
  resumedDurability: number
}

export const METAL_TRAITS: Record<Metal, MetalTraits> = {
  copper: { suffix: 'z miedzi', quality: 6, durability: 40, resumedDurability: 40 },
  bronze: { suffix: 'z brązu', quality: 10, durability: 60, resumedDurability: 80 },
  brass: { suffix: 'z mosiądzu', quality: 14, durability: 100, resumedDurability: 160 },
  iron: { suffix: 'z żelaza', quality: 17, durability: 160, resumedDurability: 320 },
  steel: { suffix: 'ze stali', quality: 20, durability: 260, resumedDurability: 640 },
}

/** Zbroja zużywa dwa razy więcej energii i daje dwa razy więcej wprawy. */
export const smithEffort = (type: ItemType | null): number => (type === 'armor' ? 2 : 1)
const isHeavy = (type: ItemType | null): boolean => type === 'weapon' || type === 'armor'

const agilityPenalty = (type: ItemType | null, level: number): number => {
  if (type === 'armor') return Math.floor(level / 2)
  return type === 'legs' ? Math.floor(level / 5) : 0
}

/** Cechy zwykłego przedmiotu wykutego według planu z danego metalu, od razu albo na raty. */
export function smithBlueprint(plan: CraftPlan, metal: Metal, resumed = false): NewItem {
  const { suffix, quality, durability, resumedDurability } = METAL_TRAITS[metal]
  const { level, type } = plan
  const pieces = (resumed ? resumedDurability : durability) / (isHeavy(type) ? 1 : 2)
  return {
    name: `${plan.name} ${suffix}`,
    type: type!,
    minLevel: level,
    power: type === 'armor' ? level * 3 : level,
    agilityPenalty: agilityPenalty(type, level),
    durability: pieces,
    maxDurability: pieces,
    repairCost: CRAFTED_REPAIR_COST,
    value: plan.materials * quality * 3,
    twoHanded: plan.twoHanded,
  }
}

type Origin = 'dragon' | 'dwarf' | 'elf'
const PREFIXES: Record<Origin, Partial<Record<ItemType, string>>> = {
  dragon: { weapon: 'Smoczy', helmet: 'Smoczy', shield: 'Smocza', armor: 'Smocza', legs: 'Smocze' },
  dwarf: {
    weapon: 'Krasnoludzki',
    helmet: 'Krasnoludzki',
    shield: 'Krasnoludzka',
    armor: 'Krasnoludzka',
    legs: 'Krasnoludzkie',
  },
  elf: { armor: 'Elfia', legs: 'Elfie' },
}

/** Rodzaj wyjątkowego przedmiotu; `tough` dodaje jeszcze krasnoludzką wytrzymałość (1 na 100). */
function originOf(type: ItemType, roll: number): { origin: Origin; tough: boolean } {
  if (type === 'armor' || type === 'legs') {
    if (roll <= 34) return { origin: 'dragon', tough: roll === 34 }
    return roll < 68 ? { origin: 'dwarf', tough: true } : { origin: 'elf', tough: roll === 68 }
  }
  return roll <= 51 ? { origin: 'dragon', tough: roll === 51 } : { origin: 'dwarf', tough: true }
}
/** Tylko rzemieślnik robi coś innego niż zwykłe smocze przedmioty. */
const canMake = (maker: Maker, made: { origin: Origin; tough: boolean }): boolean =>
  maker.artisan || (made.origin === 'dragon' && !made.tough)

/** Udana próba: zwykły przedmiot albo, przy odrobinie szczęścia, smoczy, krasnoludzki lub elfi. */
export function forgeItem(plan: CraftPlan, metal: Metal, maker: Maker, resumed = false): Product {
  const item = smithBlueprint(plan, metal, resumed)
  if (!isSpecial(maker.skill)) return { item, special: false }
  const made = originOf(item.type, rng.int(1, 100))
  const roll = rollBonus(maker.skill)
  if (!canMake(maker, made)) return { item, special: false }

  const { quality } = METAL_TRAITS[metal]
  const durability = item.durability!
  const bonus = made.origin === 'dragon' && item.type === 'armor' ? roll * 2 : roll
  if (made.origin === 'dragon') {
    item.power = Math.trunc(item.power! + traitBonus(maker, 'power', bonus, quality * item.power!))
  }
  if (made.origin === 'elf') {
    const elfBonus = item.type === 'legs' ? Math.ceil(bonus / 2) : bonus
    const penalty = item.agilityPenalty!
    item.agilityPenalty = Math.trunc(penalty - traitBonus(maker, 'agility', elfBonus, quality * penalty))
  }
  if (made.tough) {
    item.maxDurability = Math.trunc(
      durability + traitBonus(maker, 'durability', bonus, durability * BONUS_LIMIT),
    )
    item.durability = item.maxDurability
  }
  item.name = `${PREFIXES[made.origin][item.type]} ${item.name}`
  // Kto nie jest rzemieślnikiem, za smoczą zbroję i nagolenniki dostaje zwykłe doświadczenie.
  const isWorn = item.type === 'armor' || item.type === 'legs'
  return { item, special: maker.artisan || !isWorn }
}
