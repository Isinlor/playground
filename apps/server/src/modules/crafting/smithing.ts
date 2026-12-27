import type { ItemType, Resource } from '@orodlin/shared'
import type { NewItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import type { CraftPlan } from './schema.ts'
import { isSpecial, type Maker, maxDurabilityBonus, type Product, rollBonus, traitBonus } from './special.ts'

export const METALS = ['copper', 'bronze', 'brass', 'iron', 'steel'] as const satisfies readonly Resource[]
export type Metal = (typeof METALS)[number]

interface MetalTraits {
  /** Dopisek w nazwie przedmiotu, np. „Bastard ze stali”. */
  suffix: string
  /** Im wyższa jakość, tym trudniejsza praca, ale wyższa wartość i większe premie. */
  quality: number
  /** Wytrzymałość broni i zbroi. Lżejszy ekwipunek ma połowę. */
  durability: number
  repair: number
}
export const METAL_TRAITS: Record<Metal, MetalTraits> = {
  copper: { suffix: 'z miedzi', quality: 6, durability: 40, repair: 1 },
  bronze: { suffix: 'z brązu', quality: 10, durability: 60, repair: 4 },
  brass: { suffix: 'z mosiądzu', quality: 14, durability: 100, repair: 16 },
  iron: { suffix: 'z żelaza', quality: 17, durability: 160, repair: 64 },
  steel: { suffix: 'ze stali', quality: 20, durability: 260, repair: 256 },
}

/** Zbroja zużywa dwa razy więcej energii i daje dwa razy więcej wprawy. */
export const smithEffort = (type: ItemType | null): number => (type === 'armor' ? 2 : 1)
const isHeavy = (type: ItemType | null): boolean => type === 'weapon' || type === 'armor'

const agilityPenalty = (type: ItemType | null, level: number): number => {
  if (type === 'armor') return Math.floor(level / 2)
  return type === 'legs' ? Math.floor(level / 5) : 0
}

/** Cechy zwykłego przedmiotu wykutego według planu z danego metalu. */
export function smithBlueprint(plan: CraftPlan, metal: Metal): NewItem {
  const { suffix, quality, durability, repair } = METAL_TRAITS[metal]
  const { level, type } = plan
  const pieces = isHeavy(type) ? durability : durability / 2
  return {
    name: `${plan.name} ${suffix}`,
    type: type!,
    minLevel: level,
    power: type === 'armor' ? level * 3 : level,
    agilityPenalty: agilityPenalty(type, level),
    durability: pieces,
    maxDurability: pieces,
    repairCost: Math.ceil(level * repair * (1 + level / 5)) * (isHeavy(type) ? 2 : 1),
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
export function forgeItem(plan: CraftPlan, metal: Metal, maker: Maker): Product {
  const item = smithBlueprint(plan, metal)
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
      durability + traitBonus(maker, 'durability', bonus, maxDurabilityBonus(durability)),
    )
    item.durability = item.maxDurability
  }
  item.name = `${PREFIXES[made.origin][item.type]} ${item.name}`
  return { item, special: true }
}
