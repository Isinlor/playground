import { phpRound, type Resource } from '@orodlin/shared'
import type { NewItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { QUIVER } from '../equipment/service.ts'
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

export const BOW_WOODS = ['hazel', 'yew', 'elm', 'reinforced', 'composite'] as const
export type BowWood = (typeof BOW_WOODS)[number]

interface WoodTraits {
  suffix: string
  quality: number
  durability: number
  /** Każdego z tych rodzajów drewna trzeba tyle, ile podaje plan. */
  woods: readonly Resource[]
}
export const WOOD_TRAITS: Record<BowWood, WoodTraits> = {
  hazel: { suffix: 'z leszczyny', quality: 6, durability: 40, woods: ['hazel'] },
  yew: { suffix: 'z cisu', quality: 10, durability: 80, woods: ['yew'] },
  elm: { suffix: 'z wiązu', quality: 14, durability: 160, woods: ['elm'] },
  reinforced: { suffix: 'wzmocniony', quality: 17, durability: 320, woods: ['hazel', 'elm'] },
  composite: {
    suffix: 'kompozytowy',
    quality: 20,
    durability: 640,
    woods: ['pine', 'hazel', 'yew', 'elm'],
  },
}
/** Strzały robi się tylko z leszczyny, po 100 z jednego planu. */
export const ARROW_WOODS = ['hazel'] as const satisfies readonly Resource[]
export const ARROWS_PER_PLAN = 100

/** Rodzaj wyjątkowego przedmiotu: rzut od 1 do 101. */
const KIND_ROLLS = 101
const DWARVEN_ROLL = 67
const ELVEN_ROLL = 34

export function bowBlueprint(plan: CraftPlan, wood: BowWood): NewItem {
  const { suffix, quality, durability } = WOOD_TRAITS[wood]
  return {
    name: `${plan.name} ${suffix}`,
    type: 'bow',
    minLevel: plan.level,
    power: 0,
    speedBonus: plan.level,
    durability,
    maxDurability: durability,
    repairCost: CRAFTED_REPAIR_COST,
    value: plan.materials * quality * 3,
    twoHanded: true,
  }
}
export const arrowBlueprint = (plan: CraftPlan): NewItem => ({
  name: plan.name,
  type: 'arrows',
  minLevel: plan.level,
  power: plan.level,
  value: plan.level * 5,
  durability: QUIVER,
  maxDurability: QUIVER,
  // Kołczany łączy porównanie wszystkich cech, więc żadnej nie można pominąć.
  agilityPenalty: 0,
  speedBonus: 0,
  repairCost: 0,
  twoHanded: false,
  magic: false,
  reinforced: false,
  poison: 0,
})

/** Udana próba wykonania łuku; elfie i krasnoludzkie łuki robi tylko rzemieślnik. */
export function carveBow(plan: CraftPlan, wood: BowWood, maker: Maker): Product {
  const item = bowBlueprint(plan, wood)
  if (!isSpecial(maker.skill)) return { item, special: false }
  const roll = rng.int(1, KIND_ROLLS)
  const bonus = rollBonus(maker.skill)
  if (!maker.artisan || roll < ELVEN_ROLL) return { item, special: false }
  if (roll < DWARVEN_ROLL) {
    const speed = item.speedBonus!
    item.speedBonus = phpRound(speed + traitBonus(maker, 'speed', bonus, speed * BONUS_LIMIT))
    return { item: { ...item, name: `Elfi ${item.name}` }, special: true }
  }
  const { durability } = WOOD_TRAITS[wood]
  item.maxDurability = phpRound(durability + traitBonus(maker, 'durability', bonus, durability * BONUS_LIMIT))
  item.durability = item.maxDurability
  return { item: { ...item, name: `Krasnoludzki ${item.name}` }, special: true }
}

const MAX_EXTRA_ARROWS = 100
/** Udana próba wykonania strzał: smocze (każdy) albo dodatkowe sztuki (rzemieślnik). */
export function carveArrows(plan: CraftPlan, maker: Maker): Product {
  const item = arrowBlueprint(plan)
  const plain: Product = { item, special: false, arrows: ARROWS_PER_PLAN }
  if (!isSpecial(maker.skill)) return plain
  const roll = rng.int(1, KIND_ROLLS)
  const bonus = rollBonus(maker.skill)
  if (roll < ELVEN_ROLL) {
    const power = phpRound(plan.level + traitBonus(maker, 'power', bonus, plan.level * BONUS_LIMIT))
    return { ...plain, special: true, item: { ...item, power, name: `Smocze ${item.name}` } }
  }
  if (!maker.artisan || roll < DWARVEN_ROLL) return plain
  const extra = Math.min(rng.int(1, Math.ceil(maker.skill / 10)), MAX_EXTRA_ARROWS)
  return { ...plain, special: true, arrows: ARROWS_PER_PLAN + extra }
}
