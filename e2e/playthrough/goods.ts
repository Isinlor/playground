import type { Resource } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { db, type Hero, schema } from './hero.ts'

/** Drobnych przesyłek nie opłaca się nadawać. */
export const giveable = (resource: Resource): number => (resource === 'meteor' ? 5 : 50)

interface PracticePlan {
  id: number
  /** Surowiec zużywany na punkt energii. */
  materials: number
}
interface Workplace {
  town: 'altara' | 'ardulith'
  buy: string
  craft: string
  plan: () => Promise<PracticePlan>
  cheapest: (hero: Hero, planId: number, energy: number) => Promise<unknown>
}
const { craftPlans } = schema
const simplest =
  (craft: 'smithy' | 'alchemy' | 'jeweller', name?: string) => async (): Promise<PracticePlan> => {
    const rows = await db
      .select()
      .from(craftPlans)
      .where(and(eq(craftPlans.craft, craft), eq(craftPlans.level, 1)))
      .orderBy(asc(craftPlans.price))
    const plan = rows.find((row) => !name || row.name === name)!
    return { id: plan.id, materials: plan.materials || 1 }
  }

export const workshops: Record<'P' | 'R' | 'Y', Workplace> = {
  P: {
    town: 'ardulith',
    buy: 'crafting.smithy.buyPlan',
    craft: 'crafting.smithy.craftAstral',
    plan: simplest('smithy', 'Krótki miecz'),
    async cheapest(hero, planId, energy) {
      await hero.act('crafting.smithy.forge', { planId, metal: 'copper', energy })
      await hero.attempt('equipment.sellGroup', { group: 'weapons' })
    },
  },
  R: {
    town: 'altara',
    buy: 'crafting.alchemy.buyRecipe',
    craft: 'crafting.alchemy.craftAstral',
    plan: simplest('alchemy', 'bardzo słaba mikstura z Illani'),
    async cheapest(hero, planId, energy) {
      await hero.act('crafting.alchemy.brew', { planId, amount: energy })
      await hero.attempt('equipment.sellAllPotions')
    },
  },
  Y: {
    town: 'ardulith',
    buy: 'crafting.jeweller.buyPlan',
    craft: 'crafting.jeweller.craftAstral',
    plan: simplest('jeweller', 'pierścień'),
    async cheapest(hero, _planId, energy) {
      await hero.act('crafting.jeweller.makeRings', { amount: energy })
      await hero.attempt('equipment.sellGroup', { group: 'rings' })
    },
  },
}
