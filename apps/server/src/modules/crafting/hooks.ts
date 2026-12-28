import type { ItemType, Resource } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { content } from '../../core/seed.ts'
import { craftPlans, lumberLicences, playerCraftPlans, smelters, unfinishedWorks } from './schema.ts'

interface PlanSeed {
  name: string
  cost: number
  level: number
}
interface ItemPlanSeed extends PlanSeed {
  type: ItemType
  twoHanded: boolean
}

/** Co rzemieślnik ma na własność. */
const BELONGINGS = [playerCraftPlans, unfinishedWorks, smelters, lumberLicences]

export const hooks: ModuleHooks = {
  async seed(tx) {
    const smith = await content<ItemPlanSeed & { bars: number }>('smith-plans')
    const mill = await content<ItemPlanSeed & { wood: number }>('mill-plans')
    const rings = await content<PlanSeed & { bonus: number }>('jeweller-plans')
    const recipes = await content<PlanSeed & Record<string, number>>('alchemy-recipes')
    await tx.insert(craftPlans).values([
      ...smith.map(({ cost, bars, ...plan }) => ({
        ...plan,
        craft: 'smithy' as const,
        price: cost,
        materials: bars,
      })),
      ...mill.map(({ cost, wood, ...plan }) => ({
        ...plan,
        craft: 'sawmill' as const,
        price: cost,
        materials: wood,
      })),
      ...rings.map(({ cost, bonus, ...plan }) => ({
        ...plan,
        craft: 'jeweller' as const,
        type: 'ring' as const,
        price: cost,
        maxBonus: bonus,
      })),
      ...recipes.map(({ name, cost, level, ...herbs }) => ({
        craft: 'alchemy' as const,
        name,
        level,
        price: cost,
        herbs: Object.fromEntries(Object.entries(herbs).filter(([, amount]) => amount > 0)) as Partial<
          Record<Resource, number>
        >,
      })),
    ])
  },

  async resetPlayer(tx, playerId) {
    for (const table of BELONGINGS) {
      await tx.delete(table).where(eq(table.playerId, playerId))
    }
  },
  async newEra(tx) {
    for (const table of BELONGINGS) await tx.delete(table)
  },
}
