import { eq, lt, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { rng } from '../../core/rng.ts'
import { potionCatalog } from '../../core/schema.ts'
import { content } from '../../core/seed.ts'
import { ringStock } from './schema.ts'
import { RING } from './shops.ts'

/** Tyle najwyżej sztuk każdej mikstury dowozi alchemik i pierścieni wykuwa jubiler przed resetem. */
const MAX_NEW_POTIONS = 50
const MAX_NEW_RINGS = 4

export const hooks: ModuleHooks = {
  async seed(tx) {
    await tx.insert(ringStock).values(await content<typeof ringStock.$inferInsert>('ring-stock'))
  },

  async every(tx) {
    await tx
      .update(potionCatalog)
      .set({ stock: sql`${potionCatalog.stock} + ${rng.int(1, MAX_NEW_POTIONS)}` })
      .where(eq(potionCatalog.sold, true))
    for (const ring of await tx.select().from(ringStock).where(lt(ringStock.amount, RING.maxStock))) {
      await tx
        .update(ringStock)
        .set({ amount: Math.min(ring.amount + rng.int(1, MAX_NEW_RINGS), RING.maxStock) })
        .where(eq(ringStock.name, ring.name))
    }
  },
}
