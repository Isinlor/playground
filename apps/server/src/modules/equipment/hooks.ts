import { and, eq, inArray, lt, sql } from 'drizzle-orm'
import { giveResource } from '../../core/actor.ts'
import type { ModuleHooks } from '../../core/hooks.ts'
import { addItem, itemSpec } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { items, playerResources, potionCatalog, potions } from '../../core/schema.ts'
import { content } from '../../core/seed.ts'
import { addArrows } from './arrows.ts'
import { ringStock } from './schema.ts'
import { RING } from './shops.ts'

/** Tyle najwyżej sztuk każdej mikstury dowozi alchemik i pierścieni wykuwa jubiler przed resetem. */
const MAX_NEW_POTIONS = 50
const MAX_NEW_RINGS = 4
/** Mithril i drewno sosnowe, z którymi zaczyna nowa postać. */
const STARTING_RESOURCES = 50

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

  async resetPlayer(tx, playerId, hard) {
    if (hard) {
      await tx.delete(items).where(eq(items.ownerId, playerId))
      await tx.delete(potions).where(eq(potions.ownerId, playerId))
      await tx.delete(playerResources).where(eq(playerResources.playerId, playerId))
      await giveResource(tx, playerId, 'mithril', STARTING_RESOURCES)
      await giveResource(tx, playerId, 'pine', STARTING_RESOURCES)
      return
    }
    // Zwykły restart: gracz zostaje z ekwipunkiem, ale zdejmuje wszystko do plecaka.
    const worn = await tx
      .select()
      .from(items)
      .where(and(eq(items.ownerId, playerId), eq(items.place, 'equipped')))
    if (!worn.length) return
    await tx.delete(items).where(
      inArray(
        items.id,
        worn.map((item) => item.id),
      ),
    )
    for (const item of worn) {
      if (item.type === 'arrows') await addArrows(tx, playerId, itemSpec(item), item.durability)
      else await addItem(tx, { ownerId: playerId }, itemSpec(item))
    }
  },
}
