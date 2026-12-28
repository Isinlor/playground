import type { SQL } from 'drizzle-orm'
import { and, eq, isNotNull, ne } from 'drizzle-orm'
import { items, potions } from '../../core/schema.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { coreLabel, coreOffersOf, withdrawCores } from '../cores/service.ts'
import { astralStall } from './astral.ts'
import { itemsStall, ringsStall } from './items.ts'
import { potionsStall } from './potions.ts'
import { herbsStall, mineralsStall } from './resources.ts'
import { resourceOffers } from './schema.ts'
import { type OfferTable, offersOf, type Stall, stallKeeping } from './stall.ts'

export interface OwnOffer {
  id: number
  label: string
  amount: number
  price: number
}
async function ownOffers<T extends OfferTable, Spec extends object, Thing>(
  tx: Executor,
  stall: Stall<T, Spec, Thing>,
  ownerId: number,
  scope: SQL | undefined = stall.scope,
): Promise<OwnOffer[]> {
  const offers = await offersOf(tx, { table: stall.table, ...(scope ? { scope } : {}) }, ownerId)
  return offers.map((offer) => ({
    id: offer.id,
    label: (stall.detail ?? stall.label)(stall.spec(offer)),
    amount: offer.amount,
    price: offer.marketPrice,
  }))
}

/** Wszystkie oferty gracza z podziałem na rynki. Pierścienie mają osobny rynek, choć leżą wśród przedmiotów. */
export async function playerOffers(tx: Executor, ownerId: number) {
  return {
    minerals: await ownOffers(tx, mineralsStall, ownerId),
    herbs: await ownOffers(tx, herbsStall, ownerId),
    items: await ownOffers(tx, itemsStall, ownerId, ne(items.type, 'ring')),
    potions: await ownOffers(tx, potionsStall, ownerId),
    astral: await ownOffers(tx, astralStall, ownerId),
    rings: await ownOffers(tx, ringsStall, ownerId),
    cores: (await coreOffersOf(tx, ownerId)).map(
      (core): OwnOffer => ({ id: core.id, label: coreLabel(core), amount: 1, price: core.price! }),
    ),
  }
}
export type MarketKey = keyof Awaited<ReturnType<typeof playerOffers>>

/** Zdejmuje oferty gracza ze wszystkich rynków i oddaje mu towar; zwraca ich liczbę. */
export async function withdrawAllOffers(tx: Tx, ownerId: number): Promise<number> {
  return (
    (await stallKeeping(mineralsStall).clear(tx, ownerId)) +
    (await stallKeeping(herbsStall).clear(tx, ownerId)) +
    (await stallKeeping(itemsStall).clear(tx, ownerId)) +
    (await stallKeeping(potionsStall).clear(tx, ownerId)) +
    (await stallKeeping(astralStall).clear(tx, ownerId)) +
    (await withdrawCores(tx, ownerId))
  )
}

/** Usuwa oferty razem z towarem (pełne wyczyszczenie konta); ofert astralnych to nie dotyczy. */
export async function destroyOffers(tx: Tx, ownerId: number): Promise<void> {
  for (const table of [items, potions, resourceOffers]) {
    await tx.delete(table).where(and(eq(table.ownerId, ownerId), isNotNull(table.marketPrice)))
  }
}
