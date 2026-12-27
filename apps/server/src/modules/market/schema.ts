import type { AstralKind, Resource } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import { check, index, pgTable, smallint, text, uniqueIndex } from 'drizzle-orm/pg-core'
import { id, money, playerRef } from '../../core/schema.ts'

/**
 * Oferty surowców i elementów astralnych. Przedmioty i mikstury na sprzedaż leżą w swoich tabelach
 * (`items.marketPrice`, `potions.marketPrice`); kolumny `ownerId`, `amount` i `marketPrice` nazywają się
 * wszędzie tak samo, dzięki czemu wszystkie kramy obsługuje jeden kod (`stalls.ts`).
 */
export const resourceOffers = pgTable(
  'resource_offers',
  {
    id: id(),
    ownerId: playerRef('owner_id').notNull(),
    resource: text('resource').$type<Resource>().notNull(),
    amount: money('amount').notNull(),
    /** Cena za sztukę. */
    marketPrice: money('market_price').notNull(),
  },
  (t) => [
    uniqueIndex('resource_offers_unique').on(t.ownerId, t.resource, t.marketPrice),
    index('resource_offers_resource_idx').on(t.resource),
    check('resource_offers_amount_check', sql`${t.amount} > 0`),
    check('resource_offers_price_check', sql`${t.marketPrice} > 0`),
  ],
)

export const astralOffers = pgTable(
  'astral_offers',
  {
    id: id(),
    ownerId: playerRef('owner_id').notNull(),
    kind: text('kind').$type<AstralKind>().notNull(),
    tier: smallint('tier').notNull(),
    piece: smallint('piece').notNull().default(0),
    amount: money('amount').notNull(),
    marketPrice: money('market_price').notNull(),
  },
  (t) => [
    uniqueIndex('astral_offers_unique').on(t.ownerId, t.kind, t.tier, t.piece, t.marketPrice),
    check('astral_offers_amount_check', sql`${t.amount} > 0`),
    check('astral_offers_price_check', sql`${t.marketPrice} > 0`),
  ],
)
