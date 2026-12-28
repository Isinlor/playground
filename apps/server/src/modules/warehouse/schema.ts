import type { Resource } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import { bigint, check, doublePrecision, integer, pgTable, primaryKey, text } from 'drizzle-orm/pg-core'

const quantity = (name: string) => bigint(name, { mode: 'number' }).notNull().default(0)

/**
 * Obrót surowcem w kolejnych dniach handlu. Najwyższy `day` to dzisiaj; magazyn pamięta
 * ostatnie dziesięć dni, bo z nich wylicza następną cenę.
 */
export const warehouseDays = pgTable(
  'warehouse_days',
  {
    day: integer('day').notNull(),
    resource: text('resource').$type<Resource>().notNull(),
    /** Cena skupu przed zaokrągleniem do całych sztuk złota. */
    price: doublePrecision('price').notNull(),
    /** Ile sztuk gracze sprzedali magazynowi, a ile od niego kupili. */
    sold: quantity('sold'),
    bought: quantity('bought'),
    /** Stan magazynu na koniec dnia, a dla dzisiejszego dnia bieżący. */
    stock: quantity('stock'),
  },
  (t) => [
    primaryKey({ columns: [t.resource, t.day] }),
    check('warehouse_days_price_check', sql`${t.price} > 0`),
    check('warehouse_days_amounts_check', sql`${t.sold} >= 0 and ${t.bought} >= 0 and ${t.stock} >= 0`),
  ],
)
export type WarehouseDay = typeof warehouseDays.$inferSelect
