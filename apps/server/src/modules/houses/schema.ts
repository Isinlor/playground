import type { Town } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import { bigint, boolean, check, index, integer, pgTable, text, uniqueIndex } from 'drizzle-orm/pg-core'
import { id, playerRef, players } from '../../core/schema.ts'

/**
 * Działka z domem albo jeszcze bez niego (0 pokoi). Gracz może mieszkać tylko w jednym domu w mieście:
 * własnym albo jako współlokator. Dom wystawiony na sprzedaż stoi pusty i nie liczy się jako mieszkanie.
 */
export const houses = pgTable(
  'houses',
  {
    id: id(),
    ownerId: playerRef('owner_id').notNull(),
    lodgerId: integer('lodger_id').references(() => players.id, { onDelete: 'set null' }),
    /** Poprzedni współlokator wyprowadził się dzisiaj; następny musi poczekać do jutra. */
    lodgerMovedOut: boolean('lodger_moved_out').notNull().default(false),
    town: text('town').$type<Town>().notNull(),
    name: text('name').notNull().default(''),
    /** Obszary ziemi: tyle najwyżej pokoi pomieści dom. */
    lands: integer('lands').notNull().default(1),
    rooms: integer('rooms').notNull().default(0),
    bedroom: boolean('bedroom').notNull().default(false),
    wardrobes: integer('wardrobes').notNull().default(0),
    /** Uroda domu. */
    value: integer('value').notNull().default(1),
    buildPoints: integer('build_points').notNull().default(10),
    /** Cena, gdy dom jest na sprzedaż. */
    salePrice: bigint('sale_price', { mode: 'number' }),
  },
  (t) => [
    uniqueIndex('houses_owner_idx').on(t.ownerId, t.town).where(sql`${t.salePrice} is null`),
    uniqueIndex('houses_lodger_idx').on(t.lodgerId, t.town),
    index('houses_town_idx').on(t.town, t.rooms),
    check('houses_town_check', sql`${t.town} in ('altara', 'ardulith')`),
    check('houses_rooms_check', sql`${t.rooms} between 0 and ${t.lands}`),
    check(
      'houses_furniture_check',
      sql`${t.wardrobes} >= 0 and ${t.bedroom}::int + ${t.wardrobes} <= ${t.rooms}`,
    ),
    check('houses_value_check', sql`${t.value} >= 1`),
    check('houses_points_check', sql`${t.buildPoints} >= 0`),
    check('houses_sale_check', sql`${t.salePrice} is null or (${t.salePrice} > 0 and ${t.lodgerId} is null)`),
    check('houses_lodger_check', sql`${t.lodgerId} <> ${t.ownerId}`),
  ],
)
export type House = typeof houses.$inferSelect
