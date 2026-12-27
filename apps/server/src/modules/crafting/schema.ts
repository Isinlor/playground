import type { ItemType, Resource } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import {
  boolean,
  check,
  doublePrecision,
  index,
  integer,
  jsonb,
  pgTable,
  primaryKey,
  smallint,
  text,
  uniqueIndex,
} from 'drizzle-orm/pg-core'
import { id, money, playerRef } from '../../core/schema.ts'

export type Craft = 'smithy' | 'sawmill' | 'jeweller' | 'alchemy'

/** Plany i przepisy na sprzedaż w warsztatach. */
export const craftPlans = pgTable(
  'craft_plans',
  {
    id: id(),
    craft: text('craft').$type<Craft>().notNull(),
    name: text('name').notNull(),
    price: money('price').notNull(),
    level: integer('level').notNull(),
    /** Rodzaj przedmiotu; null dla przepisów na mikstury. */
    type: text('type').$type<ItemType>(),
    twoHanded: boolean('two_handed').notNull().default(false),
    /** Sztabki albo kłody (każdego użytego drewna) na jedną sztukę. */
    materials: integer('materials').notNull().default(0),
    /** Najwyższa premia pierścienia. */
    maxBonus: integer('max_bonus').notNull().default(0),
    /** Zioła na jedną miksturę. */
    herbs: jsonb('herbs').$type<Partial<Record<Resource, number>>>().notNull().default({}),
  },
  (t) => [
    uniqueIndex('craft_plans_name_unique').on(t.craft, t.name),
    check('craft_plans_level_check', sql`${t.level} >= 0`),
  ],
)
export type CraftPlan = typeof craftPlans.$inferSelect

export const playerCraftPlans = pgTable(
  'player_craft_plans',
  {
    playerId: playerRef().notNull(),
    planId: integer('plan_id')
      .notNull()
      .references(() => craftPlans.id, { onDelete: 'cascade' }),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.planId] }), index('player_craft_plans_plan_idx').on(t.planId)],
)

/** Pierścień odłożony na warsztat, z którego powstaje relikt. */
export interface RingBase {
  name: string
  power: number
  minLevel: number
  value: number
}
/** Zaczęty przedmiot, na który zabrakło energii. W każdym warsztacie najwyżej jeden. */
export const unfinishedWorks = pgTable(
  'unfinished_works',
  {
    playerId: playerRef().notNull(),
    craft: text('craft').$type<Craft>().notNull(),
    planId: integer('plan_id')
      .notNull()
      .references(() => craftPlans.id, { onDelete: 'cascade' }),
    /** Metal, rodzaj drewna albo cecha pierścienia. */
    variant: text('variant').notNull(),
    /** Przekuwany pierścień; tylko dla reliktów. */
    ring: jsonb('ring').$type<RingBase>(),
    energyUsed: doublePrecision('energy_used').notNull(),
    energyNeeded: doublePrecision('energy_needed').notNull(),
  },
  (t) => [
    primaryKey({ columns: [t.playerId, t.craft] }),
    check('unfinished_works_energy_check', sql`${t.energyUsed} > 0 and ${t.energyUsed} < ${t.energyNeeded}`),
  ],
)
export type UnfinishedWork = typeof unfinishedWorks.$inferSelect

/** Własna huta gracza; poziom decyduje, które metale może wytapiać. */
export const smelters = pgTable(
  'smelters',
  {
    playerId: playerRef().primaryKey(),
    level: smallint('level').notNull(),
  },
  (t) => [check('smelters_level_check', sql`${t.level} between 1 and 5`)],
)

/** Licencje drwalskie: 1 = sosny, 2 = także leszczyny, 3 = także cisy, 4 = także wiązy. */
export const lumberLicences = pgTable(
  'lumber_licences',
  {
    playerId: playerRef().primaryKey(),
    level: smallint('level').notNull(),
  },
  (t) => [check('lumber_licences_level_check', sql`${t.level} between 1 and 4`)],
)

/** Valary: punkty za promowanie gry. */
export const premiumPoints = pgTable(
  'premium_points',
  {
    playerId: playerRef().primaryKey(),
    /** Do wymiany / zebrane w tej erze / zebrane we wszystkich erach. */
    balance: integer('balance').notNull().default(0),
    era: integer('era').notNull().default(0),
    total: integer('total').notNull().default(0),
  },
  (t) => [check('premium_points_balance_check', sql`${t.balance} >= 0`)],
)
