import type { Town } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import { check, foreignKey, index, integer, pgTable, primaryKey, smallint, text } from 'drizzle-orm/pg-core'
import { id, playerRef } from '../../core/schema.ts'

export const HERBS = ['illani', 'illanias', 'nutari', 'dynallca'] as const
export type Herb = (typeof HERBS)[number]

/** Złoża, których szuka geolog i w których kopie górnik. */
export const DEPOSITS = ['copper', 'zinc', 'tin', 'iron', 'coal'] as const
export type Deposit = (typeof DEPOSITS)[number]

/** Farma gracza, po jednej w mieście. Każdego wyposażenia może być najwyżej tyle, ile obszarów. */
export const farms = pgTable(
  'farms',
  {
    playerId: playerRef().notNull(),
    town: text('town').$type<Town>().notNull(),
    lands: integer('lands').notNull().default(1),
    glasshouses: integer('glasshouses').notNull().default(0),
    irrigation: integer('irrigation').notNull().default(0),
    creepers: integer('creepers').notNull().default(0),
  },
  (t) => [
    primaryKey({ columns: [t.playerId, t.town] }),
    check('farms_lands_check', sql`${t.lands} > 0`),
    check('farms_glasshouses_check', sql`${t.glasshouses} between 0 and ${t.lands}`),
    check('farms_irrigation_check', sql`${t.irrigation} between 0 and ${t.lands}`),
    check('farms_creepers_check', sql`${t.creepers} between 0 and ${t.lands}`),
  ],
)
export type Farm = typeof farms.$inferSelect

/** Obszary farmy obsiane jednym ziołem w tym samym czasie. */
export const farmFields = pgTable(
  'farm_fields',
  {
    id: id(),
    playerId: integer('player_id').notNull(),
    town: text('town').$type<Town>().notNull(),
    herb: text('herb').$type<Herb>().notNull(),
    amount: integer('amount').notNull(),
    /** Wiek w resetach. */
    age: smallint('age').notNull().default(0),
    /** Obszary, które dzięki dniu urodzaju dadzą podwójny plon. */
    richFields: integer('rich_fields').notNull().default(0),
  },
  (t) => [
    foreignKey({ columns: [t.playerId, t.town], foreignColumns: [farms.playerId, farms.town] }).onDelete(
      'cascade',
    ),
    index('farm_fields_farm_idx').on(t.playerId, t.town),
    check('farm_fields_amount_check', sql`${t.amount} > 0`),
    check('farm_fields_rich_check', sql`${t.richFields} >= 0`),
  ],
)
export type FarmField = typeof farmFields.$inferSelect

/** Złoża odkryte przez geologa, czekające na wydobycie. */
export const mineDeposits = pgTable(
  'mine_deposits',
  {
    playerId: playerRef().notNull(),
    deposit: text('deposit').$type<Deposit>().notNull(),
    amount: integer('amount').notNull(),
  },
  (t) => [
    primaryKey({ columns: [t.playerId, t.deposit] }),
    check('mine_deposits_amount_check', sql`${t.amount} >= 0`),
  ],
)

/** Trwające poszukiwania złóż; geolog obsługuje jedno zlecenie naraz. */
export const mineSearches = pgTable(
  'mine_searches',
  {
    playerId: playerRef().primaryKey(),
    deposit: text('deposit').$type<Deposit>().notNull(),
    /** Co ile dni przychodzi raport i ile dni zostało do najbliższego. */
    interval: smallint('interval').notNull(),
    daysLeft: smallint('days_left').notNull(),
    reportsLeft: smallint('reports_left').notNull(),
  },
  (t) => [
    check('mine_searches_days_check', sql`${t.daysLeft} between 1 and ${t.interval}`),
    check('mine_searches_reports_check', sql`${t.reportsLeft} > 0`),
  ],
)
