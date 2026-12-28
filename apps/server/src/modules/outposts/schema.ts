import type { VeteranSlot } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import {
  bigint,
  check,
  doublePrecision,
  index,
  integer,
  pgTable,
  primaryKey,
  smallint,
  text,
} from 'drizzle-orm/pg-core'
import { id, playerRef } from '../../core/schema.ts'

const units = (name: string) => integer(name).notNull().default(0)

export const outposts = pgTable(
  'outposts',
  {
    playerId: playerRef().primaryKey(),
    size: integer('size').notNull().default(1),
    gold: bigint('gold', { mode: 'number' }).notNull().default(500),
    /** Punkty Akcji; większe armie dostają co reset część punktu więcej. */
    turns: doublePrecision('turns').notNull().default(3),
    fatigue: integer('fatigue').notNull().default(0),
    morale: doublePrecision('morale').notNull().default(0),
    /** Ile razy zaatakowano strażnicę od ostatniego resetu. */
    attacks: smallint('attacks').notNull().default(0),
    warriors: units('warriors'),
    archers: units('archers'),
    catapults: units('catapults'),
    barricades: units('barricades'),
    lairs: units('lairs'),
    barracks: units('barracks'),
    attackBonus: units('attack_bonus'),
    defenceBonus: units('defence_bonus'),
    taxBonus: units('tax_bonus'),
    lossesBonus: units('losses_bonus'),
    upkeepBonus: units('upkeep_bonus'),
  },
  (t) => [
    index('outposts_size_idx').on(t.size),
    check('outposts_size_check', sql`${t.size} > 0`),
    check('outposts_treasury_check', sql`${t.gold} >= 0 and ${t.turns} >= 0 and ${t.fatigue} >= 0`),
    check(
      'outposts_units_check',
      sql`least(${t.warriors}, ${t.archers}, ${t.catapults}, ${t.barricades}, ${t.lairs}, ${t.barracks}) >= 0`,
    ),
    check(
      'outposts_bonus_check',
      sql`greatest(${t.taxBonus}, ${t.lossesBonus}, ${t.upkeepBonus}) <= 50 and least(${t.attackBonus}, ${t.defenceBonus}, ${t.taxBonus}, ${t.lossesBonus}, ${t.upkeepBonus}) >= 0`,
    ),
  ],
)
export type Outpost = typeof outposts.$inferSelect

const outpostRef = () =>
  integer('player_id')
    .notNull()
    .references(() => outposts.playerId, { onDelete: 'cascade' })

export const outpostBeasts = pgTable(
  'outpost_beasts',
  {
    id: id(),
    playerId: outpostRef(),
    /** Chowaniec, który po odesłaniu wraca na polanę. */
    coreId: integer('core_id').notNull().unique(),
    name: text('name').notNull(),
    attack: integer('attack').notNull(),
    defence: integer('defence').notNull(),
    /** O tyle śmierć bestii podnosi morale przeciwnika. */
    morale: integer('morale').notNull(),
  },
  (t) => [index('outpost_beasts_player_idx').on(t.playerId)],
)

export const outpostVeterans = pgTable(
  'outpost_veterans',
  { id: id(), playerId: outpostRef(), name: text('name').notNull() },
  (t) => [index('outpost_veterans_player_idx').on(t.playerId)],
)
export const outpostVeteranGear = pgTable(
  'outpost_veteran_gear',
  {
    veteranId: integer('veteran_id')
      .notNull()
      .references(() => outpostVeterans.id, { onDelete: 'cascade' }),
    slot: text('slot').$type<VeteranSlot>().notNull(),
    itemName: text('item_name').notNull(),
    power: integer('power').notNull(),
  },
  (t) => [primaryKey({ columns: [t.veteranId, t.slot] })],
)
