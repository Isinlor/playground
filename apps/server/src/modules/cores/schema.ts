import { sql } from 'drizzle-orm'
import { boolean, check, doublePrecision, index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { id, money, playerRef } from '../../core/schema.ts'

/** Arena, na której walczy gatunek: zwykła albo magiczna. */
export const ARENAS = ['normal', 'magic'] as const
export type Arena = (typeof ARENAS)[number]
export const CORE_STATS = ['attack', 'defence', 'speed'] as const
export type CoreStat = (typeof CORE_STATS)[number]
export type CoreGender = 'male' | 'female'
/** Odpoczywa, jest zapisany na arenę, wystawiony na sprzedaż albo służy w strażnicy. */
export type CoreStatus = 'idle' | 'arena' | 'market' | 'outpost'

const coreStats = () => ({
  attack: doublePrecision('attack').notNull(),
  defence: doublePrecision('defence').notNull(),
  speed: doublePrecision('speed').notNull(),
  maxHp: doublePrecision('max_hp').notNull(),
})

/** Gatunki chowańców (dawne `coresbase`). Wyższe id to rzadszy i cenniejszy gatunek. */
export const coreSpecies = pgTable('core_species', {
  id: id(),
  name: text('name').notNull().unique(),
  arena: text('arena').$type<Arena>().notNull(),
  /** Stopień gatunku: energia treningu i rozmnażania, od niego rosną koszty i nagrody. */
  tier: integer('tier').notNull(),
  /** Wiek w dniach, od którego chowaniec może się rozmnażać. */
  maturity: integer('maturity').notNull(),
  ...coreStats(),
  /** Cechy, które trenuje się szybciej. */
  talents: text('talents').array().$type<CoreStat[]>().notNull(),
  /** Szansa przywołania w pojedynczej próbie, w dziesiątych częściach promila. */
  summonChance: integer('summon_chance').notNull(),
  description: text('description').notNull(),
})
export type CoreSpecies = typeof coreSpecies.$inferSelect

export const cores = pgTable(
  'cores',
  {
    id: id(),
    ownerId: playerRef('owner_id').notNull(),
    speciesId: integer('species_id')
      .notNull()
      .references(() => coreSpecies.id),
    /** Imię nadane przez właściciela; puste, dopóki go nie nada. */
    name: text('name').notNull().default(''),
    gender: text('gender').$type<CoreGender>().notNull(),
    ...coreStats(),
    hp: doublePrecision('hp').notNull(),
    age: integer('age').notNull().default(0),
    /** Dni odpoczynku do następnego rozrodu. */
    rest: integer('rest').notNull().default(0),
    status: text('status').$type<CoreStatus>().notNull().default('idle'),
    price: money('price'),
    /** Trzymany w osobnej zagrodzie, z dala od chowańców do rozrodu. */
    separatePen: boolean('separate_pen').notNull().default(false),
    /** Walki stoczone od ostatniego resetu. */
    fights: integer('fights').notNull().default(0),
    wins: integer('wins').notNull().default(0),
    losses: integer('losses').notNull().default(0),
  },
  (t) => [
    index('cores_owner_idx').on(t.ownerId),
    index('cores_status_idx').on(t.status),
    index('cores_wins_idx').on(t.wins),
    check('cores_hp_check', sql`${t.hp} >= 0 and ${t.hp} <= ${t.maxHp}`),
    check('cores_price_check', sql`(${t.status} = 'market') = (${t.price} is not null)`),
    check('cores_price_positive_check', sql`${t.price} > 0`),
  ],
)
