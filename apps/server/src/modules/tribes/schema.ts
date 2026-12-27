import type { ArmyMission } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import {
  type AnyPgColumn,
  boolean,
  check,
  index,
  integer,
  pgTable,
  primaryKey,
  smallint,
  text,
  uniqueIndex,
} from 'drizzle-orm/pg-core'
import { at, createdAt, id, playerRef, players, tribes } from '../../core/schema.ts'

const tribeRef = (name = 'tribe_id') =>
  integer(name)
    .notNull()
    .references((): AnyPgColumn => tribes.id, { onDelete: 'cascade' })

/** Armie najemników wysłane do innych klanów. */
export const tribeArmies = pgTable(
  'tribe_armies',
  {
    id: id(),
    tribeId: tribeRef(),
    targetTribeId: tribeRef('target_tribe_id'),
    name: text('name').notNull(),
    /** Armie z tym samym hasłem i celem walczą razem. */
    password: text('password').notNull(),
    mission: text('mission').$type<ArmyMission>().notNull(),
    returning: boolean('returning').notNull().default(false),
    mercenaries: integer('mercenaries').notNull(),
    attack: integer('attack').notNull(),
    defence: integer('defence').notNull(),
    /** Kiedy armia dotrze do celu, a gdy wraca - do domu. */
    arrivesAt: at('arrives_at').notNull(),
  },
  (t) => [
    index('tribe_armies_tribe_idx').on(t.tribeId),
    index('tribe_armies_target_idx').on(t.targetTribeId),
    check('tribe_armies_target_check', sql`${t.tribeId} <> ${t.targetTribeId}`),
    check('tribe_armies_mercenaries_check', sql`${t.mercenaries} > 0`),
  ],
)
export type TribeArmy = typeof tribeArmies.$inferSelect

export const GEAR_TYPES = ['weapon', 'armor', 'helmet', 'shield', 'legs'] as const
export type GearType = (typeof GEAR_TYPES)[number]
/** Uzbrojenie najemników: w magazynie wojskowym (`armyId` puste) albo przydzielone armii. */
export const tribeGear = pgTable(
  'tribe_gear',
  {
    id: id(),
    tribeId: tribeRef(),
    armyId: integer('army_id').references(() => tribeArmies.id, { onDelete: 'cascade' }),
    type: text('type').$type<GearType>().notNull(),
    power: integer('power').notNull(),
    amount: integer('amount').notNull(),
  },
  (t) => [
    uniqueIndex('tribe_gear_stock_unique').on(t.tribeId, t.type, t.power).where(sql`${t.armyId} is null`),
    uniqueIndex('tribe_gear_army_unique').on(t.armyId, t.type, t.power).where(sql`${t.armyId} is not null`),
    check('tribe_gear_amount_check', sql`${t.amount} > 0`),
  ],
)

/** Sejf na elementy astralne i budowa astralnej machiny. */
export const tribeAstral = pgTable(
  'tribe_astral',
  {
    tribeId: tribeRef().primaryKey(),
    safeLevel: smallint('safe_level').notNull().default(0),
    /** Energia już wbudowana w machinę. */
    machineUsed: integer('machine_used').notNull().default(0),
    /** Energia przeznaczona dzisiaj; wejdzie do machiny przy głównym resecie. */
    machineDirected: integer('machine_directed').notNull().default(0),
  },
  (t) => [
    check('tribe_astral_safe_check', sql`${t.safeLevel} between 0 and 3`),
    check('tribe_astral_energy_check', sql`${t.machineUsed} >= 0 and ${t.machineDirected} >= 0`),
  ],
)

export const tribeTopics = pgTable(
  'tribe_topics',
  {
    id: id(),
    tribeId: tribeRef(),
    authorId: integer('author_id').references(() => players.id, { onDelete: 'set null' }),
    title: text('title').notNull(),
    body: text('body').notNull(),
    sticky: boolean('sticky').notNull().default(false),
    createdAt: createdAt(),
    /** Chwila ostatniego wpisu; późniejsza niż ostatnia wizyta oznacza temat jako nowy. */
    activeAt: at('active_at').notNull().defaultNow(),
  },
  (t) => [index('tribe_topics_tribe_idx').on(t.tribeId)],
)
export const tribeReplies = pgTable(
  'tribe_replies',
  {
    id: id(),
    topicId: integer('topic_id')
      .notNull()
      .references(() => tribeTopics.id, { onDelete: 'cascade' }),
    authorId: integer('author_id').references(() => players.id, { onDelete: 'set null' }),
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('tribe_replies_topic_idx').on(t.topicId)],
)
export const tribeTopicReads = pgTable(
  'tribe_topic_reads',
  {
    playerId: playerRef().notNull(),
    topicId: integer('topic_id')
      .notNull()
      .references(() => tribeTopics.id, { onDelete: 'cascade' }),
    readAt: at('read_at').notNull().defaultNow(),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.topicId] })],
)

/** Rozmowy w karczmie klanowej. */
export const tribeChatMessages = pgTable(
  'tribe_chat_messages',
  {
    id: id(),
    tribeId: tribeRef(),
    /** Puste, gdy mówi obsługa karczmy. */
    authorId: integer('author_id').references(() => players.id, { onDelete: 'cascade' }),
    speaker: text('speaker'),
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [
    index('tribe_chat_messages_tribe_idx').on(t.tribeId, t.id),
    check('tribe_chat_messages_author_check', sql`num_nonnulls(${t.authorId}, ${t.speaker}) = 1`),
  ],
)
export const tribeChatBans = pgTable(
  'tribe_chat_bans',
  {
    tribeId: tribeRef(),
    playerId: playerRef().notNull(),
    reason: text('reason').notNull().default(''),
    resetsLeft: integer('resets_left').notNull(),
    bannedById: integer('banned_by_id').references(() => players.id, { onDelete: 'set null' }),
  },
  (t) => [
    primaryKey({ columns: [t.tribeId, t.playerId] }),
    check('tribe_chat_bans_resets_check', sql`${t.resetsLeft} >= 0`),
  ],
)
/** Kto ostatnio siedział w karczmie. */
export const tribeChatPresence = pgTable('tribe_chat_presence', {
  playerId: playerRef().primaryKey(),
  tribeId: tribeRef(),
  seenAt: at('seen_at').notNull().defaultNow(),
})
