import { sql } from 'drizzle-orm'
import { index, integer, pgTable, text, uniqueIndex, uuid } from 'drizzle-orm/pg-core'
import { at, createdAt, id, playerRef, players } from '../../core/schema.ts'

export const chatMessages = pgTable(
  'chat_messages',
  {
    id: id(),
    room: text('room').notNull(),
    senderId: integer('sender_id').references(() => players.id, { onDelete: 'set null' }),
    /** Imię postaci odgrywanej przez grę lub karczmarza, np. „Barnaba”; null = mówi sam gracz. */
    speaker: text('speaker'),
    /** Adresat szeptu; null = słyszy cała sala. */
    recipientId: playerRef('recipient_id'),
    /** BBCode bez znaczników blokowych. */
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('chat_messages_room_idx').on(t.room, t.id)],
)

/** Otwarte połączenia z pokojami: jeden wiersz na okno przeglądarki. */
export const chatPresence = pgTable(
  'chat_presence',
  {
    id: uuid('id').primaryKey(),
    playerId: playerRef().notNull(),
    room: text('room').notNull(),
    seenAt: at('seen_at').notNull().defaultNow(),
  },
  (t) => [index('chat_presence_room_idx').on(t.room)],
)

export const chatBans = pgTable(
  'chat_bans',
  {
    id: id(),
    playerId: playerRef().notNull(),
    /** null = zakaz we wszystkich pokojach. */
    room: text('room'),
    resets: integer('resets').notNull(),
    reason: text('reason').notNull().default(''),
    bannedById: integer('banned_by_id').references(() => players.id, { onDelete: 'set null' }),
    createdAt: createdAt(),
  },
  (t) => [uniqueIndex('chat_bans_unique').on(t.playerId, sql`coalesce(${t.room}, '')`)],
)
