import { index, integer, pgTable, primaryKey, text } from 'drizzle-orm/pg-core'
import { at, createdAt, id, playerRef, players } from '../../core/schema.ts'

export const mailMessages = pgTable(
  'mail_messages',
  {
    id: id(),
    /** Skrzynka, w której leży list. */
    ownerId: playerRef('owner_id').notNull(),
    /** Puste, gdy nadawca skasował konto. */
    senderId: integer('sender_id').references(() => players.id, { onDelete: 'set null' }),
    title: text('title').notNull(),
    body: text('body').notNull(),
    createdAt: createdAt(),
    readAt: at('read_at'),
  },
  (t) => [index('mail_messages_owner_idx').on(t.ownerId, t.createdAt)],
)

/** Gracze, od których właściciel skrzynki nie przyjmuje poczty. */
export const mailBlocks = pgTable(
  'mail_blocks',
  {
    playerId: playerRef().notNull(),
    blockedId: playerRef('blocked_id').notNull(),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.blockedId] })],
)
