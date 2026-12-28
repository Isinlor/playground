import { boolean, index, integer, pgTable, primaryKey, text } from 'drizzle-orm/pg-core'
import { at, createdAt, id, playerRef, players } from '../../core/schema.ts'

/** Rozmowa dwóch graczy na jeden temat. */
export const mailThreads = pgTable('mail_threads', {
  id: id(),
  subject: text('subject').notNull(),
  /** Poczta do władz: dociera także od gracza, którego odbiorca zablokował. */
  official: boolean('official').notNull().default(false),
  createdAt: createdAt(),
})

export const mailMessages = pgTable(
  'mail_messages',
  {
    id: id(),
    threadId: integer('thread_id')
      .notNull()
      .references(() => mailThreads.id, { onDelete: 'cascade' }),
    senderId: integer('sender_id').references(() => players.id, { onDelete: 'set null' }),
    recipientId: integer('recipient_id').references(() => players.id, { onDelete: 'set null' }),
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('mail_messages_thread_idx').on(t.threadId, t.id)],
)

/**
 * Egzemplarz listu w skrzynce jednej ze stron. Usunięcie listu kasuje tylko własny
 * egzemplarz, a list bez egzemplarzy znika z bazy.
 */
export const mailCopies = pgTable(
  'mail_copies',
  {
    messageId: integer('message_id')
      .notNull()
      .references(() => mailMessages.id, { onDelete: 'cascade' }),
    ownerId: playerRef('owner_id').notNull(),
    readAt: at('read_at'),
    saved: boolean('saved').notNull().default(false),
  },
  (t) => [primaryKey({ columns: [t.messageId, t.ownerId] }), index('mail_copies_owner_idx').on(t.ownerId)],
)

/** Gracze, od których dana osoba nie chce listów. */
export const mailBlocks = pgTable(
  'mail_blocks',
  {
    ownerId: playerRef('owner_id').notNull(),
    blockedId: playerRef('blocked_id').notNull(),
  },
  (t) => [primaryKey({ columns: [t.ownerId, t.blockedId] })],
)

/** Zakaz pisania listów nałożony przez władze. */
export const mailBans = pgTable('mail_bans', {
  playerId: playerRef().primaryKey(),
  createdAt: createdAt(),
})
