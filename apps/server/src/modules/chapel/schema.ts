import { sql } from 'drizzle-orm'
import { check, index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { at, authorRef, createdAt, id, playerRef } from '../../core/schema.ts'

/** Od oświadczyn, przez potwierdzone narzeczeństwo i termin, po zawarte małżeństwo. */
export const marriages = pgTable(
  'marriages',
  {
    id: id(),
    proposerId: playerRef('proposer_id').notNull(),
    partnerId: playerRef('partner_id').notNull(),
    confirmedAt: at('confirmed_at'),
    weddingAt: at('wedding_at'),
    marriedAt: at('married_at'),
    createdAt: createdAt(),
  },
  (t) => [
    index('marriages_proposer_idx').on(t.proposerId),
    index('marriages_partner_idx').on(t.partnerId),
    check('marriages_two_people_check', sql`${t.proposerId} <> ${t.partnerId}`),
  ],
)
export type Marriage = typeof marriages.$inferSelect

/** Ile razy zerwano zaręczyny gracza (liczy się do osiągnięć). */
export const brokenEngagements = pgTable('broken_engagements', {
  playerId: playerRef().primaryKey(),
  count: integer('count').notNull().default(0),
})

/** Po kim gracz owdowiał: konto małżonka zostało usunięte, zostało tylko imię. */
export const widowhoods = pgTable('widowhoods', {
  playerId: playerRef().primaryKey(),
  spouseName: text('spouse_name').notNull(),
})

/** „Kaplica” (mówią zaproszeni) i „Przed kaplicą” (mówią wszyscy). */
export const CHAPEL_ROOMS = ['inside', 'outside'] as const
export type ChapelRoom = (typeof CHAPEL_ROOMS)[number]

export const chapelMessages = pgTable(
  'chapel_messages',
  {
    id: id(),
    room: text('room').$type<ChapelRoom>().notNull(),
    authorId: authorRef(),
    /** Imię postaci, w której imieniu mówi kapłan albo sama gra. */
    voice: text('voice'),
    /** Szept widzą tylko nadawca i odbiorca. */
    recipientId: playerRef('recipient_id'),
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('chapel_messages_room_idx').on(t.room, t.id)],
)
/** Prawo głosu wewnątrz kaplicy i zakaz mówienia przed nią; oba wygasają po podanej liczbie resetów. */
export const chapelInvitations = pgTable('chapel_invitations', {
  playerId: playerRef().primaryKey(),
  resets: integer('resets').notNull(),
})
export const chapelBans = pgTable('chapel_bans', {
  playerId: playerRef().primaryKey(),
  resets: integer('resets').notNull(),
})
/** Kto jest teraz na ceremonii. */
export const chapelGuests = pgTable('chapel_guests', {
  playerId: playerRef().primaryKey(),
  seenAt: at('seen_at').notNull().defaultNow(),
})
