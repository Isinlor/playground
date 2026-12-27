import { sql } from 'drizzle-orm'
import {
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
import { at, createdAt, id, money, playerRef, players } from '../../core/schema.ts'

// --- oczko -----------------------------------------------------------------------------
export type BlackjackOutcome = 'playing' | 'won' | 'lost'

/**
 * Ostatnie rozdanie gracza: trwające albo zakończone. Karty krupiera leżą tylko tutaj;
 * pierwszej z nich nie wolno pokazać, dopóki gra trwa.
 */
export const blackjackGames = pgTable(
  'blackjack_games',
  {
    playerId: playerRef().primaryKey(),
    stake: money('stake').notNull(),
    playerCards: text('player_cards').array().notNull().default([]),
    dealerCards: text('dealer_cards').array().notNull().default([]),
    outcome: text('outcome').$type<BlackjackOutcome>().notNull().default('playing'),
    startedAt: createdAt(),
  },
  (t) => [check('blackjack_games_stake_check', sql`${t.stake} > 0`)],
)
export type BlackjackGame = typeof blackjackGames.$inferSelect

export const blackjackStats = pgTable('blackjack_stats', {
  playerId: playerRef().primaryKey(),
  played: integer('played').notNull().default(0),
  won: integer('won').notNull().default(0),
  lost: integer('lost').notNull().default(0),
  goldWon: money('gold_won').notNull().default(0),
  goldLost: money('gold_lost').notNull().default(0),
})

/** Najwyższe wygrane w oczku i na automatach; zostaje tylko czołówka każdej gry. */
export type RecordGame = 'blackjack' | 'slots'
export const casinoRecords = pgTable(
  'casino_records',
  {
    id: id(),
    game: text('game').$type<RecordGame>().notNull(),
    playerId: playerRef().notNull(),
    gold: money('gold').notNull(),
    wonAt: createdAt(),
  },
  (t) => [index('casino_records_top_idx').on(t.game, t.gold.desc())],
)

// --- loteria ---------------------------------------------------------------------------
/** Losowania Wielkiej Loterii. Trwa zawsze dokładnie jedno: to bez `drawnAt`. */
export const lotteries = pgTable(
  'lotteries',
  {
    id: id(),
    ticketPrice: integer('ticket_price').notNull(),
    /** Kumulacja: nieodebrane wygrane z poprzedniego losowania. */
    carriedOver: money('carried_over').notNull().default(0),
    resetsLeft: smallint('resets_left').notNull(),
    /** Pula rozlosowana między zwycięzców; znana dopiero po losowaniu. */
    pool: money('pool'),
    drawnAt: at('drawn_at'),
  },
  (t) => [
    uniqueIndex('lotteries_open_unique').on(sql`(true)`).where(sql`${t.drawnAt} is null`),
    check('lotteries_pool_check', sql`(${t.drawnAt} is null) = (${t.pool} is null)`),
  ],
)

export const lotteryCoupons = pgTable(
  'lottery_coupons',
  {
    lotteryId: integer('lottery_id')
      .notNull()
      .references(() => lotteries.id, { onDelete: 'cascade' }),
    number: integer('number').notNull(),
    playerId: playerRef().notNull(),
  },
  (t) => [
    primaryKey({ columns: [t.lotteryId, t.number] }),
    index('lottery_coupons_player_idx').on(t.playerId),
  ],
)

export const lotteryPrizes = pgTable(
  'lottery_prizes',
  {
    lotteryId: integer('lottery_id')
      .notNull()
      .references(() => lotteries.id, { onDelete: 'cascade' }),
    /** Kolejność losowania: 1 = pierwsze miejsce, 2 = drugie, 3 i 4 = trzecie. */
    draw: smallint('draw').notNull(),
    number: integer('number').notNull(),
    gold: money('gold').notNull(),
    /** Fałsz, gdy nikt nie miał tego numeru i wygrana przeszła do kumulacji. */
    claimed: boolean('claimed').notNull(),
    winnerId: integer('winner_id').references(() => players.id, { onDelete: 'set null' }),
  },
  (t) => [primaryKey({ columns: [t.lotteryId, t.draw] })],
)
