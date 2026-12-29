import { index, integer, pgTable, smallint } from 'drizzle-orm/pg-core'
import { id, money, playerRef } from '../../core/schema.ts'

/** Zabezpieczenia skrytki z elementami astralnymi; im wyższy poziom, tym trudniej ją okraść. */
export const bankSafes = pgTable('bank_safes', {
  playerId: playerRef().primaryKey(),
  level: smallint('level').notNull(),
})

/** Lokaty w Krasnoludzkim Banku. */
export const bankDeposits = pgTable(
  'bank_deposits',
  {
    id: id(),
    playerId: playerRef().notNull(),
    amount: money('amount').notNull(),
    /** Obiecany zysk w procentach. */
    interest: integer('interest').notNull(),
    resetsLeft: integer('resets_left').notNull(),
  },
  (t) => [index('bank_deposits_player_idx').on(t.playerId)],
)
export type BankDeposit = typeof bankDeposits.$inferSelect
