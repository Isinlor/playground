import { sql } from 'drizzle-orm'
import { check, integer, pgTable, text } from 'drizzle-orm/pg-core'

/** Pierścienie nowicjusza na składzie u jubilera. */
export const ringStock = pgTable(
  'ring_stock',
  {
    name: text('name').primaryKey(),
    amount: integer('amount').notNull(),
  },
  (t) => [check('ring_stock_amount_check', sql`${t.amount} >= 0`)],
)
