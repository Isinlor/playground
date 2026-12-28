import { index, integer, pgTable, smallint, text, unique } from 'drizzle-orm/pg-core'
import { authorRef, createdAt, id } from '../../core/schema.ts'

/** Ankiety władców. Głosować można tylko w najnowszej, dopóki trwa. */
export const polls = pgTable('polls', {
  id: id(),
  question: text('question').notNull(),
  /** Główne resety do końca głosowania; 0 = zakończona. */
  daysLeft: integer('days_left').notNull(),
  /** Liczba mieszkańców w chwili zakończenia albo zastąpienia nowszą ankietą; wcześniej null. */
  members: integer('members'),
  authorId: authorRef(),
  createdAt: createdAt(),
})
export const pollOptions = pgTable(
  'poll_options',
  {
    id: id(),
    pollId: integer('poll_id')
      .notNull()
      .references(() => polls.id, { onDelete: 'cascade' }),
    position: smallint('position').notNull(),
    label: text('label').notNull(),
  },
  (t) => [unique('poll_options_position_unique').on(t.pollId, t.position)],
)
/** Głos zostaje także po usunięciu konta, żeby wyniki się nie zmieniały. */
export const pollVotes = pgTable(
  'poll_votes',
  {
    id: id(),
    pollId: integer('poll_id')
      .notNull()
      .references(() => polls.id, { onDelete: 'cascade' }),
    optionId: integer('option_id')
      .notNull()
      .references(() => pollOptions.id, { onDelete: 'cascade' }),
    playerId: authorRef('player_id'),
  },
  (t) => [
    unique('poll_votes_player_unique').on(t.pollId, t.playerId),
    index('poll_votes_option_idx').on(t.optionId),
  ],
)
