import { index, pgTable, text } from 'drizzle-orm/pg-core'
import { authorRef, createdAt, id } from '../../core/schema.ts'

/** Dziennik władz: kto, kiedy i wobec kogo użył swoich uprawnień. */
export const staffActions = pgTable(
  'staff_actions',
  {
    id: id(),
    actorId: authorRef('actor_id'),
    /** Gracz, którego dotyczy działanie; null = cała kraina. */
    playerId: authorRef('player_id'),
    /** BBCode; nigdy surowy HTML. */
    body: text('body').notNull(),
    createdAt: createdAt(),
  },
  (t) => [index('staff_actions_actor_idx').on(t.actorId), index('staff_actions_player_idx').on(t.playerId)],
)
