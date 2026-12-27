import { integer, pgTable, text } from 'drizzle-orm/pg-core'
import { id } from '../../core/schema.ts'

/** Wpisy z bieżącej gry; dawniejsze ery opisuje `content/hall-of-fame.json`. */
export const hallOfFame = pgTable('hall_of_fame', {
  id: id(),
  name: text('name').notNull(),
  description: text('description').notNull().default(''),
  /** H: bohater, który przeszedł portal; T: klan, który zbudował astralną machinę. */
  type: text('type').$type<'H' | 'T'>().notNull(),
  era: integer('era').notNull(),
  /** Numer bohatera albo liczba członków klanu. */
  heroId: integer('hero_id').notNull(),
  newId: integer('new_id').notNull().default(0),
})
