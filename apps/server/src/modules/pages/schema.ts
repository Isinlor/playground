import { sql } from 'drizzle-orm'
import { check, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { authorRef, createdAt, id, playerRef } from '../../core/schema.ts'

export const TEAM_ROLES = ['head', 'graphics', 'code', 'help'] as const
export type TeamRole = (typeof TEAM_ROLES)[number]

/** Ludzie, którzy tworzą grę. */
export const teamMembers = pgTable('team_members', {
  id: id(),
  name: text('name').notNull(),
  role: text('role').$type<TeamRole>().notNull(),
  duties: text('duties').notNull(),
  contact: text('contact').notNull().default(''),
  /** Postać, którą członek zespołu gra w Orodlinie. */
  playerId: authorRef('player_id'),
})

/** Hala Chwały: bohaterowie i klany, które wybudowały Astralną Machinę. */
export const famousHeroes = pgTable('famous_heroes', {
  id: id(),
  name: text('name').notNull(),
  fame: text('fame').notNull(),
  era: integer('era').notNull(),
  /** ID z czasów, gdy bohater dokonał swego czynu. */
  formerId: integer('former_id').notNull(),
  playerId: authorRef('player_id'),
})
export const famousTribes = pgTable('famous_tribes', {
  id: id(),
  name: text('name').notNull(),
  members: integer('members').notNull(),
  era: integer('era').notNull(),
})

/** Aleja zasłużonych: osoby, które wsparły grę finansowo. */
export const donators = pgTable('donators', {
  id: id(),
  name: text('name').notNull(),
  playerId: authorRef('player_id'),
  createdAt: createdAt(),
})

/** Valary: punkty za głosowanie na grę w toplistach. */
export const valars = pgTable(
  'valars',
  {
    playerId: playerRef().primaryKey(),
    /** Do wymiany / zebrane w tej erze / zebrane we wszystkich erach. */
    balance: integer('balance').notNull().default(0),
    era: integer('era').notNull().default(0),
    ever: integer('ever').notNull().default(0),
  },
  (t) => [check('valars_balance_check', sql`${t.balance} >= 0`)],
)
