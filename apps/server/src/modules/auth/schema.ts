import { index, integer, jsonb, pgTable, text, uniqueIndex } from 'drizzle-orm/pg-core'
import { at, createdAt, id, playerRef } from '../../core/schema.ts'

export type LoginResult = 'success' | 'bad_credentials' | 'throttled' | 'frozen' | 'banned' | 'full'
/** Historia logowań. Na jej podstawie działa blokada prób oraz podgląd kont z tego samego IP. */
export const loginAttempts = pgTable(
  'login_attempts',
  {
    id: id(),
    ip: text('ip').notNull(),
    email: text('email').notNull(),
    playerId: playerRef(),
    result: text('result').$type<LoginResult>().notNull(),
    userAgent: text('user_agent').notNull().default(''),
    createdAt: createdAt(),
  },
  (t) => [
    index('login_attempts_ip_idx').on(t.ip, t.createdAt),
    index('login_attempts_player_idx').on(t.playerId),
  ],
)

export type BanKind = 'ip' | 'email' | 'name' | 'id'
export const bans = pgTable(
  'bans',
  {
    id: id(),
    kind: text('kind').$type<BanKind>().notNull(),
    value: text('value').notNull(),
    createdAt: createdAt(),
  },
  (t) => [uniqueIndex('bans_unique').on(t.kind, t.value)],
)

/** Jednorazowe, wygasające tokeny z listów e-mail i rejestracji przez OAuth. */
/** `reset` potwierdza restart postaci. */
export type TokenKind = 'password' | 'email' | 'oauth' | 'reset'
export const accountTokens = pgTable(
  'account_tokens',
  {
    tokenHash: text('token_hash').primaryKey(),
    kind: text('kind').$type<TokenKind>().notNull(),
    playerId: playerRef(),
    data: jsonb('data').$type<Record<string, string>>().notNull().default({}),
    expiresAt: at('expires_at').notNull(),
  },
  (t) => [index('account_tokens_player_idx').on(t.playerId)],
)

/** Podejrzenia o wielokrotne konta zapisane przy rejestracji. */
export const signupAlerts = pgTable('signup_alerts', {
  id: id(),
  playerId: playerRef().notNull(),
  ip: text('ip').notNull(),
  similarIds: integer('similar_ids').array().notNull(),
  createdAt: createdAt(),
})
