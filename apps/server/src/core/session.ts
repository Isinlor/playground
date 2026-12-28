import '@fastify/cookie'
import { createHash, randomBytes } from 'node:crypto'
import { and, eq, gt, lt, ne } from 'drizzle-orm'
import type { FastifyReply, FastifyRequest } from 'fastify'
import { db, type Executor } from '../db/client.ts'
import { env } from '../env.ts'
import { pageName } from './page-name.ts'
import { type Player, players, sessions } from './schema.ts'

export const SESSION_COOKIE = 'orodlin_session'
const SHORT_MS = 24 * 3600_000
const LONG_MS = 28 * 24 * 3600_000
/** Obecność odświeżamy najwyżej co 30 s, żeby nie pisać do bazy przy każdym zapytaniu. */
const SEEN_EVERY_MS = 30_000

const hash = (token: string): string => createHash('sha256').update(token).digest('hex')

/** Zapisuje nową sesję w bazie i zwraca jej token. */
export async function issueSession(
  tx: Executor,
  playerId: number,
  lifetime: number = SHORT_MS,
  client: { ip: string; userAgent: string } = { ip: '', userAgent: '' },
): Promise<string> {
  const token = randomBytes(32).toString('base64url')
  await tx.delete(sessions).where(and(eq(sessions.playerId, playerId), lt(sessions.expiresAt, new Date())))
  await tx
    .insert(sessions)
    .values({ tokenHash: hash(token), playerId, expiresAt: new Date(Date.now() + lifetime), ...client })
  return token
}

/** Zakłada sesję i ustawia ciasteczko. `remember` wydłuża ją do 28 dni, jak w oryginale. */
export async function openSession(
  tx: Executor,
  playerId: number,
  request: FastifyRequest,
  reply: FastifyReply,
  remember = false,
): Promise<void> {
  const lifetime = remember ? LONG_MS : SHORT_MS
  const token = await issueSession(tx, playerId, lifetime, {
    ip: request.ip,
    userAgent: (request.headers['user-agent'] ?? '').slice(0, 300),
  })
  await tx
    .update(players)
    .set({ asleep: false })
    .where(and(eq(players.id, playerId), players.asleep))
  reply.setCookie(SESSION_COOKIE, token, {
    path: '/',
    httpOnly: true,
    sameSite: 'lax',
    secure: env.PUBLIC_URL.startsWith('https:'),
    ...(remember ? { maxAge: lifetime / 1000 } : {}),
  })
}

export async function closeSession(
  tx: Executor,
  request: FastifyRequest,
  reply: FastifyReply,
): Promise<void> {
  const token = request.cookies[SESSION_COOKIE]
  if (token) await tx.delete(sessions).where(eq(sessions.tokenHash, hash(token)))
  reply.clearCookie(SESSION_COOKIE, { path: '/' })
}

/** Wylogowuje inne urządzenia, np. po zmianie hasła. */
export async function closeOtherSessions(
  tx: Executor,
  playerId: number,
  request?: FastifyRequest,
): Promise<void> {
  const token = request?.cookies[SESSION_COOKIE]
  await tx
    .delete(sessions)
    .where(and(eq(sessions.playerId, playerId), token ? ne(sessions.tokenHash, hash(token)) : undefined))
}

/** Kładzie gracza spać: wylogowuje go wszędzie; obudzi go dopiero następne logowanie. */
export async function fallAsleep(
  tx: Executor,
  playerId: number,
  request: FastifyRequest,
  reply: FastifyReply,
): Promise<void> {
  await tx.update(players).set({ asleep: true, lastSeenAt: onlineSince() }).where(eq(players.id, playerId))
  await closeOtherSessions(tx, playerId)
  await closeSession(tx, request, reply)
}

export async function playerFromRequest(request: FastifyRequest): Promise<Player | null> {
  const token = request.cookies[SESSION_COOKIE]
  if (!token) return null
  const [row] = await db
    .select({ player: players })
    .from(sessions)
    .innerJoin(players, eq(players.id, sessions.playerId))
    .where(and(eq(sessions.tokenHash, hash(token)), gt(sessions.expiresAt, new Date())))
  if (!row) return null
  const { player } = row
  const now = new Date()
  const lastPage = pageName(request.headers['x-orodlin-page']) ?? player.lastPage
  const stale = !player.lastSeenAt || now.getTime() - player.lastSeenAt.getTime() > SEEN_EVERY_MS
  if (stale || lastPage !== player.lastPage) {
    await db
      .update(players)
      .set({ lastSeenAt: now, lastIp: request.ip, lastPage })
      .where(eq(players.id, player.id))
  }
  return player
}

/**
 * Gracz jest „online”, jeśli odezwał się w ciągu ostatnich 5 minut. Kto sam opuszcza grę, dostaje tę
 * chwilę jako czas ostatniej aktywności: znika z listy obecnych, ale wiadomo, kiedy ostatnio grał.
 */
export const onlineSince = (): Date => new Date(Date.now() - 5 * 60_000)
