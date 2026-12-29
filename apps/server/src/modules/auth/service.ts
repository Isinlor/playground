import { verify } from '@node-rs/argon2'
import { and, count, eq, gt, ne, or, sql } from 'drizzle-orm'
import type { FastifyReply, FastifyRequest } from 'fastify'
import { GameError } from '../../core/errors.ts'
import { createPlayer, hashPassword, type NewPlayer } from '../../core/new-player.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { type Player, players } from '../../core/schema.ts'
import { onlineSince, openSession } from '../../core/session.ts'
import { bumpSetting, getSetting, getSettings } from '../../core/settings.ts'
import { db, type Executor, type Tx } from '../../db/client.ts'
import { env } from '../../env.ts'
import { type BanKind, bans, type LoginResult, loginAttempts, signupAlerts } from './schema.ts'

const MAX_FAILURES = 10
const WINDOW_MS = 5 * 60_000

export const MESSAGES = {
  throttled: 'Próbowałeś zalogować się zbyt dużo razy. Odczekaj 5 minut.',
  credentials:
    'Błąd przy logowaniu. Jeżeli nie jesteś zarejestrowany, zarejestruj się. W przeciwnym wypadku sprawdź pisownię i spróbuj jeszcze raz.',
  banned: 'Ponieważ zostałeś zbanowany, nie masz dostępu do gry.',
}

/**
 * Zapis odrzuconej próby musi przetrwać wycofanie transakcji, dlatego domyślnie
 * idzie osobnym połączeniem. Udane logowanie zapisuje się razem z resztą akcji.
 */
async function recordAttempt(
  request: FastifyRequest,
  email: string,
  result: LoginResult,
  playerId: number | null = null,
  tx: Executor = db,
): Promise<void> {
  await tx.insert(loginAttempts).values({
    ip: request.ip,
    email: email.slice(0, 60),
    playerId,
    result,
    userAgent: (request.headers['user-agent'] ?? '').slice(0, 300),
  })
}

export async function assertNotThrottled(request: FastifyRequest, email: string): Promise<void> {
  const [row] = await db
    .select({ failures: count() })
    .from(loginAttempts)
    .where(
      and(
        eq(loginAttempts.ip, request.ip),
        eq(loginAttempts.result, 'bad_credentials'),
        gt(loginAttempts.createdAt, new Date(Date.now() - WINDOW_MS)),
      ),
    )
  if (row!.failures >= MAX_FAILURES) {
    await recordAttempt(request, email, 'throttled')
    throw new GameError(MESSAGES.throttled, 'TOO_MANY_REQUESTS')
  }
}

export async function isBanned(
  tx: Executor,
  subject: { ip: string; id?: number; email?: string; name?: string },
): Promise<boolean> {
  const pairs: [BanKind, string | undefined][] = [
    ['ip', subject.ip],
    ['id', subject.id?.toString()],
    ['email', subject.email?.toLowerCase()],
    ['name', subject.name?.toLowerCase()],
  ]
  const conditions = pairs
    .filter((pair): pair is [BanKind, string] => pair[1] !== undefined)
    .map(([kind, value]) => and(eq(bans.kind, kind), sql`lower(${bans.value}) = ${value}`))
  const [row] = await tx
    .select({ id: bans.id })
    .from(bans)
    .where(or(...conditions))
    .limit(1)
  return row !== undefined
}

/** Wspólny finał logowania hasłem i przez OAuth: blokady, limit graczy, sesja, liczniki. */
export async function enterGame(
  tx: Tx,
  player: Player,
  request: FastifyRequest,
  reply: FastifyReply,
  remember = false,
): Promise<void> {
  const reject = async (result: LoginResult, message: string): Promise<never> => {
    await recordAttempt(request, player.email, result, player.id)
    throw new GameError(message, 'FORBIDDEN')
  }
  if (await isBanned(tx, { ...player, ip: request.ip })) await reject('banned', MESSAGES.banned)
  const permissions = await permissionsOf(tx, player.id)
  const closed = await getSettings(tx, 'closedByTech', 'closedByAdmin')
  const reason =
    closed.closedByTech !== null && !permissions.has('techStuff')
      ? closed.closedByTech
      : closed.closedByAdmin !== null && !permissions.has('adminStuff')
        ? closed.closedByAdmin
        : null
  if (reason !== null)
    throw new GameError(`Gra aktualnie posiada ograniczony dostęp. Powód: ${reason}`, 'FORBIDDEN')
  if (player.frozenDays > 0) {
    await reject(
      'frozen',
      `Nie możesz wejść do gry, ponieważ Twoje konto jest nieaktywne jeszcze przez ${player.frozenDays} dni.`,
    )
  }
  if (!permissions.has('omitUserLimit')) {
    const [online] = await tx
      .select({ count: count() })
      .from(players)
      .where(and(gt(players.lastSeenAt, onlineSince()), ne(players.id, player.id)))
    const maxOnline = await getSetting(tx, 'maxOnline')
    if (online!.count >= maxOnline) {
      await reject(
        'full',
        `Przykro mi, ale w grze może przebywać maksymalnie ${maxOnline} graczy. Spróbuj później.`,
      )
    }
  }
  await tx
    .update(players)
    .set({ logins: sql`${players.logins} + 1`, lastSeenAt: new Date(), lastIp: request.ip, packSize: 1 })
    .where(eq(players.id, player.id))
  await bumpSetting(tx, 'visitsTotal')
  await bumpSetting(tx, 'visitsToday')
  await openSession(tx, player.id, request, reply, remember)
  await recordAttempt(request, player.email, 'success', player.id, tx)
}

// Porównanie z atrapą wyrównuje czas odpowiedzi dla nieistniejących adresów.
let decoy: Promise<string> | undefined
export async function checkPassword(
  tx: Tx,
  email: string,
  password: string,
  request: FastifyRequest,
): Promise<Player> {
  await assertNotThrottled(request, email)
  const [player] = await tx
    .select()
    .from(players)
    .where(sql`lower(${players.email}) = ${email.toLowerCase()}`)
  decoy ??= hashPassword('brak-takiego-konta-1')
  const valid = await verify(player?.passwordHash ?? (await decoy), password).catch(() => false)
  if (!player || !valid) {
    await recordAttempt(request, email, 'bad_credentials', player?.id ?? null)
    throw new GameError(MESSAGES.credentials, 'UNAUTHORIZED')
  }
  return player
}

/** Zalogowany gracz potwierdza hasłem ważną zmianę (np. adresu e-mail). */
export async function confirmPassword(
  player: Player,
  password: string,
  request: FastifyRequest,
  refusal: string,
): Promise<void> {
  await assertNotThrottled(request, player.email)
  if (await verify(player.passwordHash, password).catch(() => false)) return
  // Bez ID gracza: klucz obcy czekałby na wiersz, który blokuje trwająca akcja.
  await recordAttempt(request, player.email, 'bad_credentials')
  throw new GameError(refusal)
}

/** Częste literówki w domenach pocztowych. */
const DOMAIN_TYPOS: Record<string, string> = {
  'ineria.pl': 'interia.pl',
  'nteria.pl': 'interia.pl',
  'inetria.pl': 'interia.pl',
  'go.pl': 'go2.pl',
  'tlen.com': 'tlen.pl',
  'gamil.pl': 'gmail.com',
  'gamil.com': 'gmail.com',
  'gmail.pl': 'gmail.com',
  'gmial.com': 'gmail.com',
  'gmial.pl': 'gmail.com',
  'p.pl': 'op.pl',
  'o.pl': 'op.pl',
  'os.pl': 'op.pl',
  'jahoo.pl': 'yahoo.com',
  'hotail.com': 'hotmail.com',
}
export function suggestEmail(email: string): string | null {
  const [user, domain] = email.toLowerCase().split('@')
  const fixed = domain ? DOMAIN_TYPOS[domain] : undefined
  return fixed ? `${user}@${fixed}` : null
}

/** Imiona, które mogłyby udawać władze gry. */
const RESERVED_NAMES = ['admin', 'staff', 'barnaba', 'karczmarz']

export async function assertNameFree(tx: Executor, name: string, exceptId = 0): Promise<void> {
  if (RESERVED_NAMES.includes(name.toLowerCase()))
    throw new GameError('To imię jest zastrzeżone.', 'CONFLICT')
  const [row] = await tx
    .select({ id: players.id })
    .from(players)
    .where(and(sql`lower(${players.name}) = ${name.toLowerCase()}`, ne(players.id, exceptId)))
  if (row) throw new GameError('Ktoś już wybrał takie imię.', 'CONFLICT')
}
export async function assertEmailFree(tx: Executor, email: string): Promise<void> {
  const [row] = await tx
    .select({ id: players.id })
    .from(players)
    .where(sql`lower(${players.email}) = ${email.toLowerCase()}`)
  if (row) throw new GameError('Ktoś już posiada taki adres e-mail.', 'CONFLICT')
}

/** Zakłada konto i odnotowuje inne konta z tego samego adresu IP lub z tą samą nazwą skrzynki. */
export async function signUp(tx: Tx, data: NewPlayer, request: FastifyRequest): Promise<Player> {
  const { registrationOpen, registrationClosedReason } = await getSettings(
    tx,
    'registrationOpen',
    'registrationClosedReason',
  )
  if (!registrationOpen) {
    throw new GameError(`Rejestracja jest wyłączona. ${registrationClosedReason}`.trim(), 'FORBIDDEN')
  }
  if (await isBanned(tx, { ip: request.ip, email: data.email }))
    throw new GameError(MESSAGES.banned, 'FORBIDDEN')
  await assertNameFree(tx, data.name)
  await assertEmailFree(tx, data.email)
  const mailbox = data.email.split('@')[0]!.toLowerCase()
  const similar = await tx
    .select({ id: players.id })
    .from(players)
    .where(or(eq(players.lastIp, request.ip), sql`split_part(lower(${players.email}), '@', 1) = ${mailbox}`))
    .limit(50)
  const [referrer] = data.referrerId
    ? await tx.select({ id: players.id }).from(players).where(eq(players.id, data.referrerId))
    : []
  const player = await createPlayer(tx, { ...data, referrerId: referrer?.id ?? null, lastIp: request.ip })
  if (similar.length) {
    await tx
      .insert(signupAlerts)
      .values({ playerId: player.id, ip: request.ip, similarIds: similar.map((s) => s.id) })
  }
  if (referrer) {
    await tx
      .update(players)
      .set({ referrals: sql`${players.referrals} + 1` })
      .where(eq(players.id, referrer.id))
  }
  return player
}

/** Sprawdza odpowiedź reCAPTCHA, jeśli jest skonfigurowana. */
export async function verifyCaptcha(response: string | undefined, ip: string): Promise<void> {
  if (!env.RECAPTCHA_SECRET) return
  if (!response) throw new GameError('Zaznacz formularz reCAPTCHA.')
  const result = await fetch('https://www.google.com/recaptcha/api/siteverify', {
    method: 'POST',
    body: new URLSearchParams({ secret: env.RECAPTCHA_SECRET, response, remoteip: ip }),
  })
  const { success } = (await result.json()) as { success?: boolean }
  if (!success) throw new GameError('Wygląda na to, że jednak jesteś robotem (reCAPTCHA).')
}
