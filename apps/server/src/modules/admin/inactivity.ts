import { and, asc, eq, inArray, isNull, lt, notExists, or, type SQL, sql } from 'drizzle-orm'
import type { OutgoingMail } from '../../core/mailer.ts'
import { playerRoles, players, rolePermissions } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { env } from '../../env.ts'
import { loginAttempts } from '../auth/schema.ts'
import { STAFF_PERMISSIONS } from './access.ts'

/** Po tylu dniach nieobecności konto można skasować. */
const ABANDONED_DAYS = 22
/** Założone konto, na które nikt nigdy się nie zalogował, czeka tyle dni. */
const UNUSED_DAYS = 3

const daysAgo = (days: number): SQL => sql`now() - make_interval(days => ${days})`
/** Sen w domu czyści `lastSeenAt`, więc śpiących poznajemy po ostatnim logowaniu. */
const lastActive = sql`coalesce(${players.lastSeenAt}, (
  select max(${loginAttempts.createdAt}) from ${loginAttempts}
  where ${loginAttempts.playerId} = ${players.id} and ${loginAttempts.result} = 'success'
), ${players.createdAt})`
const neverLogged = and(eq(players.logins, 0), isNull(players.lastSeenAt))!

/** Konta do skasowania: opuszczone oraz nigdy nieużyte. Władz i kont zamrożonych nie ruszamy. */
export function inactivePlayers(tx: Executor) {
  const staffRoles = tx
    .select({ one: sql`1` })
    .from(playerRoles)
    .innerJoin(rolePermissions, eq(rolePermissions.roleId, playerRoles.roleId))
    .where(and(eq(playerRoles.playerId, players.id), inArray(rolePermissions.permission, STAFF_PERMISSIONS)))
  return tx
    .select({ id: players.id, name: players.name, neverLogged: sql<boolean>`${neverLogged}` })
    .from(players)
    .where(
      and(
        eq(players.frozenDays, 0),
        or(
          lt(lastActive, daysAgo(ABANDONED_DAYS)),
          and(neverLogged, lt(players.createdAt, daysAgo(UNUSED_DAYS))),
        ),
        notExists(staffRoles),
      ),
    )
    .orderBy(asc(players.id))
}

/** Ostrzeżenia wychodzą po tylu dniach nieobecności; `left` mówi, ile zostało do skasowania konta. */
const REMINDERS = [
  { days: 14, subject: 'Orodlin - Powiadomienie o nieaktywności', left: 'w ciągu tygodnia' },
  { days: 20, subject: 'Orodlin - Ponowne powiadomienie o nieaktywności', left: 'w ciągu doby' },
]
/** Listy do graczy, których nieobecność trwa dziś dokładnie tyle, ile podaje jedno z ostrzeżeń. */
export async function inactivityReminders(tx: Executor): Promise<OutgoingMail[]> {
  const letters: OutgoingMail[] = []
  for (const { days, subject, left } of REMINDERS) {
    const absent = await tx
      .select({ name: players.name, email: players.email })
      .from(players)
      .where(
        and(
          eq(players.frozenDays, 0),
          sql`${lastActive} between ${daysAgo(days + 1)} and ${daysAgo(days)}`,
          sql`not (${neverLogged})`,
        ),
      )
    for (const { name, email } of absent) {
      const text = `Witaj ${name}!

Twoje konto w darmowej internetowej grze MMORPG - Orodlin wygaśnie ${left}, bowiem nie logowano się na nie od ${days} dni. Jeśli chcesz zachować swoje konto, odwiedź ${env.PUBLIC_URL} i zaloguj się do gry już teraz!

Prosimy nie odpowiadać na tę wiadomość, została wysłana automatycznie.

Z wyrazami szacunku,
ekipa Orodlin Team.`
      letters.push({ to: email, subject, text })
    }
  }
  return letters
}
