import { and, asc, between, eq, gt, isNull, lt, or, type SQL, sql } from 'drizzle-orm'
import type { OutgoingMail } from '../../core/mailer.ts'
import { players } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { env } from '../../env.ts'

/** Po tylu dniach nieobecności konto można skasować, jeśli postać jest starsza niż `minAge`. */
const ABANDONED = { days: 22, minAge: 21 }
/** Konto, na które nikt nigdy się nie zalogował, czeka, aż postać przekroczy ten wiek. */
const UNUSED_MIN_AGE = 3

const daysAgo = (days: number): SQL => sql`now() - make_interval(days => ${days})`
const neverLogged = and(eq(players.logins, 0), isNull(players.lastSeenAt))!

/** Konta do skasowania: opuszczone oraz nigdy nieużyte. Zamrożone odświeża każdy główny reset. */
export function inactivePlayers(tx: Executor) {
  return tx
    .select({ id: players.id, name: players.name, neverLogged: sql<boolean>`${neverLogged}` })
    .from(players)
    .where(
      or(
        and(gt(players.age, ABANDONED.minAge), lt(players.lastSeenAt, daysAgo(ABANDONED.days))),
        and(gt(players.age, UNUSED_MIN_AGE), neverLogged),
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
      .where(between(players.lastSeenAt, daysAgo(days + 1), daysAgo(days)))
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
