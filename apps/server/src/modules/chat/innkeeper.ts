import { eq } from 'drizzle-orm'
import { rng } from '../../core/rng.ts'
import { players } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { SMALL_RESETS } from '../../scheduler.ts'

export const INNKEEPER = 'Karczmarz'
const NAME = /^karczmarzu/i
const CALL = /^karczmarzu /i
/** Karczmarz reaguje tylko na zamówienia: „… dla ID” albo „… dla wszystkich!”. Resztę zaczepek puszcza mimo uszu. */
const ORDER = /(?:\d| dla wszystkich!)$/

/** Plotek z krainy karczmarz nigdy nie zna. */
const NOTHING_NEW = 'Nic ciekawego się nie wydarzyło ostatnio.'

/** Zaczepki i odpowiedzi. `%1` to reszta zdania gracza. */
const SMALL_TALK: { ask: RegExp; answers: string[] }[] = [
  {
    ask: /^potrzebuję (.*)$/i,
    answers: [
      'Dlaczego potrzebujesz %1?',
      'Jesteś pewien, że potrzebujesz %1?',
      'Próbowałeś szukać %1 gdzieś indziej?',
    ],
  },
  {
    ask: /^jestem (.*)$/i,
    answers: ['Dlaczego uważasz, że jesteś %1?', 'Nie martw się, to przejdzie.', 'Jesteś pewny?'],
  },
  {
    ask: /^witaj()/i,
    answers: ['Miło znów Cię widzieć.', 'Witaj, podróżniku. Co podać?', 'A, znowu Ty.'],
  },
  {
    ask: /^czuję się (.*)$/i,
    answers: [
      'Dlaczego czujesz się %1?',
      'Przeszkadza Ci to?',
      'Może chcesz coś mocniejszego, dlatego że czujesz się %1?',
    ],
  },
  {
    ask: /^jesteś (.*)$/i,
    answers: ['Dlaczego uważasz, że jestem %1?', 'A może tylko tak Ci się wydaje?', 'Może i racja.'],
  },
  {
    ask: /^nie mogę (.*)$/i,
    answers: ['Dlaczego nie możesz %1?', 'Coś Ci w tym przeszkadza?', 'Na pewno próbowałeś %1?'],
  },
  {
    ask: /^dlaczego (.*)$/i,
    answers: [
      'A dlaczego uważasz, że nie?',
      'Nie mam pojęcia, dlaczego %1.',
      'Pewnie dlatego, że to niemożliwe.',
    ],
  },
  {
    ask: /^dawaj (.*)$/i,
    answers: ['Może tak trochę grzeczniej?', 'Nie mam %1, jest tylko piwo.', 'A masz pieniądze na %1?'],
  },
  { ask: /^daj (.*)$/i, answers: ['Dam %1, jak zapłacisz.', 'Zaraz podam.', 'I co jeszcze?'] },
  {
    ask: /^co sądzisz o (.*)$/i,
    answers: ['Nie mam zdania.', 'Dlaczego pytasz mnie o %1?', 'Ciężko powiedzieć.'],
  },
  { ask: /^tak()\b/i, answers: ['Cieszę się, że się zgadzamy.', 'Dlaczego tak uważasz?'] },
]
const CONFUSED = [
  'Nie rozumiem.',
  'Coś chciałeś?',
  'Barnaba, pokaż temu klientowi drzwi!',
  'Hmm, w jakim to języku?',
  'Pytania są tendencyjne.',
  'Do mnie mówisz?',
]
const RESET_HOURS = ['0', ...SMALL_RESETS.split(' ')[1]!.split(',')].join(', ')

async function serve(tx: Executor, item: string, playerId: number, from: string): Promise<string> {
  const [guest] = await tx.select({ name: players.name }).from(players).where(eq(players.id, playerId))
  return `Proszę, ${guest?.name ?? from}, oto ${item} od: ${from}.`
}

/** Czy ktoś w tej wypowiedzi woła karczmarza. */
export const callsInnkeeper = (message: string): boolean => /karczmarzu/i.test(message)

/** Odpowiedź karczmarza na zamówienie „Karczmarzu …” albo null, gdy nie ma na co odpowiadać. */
export async function innkeeperAnswer(tx: Executor, message: string, from: string): Promise<string | null> {
  if (!NAME.test(message) || !ORDER.test(message)) return null
  if (!CALL.test(message)) return rng.pick(CONFUSED)
  const text = message.replace(CALL, '')

  const order = /^(.+) dla (\d{1,9})$/i.exec(text)
  if (order) return serve(tx, order[1]!, Number(order[2]), from)
  const round = /^(.+) dla wszystkich!$/i.exec(text)
  if (round) return `Uwaga! ${from} stawia wszystkim ${round[1]}!`
  if (/^jakieś wieści/i.test(text)) return NOTHING_NEW
  if (/^o której.*reset/i.test(text)) return `Resety są codziennie o godzinach: ${RESET_HOURS}.`

  for (const { ask, answers } of SMALL_TALK) {
    const match = ask.exec(text)
    if (!match) continue
    return rng.pick(answers).replace('%1', match[1]!)
  }
  return rng.pick(CONFUSED)
}
