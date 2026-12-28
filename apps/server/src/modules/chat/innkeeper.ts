import type { WorldEvent } from '@orodlin/shared'
import { eq, gt } from 'drizzle-orm'
import { rng } from '../../core/rng.ts'
import { players, worldEvents } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { SMALL_RESETS } from '../../scheduler.ts'

export const INNKEEPER = 'Karczmarz'
const CALL = /^karczmarzu[\s,:!.]+/i

/** Co szepczą w tawernie, gdy w krainie coś się dzieje. */
const RUMOURS: Record<WorldEvent, string> = {
  fire_in_forest: 'Podobno w lesie szaleje pożar, drwale wracają z pustymi rękami.',
  trees_on_ground: 'Wichura powaliła mnóstwo drzew, drwale nie nadążają ze zwożeniem.',
  cave_in: 'W kopalni zawalił się chodnik, górnicy kopią na pół gwizdka.',
  rich_mine: 'Górnicy natrafili na bogatą żyłę i stawiają kolejki.',
  antimagic_field: 'Magowie klną na jakieś pole antymagiczne.',
  magic_breakthrough: 'Magowie szepczą o przesileniu, ich czary mają teraz podwójną moc.',
  high_crime: 'Pilnuj sakiewki, straż mówi o fali kradzieży.',
  eclipse: 'Zaćmienie. Złodziejom w to graj.',
  rusty_weapons: 'Od tej wilgoci rdzewieje broń, lepiej ją naoliw.',
  blood_frenzy: 'Wojownicy wpadli w bitewny szał, nie zaczepiaj ich.',
}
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
/** „Co sądzisz o mnie?” pyta o rozmówcę, a „jesteś ze mną” o karczmarza. */
const REFLECTIONS: Record<string, string> = { mnie: 'Ciebie', ciebie: 'mnie', tobie: 'mnie', mną: 'Tobą' }

const RESET_HOURS = ['0', ...SMALL_RESETS.split(' ')[1]!.split(',')].join(', ')

async function news(tx: Executor): Promise<string> {
  const active = await tx.select().from(worldEvents).where(gt(worldEvents.mainResets, 0))
  return active.length ? `Oczywiście! ${RUMOURS[rng.pick(active).name]}` : NOTHING_NEW
}

async function serve(tx: Executor, item: string, playerId: number, from: string): Promise<string> {
  const [guest] = await tx.select({ name: players.name }).from(players).where(eq(players.id, playerId))
  return `Proszę, ${guest?.name ?? from}, oto ${item} od: ${from}.`
}

/** Odpowiedź karczmarza na zaczepkę „Karczmarzu, …” albo null, gdy nikt do niego nie mówi. */
export async function innkeeperAnswer(tx: Executor, message: string, from: string): Promise<string | null> {
  if (!CALL.test(message)) return null
  const text = message.replace(CALL, '').trim()

  const order = /^(.+) dla (\d{1,9})$/i.exec(text)
  if (order) return serve(tx, order[1]!, Number(order[2]), from)
  const round = /^(.+) dla wszystkich!?$/i.exec(text)
  if (round) return `Uwaga! ${from} stawia wszystkim ${round[1]}!`
  if (/^jakieś wieści/i.test(text)) return news(tx)
  if (/^o której.*reset/i.test(text)) return `Resety są codziennie o godzinach: ${RESET_HOURS}.`

  for (const { ask, answers } of SMALL_TALK) {
    const match = ask.exec(text)
    if (!match) continue
    const rest = match[1]!.replace(/[?!.]+$/, '')
    return rng.pick(answers).replace('%1', REFLECTIONS[rest.toLowerCase()] ?? rest)
  }
  return rng.pick(CONFUSED)
}
