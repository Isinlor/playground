import type { Location } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { insert, LOCATION, legacyRows, legacyRun } from './legacy.ts'
import { modernDb, schema } from './modern.ts'
import type { Extra, Pair } from './scenario.ts'

/** Świat łotrzyków: okoliczności ofiary, pamięć o przestępstwach, ucieczki i wyroki. */

export interface Circumstances {
  immune: boolean
  asleep: boolean
  /** Dni, na które konto jest zablokowane. */
  frozen: number
  /** Poziom zabezpieczeń skrytki w banku. */
  safe: number
  /** Trwający wyrok. */
  sentence: {
    duration: number
    base: number
    bail: number
    escape: boolean
    attempts: number
    at: Location
  } | null
  /** Dotychczasowe ucieczki i to, co pamięta z nich straż. */
  escapes: { attempts: number; successes: number; remembered: number; unserved: number }
}
const ORDINARY: Circumstances = {
  immune: false,
  asleep: false,
  frozen: 0,
  safe: 0,
  sentence: null,
  escapes: { attempts: 0, successes: 0, remembered: 0, unserved: 0 },
}
/** Ustawia to, czego nie obejmuje opis stanu gracza, i zapomina jego dawne przestępstwa. */
export async function arrange({ legacy, modern }: Pair, given: Partial<Circumstances> = {}): Promise<void> {
  const { immune, asleep, frozen, safe, sentence, escapes } = { ...ORDINARY, ...given }
  const { attempts, successes, remembered, unserved } = escapes
  await legacyRun(
    [
      `UPDATE players SET immu='${immune ? 'Y' : 'N'}', rest='${asleep ? 'Y' : 'N'}', \`freeze\`=${frozen} WHERE id=${legacy.id}`,
      `DELETE FROM astral_bank WHERE owner=${legacy.id} AND location='V'`,
      ...(safe ? [insert('astral_bank', { owner: legacy.id, level: safe, location: 'V' })] : []),
      `DELETE FROM jail WHERE prisoner=${legacy.id}`,
      ...(sentence
        ? [
            insert('jail', {
              prisoner: legacy.id,
              verdict: 'próba',
              duration: sentence.duration,
              base: sentence.base,
              cost: sentence.bail,
              escape: Number(sentence.escape),
              attempts: sentence.attempts,
              place: LOCATION[sentence.at],
              data: '2012-01-01',
            }),
          ]
        : []),
      `REPLACE INTO rogue_info (id, profession, attempts, successful, remember, \`left\`)
        VALUES (${legacy.id}, 'warrior', ${attempts}, ${successes}, ${remembered}, ${unserved})`,
      `DELETE FROM rogue_data WHERE id=${legacy.id}`,
    ].join(';'),
  )
  const { players, bankSafes, jailSentences, rogueEscapes, rogueOffences } = schema
  const playerId = modern.id
  await modernDb.update(players).set({ immune, asleep, frozenDays: frozen }).where(eq(players.id, playerId))
  await modernDb.delete(bankSafes).where(eq(bankSafes.playerId, playerId))
  if (safe) await modernDb.insert(bankSafes).values({ playerId, level: safe })
  await modernDb.delete(jailSentences).where(eq(jailSentences.playerId, playerId))
  if (sentence) {
    await modernDb.insert(jailSentences).values({
      playerId,
      verdict: 'próba',
      duration: sentence.duration,
      baseDuration: sentence.base,
      bail: sentence.bail,
      canEscape: sentence.escape,
      escapeAttempts: sentence.attempts,
      arrestedAt: sentence.at,
    })
  }
  await modernDb.delete(rogueEscapes).where(eq(rogueEscapes.playerId, playerId))
  await modernDb
    .insert(rogueEscapes)
    .values({ playerId, attempts, successes, rememberedResets: remembered, unservedResets: unserved })
  await modernDb.delete(rogueOffences).where(eq(rogueOffences.rogueId, playerId))
}

const OFFENCES = {
  player_theft: 'RP',
  stall_theft: 'RM',
  tribe_theft: 'RT',
  player_espionage: 'EP',
  tribe_espionage: 'ET',
  player_assassination: 'AP',
} as const
type Offence = keyof typeof OFFENCES
/** Ofiara pamięta już `times` prób łotrzyka. */
export async function offended(
  rogue: Pair,
  kind: Offence,
  victim: Pair | { legacyId: number; modernId: number },
  times: number,
) {
  const [legacyId, modernId] =
    'legacy' in victim ? [victim.legacy.id, victim.modern.id] : [victim.legacyId, victim.modernId]
  await legacyRun(
    insert('rogue_data', { id: rogue.legacy.id, victim: legacyId, type: OFFENCES[kind], times }),
  )
  await modernDb
    .insert(schema.rogueOffences)
    .values({ rogueId: rogue.modern.id, kind, targetId: modernId, times })
}

/** Wyrok, ucieczki i pamięć ofiar, do pola `extra` scenariusza. */
export async function record({ legacy, modern }: Pair, who = 'łotrzyk'): Promise<Extra> {
  const { jailSentences, rogueEscapes, rogueOffences } = schema
  const describe = (
    sentence: Circumstances['sentence'] | undefined,
    escapes: Circumstances['escapes'] | undefined,
    offences: { kind: string; times: number }[],
  ) => ({
    ...(sentence && {
      [`${who}: wyrok`]: sentence.duration,
      [`${who}: wyrok podstawowy`]: sentence.base,
      [`${who}: kaucja`]: sentence.bail,
      [`${who}: próby w tej odsiadce`]: sentence.attempts,
      [`${who}: miejsce wpadki`]: `${sentence.at}${sentence.escape ? ', może uciec' : ''}`,
    }),
    ...(escapes && {
      [`${who}: ucieczki`]: escapes.attempts,
      [`${who}: udane ucieczki`]: escapes.successes,
      [`${who}: pamięć straży`]: escapes.remembered,
      [`${who}: nieodsiedziane resety`]: escapes.unserved,
    }),
    ...Object.fromEntries(offences.map(({ kind, times }) => [`${who}: pamięć ofiar ${kind}`, times])),
  })
  const [[jail], [info], data] = [
    await legacyRows(`SELECT * FROM jail WHERE prisoner=${legacy.id}`),
    await legacyRows(`SELECT * FROM rogue_info WHERE id=${legacy.id}`),
    await legacyRows<{ type: string; times: number }>(`SELECT * FROM rogue_data WHERE id=${legacy.id}`),
  ]
  const [[sentence], [escapes], offences] = [
    await modernDb.select().from(jailSentences).where(eq(jailSentences.playerId, modern.id)),
    await modernDb.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, modern.id)),
    await modernDb.select().from(rogueOffences).where(eq(rogueOffences.rogueId, modern.id)),
  ]
  const places = Object.entries(LOCATION) as [Location, string][]
  const kinds = Object.entries(OFFENCES)
  return {
    legacy: describe(
      jail && {
        duration: jail.duration as number,
        base: jail.base as number,
        bail: jail.cost as number,
        attempts: jail.attempts as number,
        escape: jail.escape === 1,
        at: places.find(([, name]) => name === jail.place)![0],
      },
      info && {
        attempts: info.attempts as number,
        successes: info.successful as number,
        remembered: info.remember as number,
        unserved: info.left as number,
      },
      data.map(({ type, times }) => ({ kind: kinds.find(([, code]) => code === type)![0], times })),
    ),
    modern: describe(
      sentence && {
        duration: sentence.duration,
        base: sentence.baseDuration,
        bail: sentence.bail,
        attempts: sentence.escapeAttempts,
        escape: sentence.canEscape,
        at: sentence.arrestedAt,
      },
      escapes && {
        attempts: escapes.attempts,
        successes: escapes.successes,
        remembered: escapes.rememberedResets,
        unserved: escapes.unservedResets,
      },
      offences,
    ),
  }
}
