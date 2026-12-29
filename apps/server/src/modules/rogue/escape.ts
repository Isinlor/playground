import { phpRound } from '@orodlin/shared'
import { eq, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import { jailSentences, type Player } from '../../core/schema.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { releaseFromJail } from '../../core/world.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { type CrimeStats, crimeStats, eclipseFactor } from './common.ts'
import { rogueEscapes } from './schema.ts'

/** Ucieczki z lochów i pamięć strażników o zbiegach. */

/** Tyle razy można próbować ucieczki w czasie jednej odsiadki. */
export const MAX_ESCAPE_ATTEMPTS = 2
const MAX_CHANCE = 50
/** Poziom i zła sława zbiega liczą się przeciw niemu potrójnie. */
const VIGILANCE = 3
/** Przez tyle resetów po udanej ucieczce każdy nowy wyrok jest dłuższy o czas, którego zbieg nie odsiedział. */
const REMEMBERED_RESETS = 10
const BAIL_AFTER_FAILURE = 2

export const escapeEnergy = (level: number): number => level / 5

/** Szansa ucieczki w procentach. Strażnicy pilniej strzegą tych, którzy próbują często, a rzadko im się udaje. */
export function escapeChance(
  rogue: { stats: CrimeStats; level: number; robbery: number; espionage: number },
  record: { attempts: number; successes: number },
  eclipse = 1,
): number {
  const { stats, level, robbery, espionage } = rogue
  const talent = (stats.agility + stats.speed + stats.intelligence) / 5 + (robbery + espionage) / 3
  const vigilance = VIGILANCE * (level + record.attempts / Math.max(1, record.successes))
  return Math.max(0, phpRound(phpRound(Math.min(talent - vigilance, MAX_CHANCE)) * eclipse))
}

export async function escapeOdds(tx: Executor, player: Player): Promise<number> {
  const [record] = await tx.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, player.id))
  const { level, robbery, espionage } = player
  return escapeChance(
    { stats: await crimeStats(tx, player), level, robbery, espionage },
    record ?? { attempts: 0, successes: 0 },
    await eclipseFactor(tx),
  )
}

const countAttempt = (tx: Tx, playerId: number, successful: boolean, unservedResets: number) => {
  const memory = successful ? { rememberedResets: REMEMBERED_RESETS, unservedResets } : {}
  return tx
    .insert(rogueEscapes)
    .values({ playerId, attempts: 1, successes: successful ? 1 : 0, ...memory })
    .onConflictDoUpdate({
      target: rogueEscapes.playerId,
      set: {
        attempts: sql`${rogueEscapes.attempts} + 1`,
        successes: sql`${rogueEscapes.successes} + excluded.successes`,
        ...memory,
      },
    })
}

/** Próba ucieczki: wolność albo pałką po głowie, dwa razy wyższa kaucja i co najmniej podwojony wyrok. */
export async function escapeFromJail(actor: Actor): Promise<ActionResult> {
  const { tx, id, row } = actor
  const [found] = await tx.select().from(jailSentences).where(eq(jailSentences.playerId, id))
  const sentence = must(found, 'Nie ma takiego więźnia!')
  if (row.class !== 'rogue' || !sentence.canEscape || sentence.escapeAttempts >= MAX_ESCAPE_ATTEMPTS) {
    fail('Znajdujesz się pod czujną obserwacją, nie możesz uciec z lochów!')
  }
  actor.requireAlive(
    'Twoje zwłoki leżą w kącie ciemnej, zimnej i wilgotnej celi. Za nic w świecie nie wstaną i ruszą do ucieczki!',
  )
  const chance = await escapeOdds(tx, row)
  await actor.spendEnergy(
    escapeEnergy(row.level),
    'Dostałeś porządny łomot i nie masz siły, by wstać, a co dopiero uciec!',
  )
  const escaped = rng.int(1, 100) <= chance
  await countAttempt(tx, id, escaped, sentence.duration)
  if (escaped) {
    // Zbieg z gór nie trafia do pobliskiego Agarakaru, tylko do stolicy.
    await releaseFromJail(tx, actor, sentence.arrestedAt === 'ardulith' ? 'ardulith' : 'altara')
    return done(
      'Po wielu godzinach planowania, podczas chwili nieuwagi strażników, udało Ci się uciec z lochów!',
      { goto: '/miasto' },
    )
  }
  await tx
    .update(jailSentences)
    .set({
      bail: sentence.bail * BAIL_AFTER_FAILURE,
      duration: sentence.duration + Math.max(sentence.duration, sentence.baseDuration),
      escapeAttempts: sentence.escapeAttempts + 1,
    })
    .where(eq(jailSentences.playerId, id))
  await actor.update({ hp: 0 })
  return done(
    `${actor.gendered('Postanowiłeś', 'Postanowiłaś')} uciec z lochów. ` +
      `${actor.gendered('Zabrałeś', 'Zabrałaś')} się do otwierania zamka, kiedy jeden ze strażników przyuważył ` +
      `Twoje działanie. ${actor.gendered('Dostałeś', 'Dostałaś')} pałką po głowie i ` +
      `${actor.gendered('straciłeś', 'straciłaś')} przytomność!`,
    { tone: 'danger' },
  )
}

/** Wykupiony więzień ma czyste konto: straż zapomina o jego ostatniej ucieczce. */
export async function forgetEscape(tx: Tx, playerId: number): Promise<void> {
  await tx
    .update(rogueEscapes)
    .set({ rememberedResets: 0, unservedResets: 0 })
    .where(eq(rogueEscapes.playerId, playerId))
}
