import { formatNumber, playerTag, rules, TOWNS } from '@orodlin/shared'
import { asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { lockPlayer } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { jailSentences, type Player } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { releaseFromJail } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { RESETS_PER_DAY, resetAfter } from '../../scheduler.ts'
import {
  chanceLabel,
  escapeEnergy,
  escapeFromJail,
  escapeOdds,
  forgetEscape,
  MAX_ESCAPE_ATTEMPTS,
} from '../rogue/service.ts'

/** Wykupienie samego siebie jest droższe o jedną czwartą. */
const OWN_BAIL = 1.25
/** Wykupiony więzień wychodzi z celi z taką częścią zdrowia, choćby wcześniej miał go więcej. */
const HEALTH_ON_RELEASE = 1 / 4

const atTheGate = { at: [...TOWNS, 'jail'] } as const
type Sentence = typeof jailSentences.$inferSelect

const bailFor = (sentence: Sentence, payerId: number): number =>
  sentence.playerId === payerId ? Math.ceil(sentence.bail * OWN_BAIL) : sentence.bail
const daysOf = (resets: number): number => Math.ceil(resets / RESETS_PER_DAY)

async function escapePlan(tx: Executor, me: Player, sentence: Sentence) {
  const attemptsLeft = MAX_ESCAPE_ATTEMPTS - sentence.escapeAttempts
  if (me.class !== 'rogue' || !sentence.canEscape || attemptsLeft <= 0) return null
  return { attemptsLeft, energy: escapeEnergy(me.level), chance: chanceLabel(await escapeOdds(tx, me)) }
}

export const jailRouter = router({
  overview: page.meta(atTheGate).query(async ({ ctx: { db, me } }) => {
    const sentences = await db.select().from(jailSentences).orderBy(asc(jailSentences.createdAt))
    const refs = await playerRefs(
      db,
      sentences.map(({ playerId }) => playerId),
    )
    const mine = sentences.find(({ playerId }) => playerId === me.id)
    return {
      myId: me.id,
      prisoners: sentences.map((sentence) => ({
        player: refs.get(sentence.playerId)!,
        verdict: sentence.verdict,
        since: sentence.createdAt,
        resets: sentence.duration,
        days: daysOf(sentence.duration),
        bail: sentence.bail,
      })),
      mine: mine
        ? {
            verdict: mine.verdict,
            since: mine.createdAt,
            resets: mine.duration,
            days: daysOf(mine.duration),
            releaseAt: resetAfter(mine.duration),
            bail: mine.bail,
            /** Za siebie zapłaci tylko ten, kogo wtrącono za przestępstwa łotrzyka. */
            ownBail: mine.canEscape ? bailFor(mine, me.id) : null,
            escape: await escapePlan(db, me, mine),
          }
        : null,
    }
  }),

  payBail: action
    .meta({ ...atTheGate, locks: 'playerId' })
    .input(z.object({ playerId: rules.id }))
    .mutation(async ({ ctx: { actor, tx }, input: { playerId } }) => {
      const [found] = await tx.select().from(jailSentences).where(eq(jailSentences.playerId, playerId))
      const sentence = must(found, 'Nie ma takiego więźnia!')
      const own = playerId === actor.id
      if (own && !sentence.canEscape) fail('Nie możesz wpłacić sam za siebie kaucji!')
      const price = bailFor(sentence, actor.id)
      await actor.pay(
        price,
        own
          ? 'Nie masz tylu sztuk złota przy sobie (wykupienie samego siebie jest droższe o 25%)!'
          : 'Nie masz tylu sztuk złota przy sobie!',
      )
      const prisoner = own ? actor : await lockPlayer(tx, playerId)
      if (sentence.canEscape) await forgetEscape(tx, playerId)
      await prisoner.update({ hp: Math.round(prisoner.row.maxHp * HEALTH_ON_RELEASE) })
      await releaseFromJail(tx, prisoner)
      const paid = `${actor.gendered('Zapłaciłeś', 'Zapłaciłaś')} ${formatNumber(price)} sztuk złota kaucji`
      // Dziennik zapisuje wpłatę zawsze, także gdy więzień wykupił się sam.
      await prisoner.log(
        `Gracz ${playerTag(actor)} ${actor.gendered('wpłacił', 'wpłaciła')} za Ciebie kaucję w lochach.`,
        'jail',
      )
      if (own)
        return done(`${paid} i ${actor.gendered('odzyskałeś', 'odzyskałaś')} wolność.`, { goto: '/miasto' })
      return done(`${paid} za gracza ${playerTag(prisoner)}.`)
    }),

  escape: action.meta({ at: 'jail' }).mutation(({ ctx }) => escapeFromJail(ctx.actor)),
})
