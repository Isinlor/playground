import { escapeBBCode, formatNumber, playerTag, plural, rules } from '@orodlin/shared'
import { asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { jailSentences, players } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import { imprison, releaseFromJail } from '../../core/world.ts'
import {
  banFromChat,
  CHAT_ROOMS,
  chatArchive,
  chatBanList,
  clearChat,
  unbanFromChat,
} from '../chat/service.ts'
import { banFromMail, isMailBanned, mailBannedPlayers, unbanFromMail } from '../mail/service.ts'
import { record, staffAction, staffPage, subordinate } from './access.ts'

/** Wyroki i zakazy władze podają w dniach, a gra odlicza je w resetach. */
const JAIL_RESETS_PER_DAY = 10
const CHAT_RESETS_PER_DAY = 9
const MAX_DAYS = 1000

const RULERS = ['adminStuff', 'princeStuff'] as const
const BOUNCERS = [...RULERS, 'innkeeperStuff'] as const

const days = rules.amount.max(MAX_DAYS, `Najwyżej ${MAX_DAYS} dni`)
const reason = rules.text(250, 'Przyczyna')
const byPlayer = z.object({ playerId: rules.id })
const dayCount = (count: number) => `${formatNumber(count)} ${plural(count, 'dzień', 'dni', 'dni')}`

export const disciplineRouter = router({
  // --- lochy ---------------------------------------------------------------------------
  prisoners: staffPage(RULERS).query(async ({ ctx }) => {
    const rows = await ctx.db.select().from(jailSentences).orderBy(asc(jailSentences.duration))
    const refs = await playerRefs(
      ctx.db,
      rows.map((row) => row.playerId),
    )
    return rows.map(({ playerId, verdict, duration, bail }) => ({
      player: refs.get(playerId)!,
      verdict,
      duration,
      bail,
    }))
  }),

  imprison: staffAction(RULERS, 'playerId')
    .input(byPlayer.extend({ days, bail: rules.amount.or(z.literal(0)), reason }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const prisoner = await subordinate(ctx, input.playerId)
      const [current] = await tx
        .select({ verdict: jailSentences.verdict })
        .from(jailSentences)
        .where(eq(jailSentences.playerId, prisoner.id))
      const verdict = escapeBBCode(input.reason)
      await imprison(tx, prisoner, {
        verdict: current ? `${current.verdict}; ${verdict}` : verdict,
        duration: input.days * JAIL_RESETS_PER_DAY,
        bail: input.bail,
      })
      const sentence = `${dayCount(input.days)} za: ${verdict}`
      const bail = `kaucją: ${formatNumber(input.bail)}`
      await prisoner.log(
        `${prisoner.gendered('Zostałeś wtrącony', 'Zostałaś wtrącona')} do więzienia na ${sentence}. ` +
          `Możesz wyjść z więzienia za ${bail}. Do więzienia ${actor.gendered('wtrącił', 'wtrąciła')} Cię ${playerTag(actor)}.`,
        'jail',
      )
      await record(ctx, `Lochy na ${sentence}, z ${bail}.`, prisoner.id)
      return done(
        `Gracz o ID ${prisoner.id} został wtrącony do więzienia na ${sentence}. Może wyjść z więzienia za ${bail}.`,
      )
    }),

  release: staffAction('adminStuff', 'playerId')
    .input(byPlayer)
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const prisoner = await subordinate(ctx, input.playerId)
      if (prisoner.row.location !== 'jail') fail('Ten gracz nie siedzi w lochach.')
      await releaseFromJail(tx, prisoner, 'altara')
      await prisoner.log(
        `${playerTag(actor)} ${actor.gendered('uwolnił', 'uwolniła')} Cię z więzienia.`,
        'jail',
      )
      await record(ctx, 'Uwolnienie z lochów.', prisoner.id)
      return done(
        `${actor.gendered('Uwolniłeś', 'Uwolniłaś')} z więzienia gracza o ID: ${formatNumber(prisoner.id)}.`,
      )
    }),

  // --- grzywny -------------------------------------------------------------------------
  /** Grzywna może wpędzić gracza w długi: tylko ona obniża stan sakiewki poniżej zera. */
  fine: staffAction(RULERS, 'playerId')
    .input(
      byPlayer
        .extend({ amount: rules.amount, reason, injuredId: rules.id })
        .refine((fine) => fine.injuredId !== fine.playerId, {
          path: ['injuredId'],
          error: 'Poszkodowany i ukarany to ta sama osoba',
        }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const convict = await subordinate(ctx, input.playerId)
      const [injured] = await tx
        .select({ id: players.id })
        .from(players)
        .where(eq(players.id, input.injuredId))
      must(injured, 'Nie ma takiego poszkodowanego.')
      const guilt = escapeBBCode(input.reason)
      const judge = `Karę ${actor.gendered('wymierzył', 'wymierzyła')}: ${playerTag(actor)}.`
      await convict.update({ gold: convict.row.gold - input.amount })
      await convict.log(
        `${convict.gendered('Zostałeś ukarany', 'Zostałaś ukarana')} za: ${guilt} kwotą ${formatNumber(input.amount)} sztuk złota. ${judge}`,
        'staff',
      )
      const punished = convict.gendered('został ukarany', 'została ukarana')
      await addLog(
        tx,
        input.injuredId,
        `Gracz ${playerTag(convict)} ${punished} za: ${guilt}. ${judge}`,
        'staff',
      )
      await record(ctx, `Grzywna ${formatNumber(input.amount)} sztuk złota za: ${guilt}.`, convict.id)
      return done(`${formatNumber(input.amount)} sztuk złota zostało zabranych ID: ${convict.id}.`)
    }),

  // --- poczta --------------------------------------------------------------------------
  mailBans: staffPage(RULERS).query(async ({ ctx }) => [
    ...(await playerRefs(ctx.db, await mailBannedPlayers(ctx.db))).values(),
  ]),

  banFromMail: staffAction(RULERS, 'playerId')
    .input(byPlayer)
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const player = await subordinate(ctx, input.playerId)
      if (await isMailBanned(tx, player.id)) fail('Ten gracz już nie może wysyłać wiadomości.')
      await banFromMail(tx, player.id)
      await player.log(
        `${playerTag(actor)} ${actor.gendered('zablokował', 'zablokowała')} Ci możliwość wysyłania wiadomości.`,
        'staff',
      )
      await record(ctx, 'Zakaz wysyłania wiadomości.', player.id)
      return done(
        `${actor.gendered('Zablokowałeś', 'Zablokowałaś')} wysyłanie wiadomości na poczcie przez gracza ${player.name}.`,
      )
    }),

  unbanFromMail: staffAction(RULERS, 'playerId')
    .input(byPlayer)
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const player = await subordinate(ctx, input.playerId)
      if (!(await unbanFromMail(tx, player.id))) fail('Ten gracz może wysyłać wiadomości.')
      await player.log(
        `${playerTag(actor)} ${actor.gendered('odblokował', 'odblokowała')} Ci możliwość wysyłania wiadomości.`,
        'staff',
      )
      await record(ctx, 'Zniesienie zakazu wysyłania wiadomości.', player.id)
      return done(
        `${actor.gendered('Odblokowałeś', 'Odblokowałaś')} wysyłanie wiadomości na poczcie przez gracza ${player.name}.`,
      )
    }),

  // --- karczma -------------------------------------------------------------------------
  chatBans: staffPage(BOUNCERS).query(({ ctx }) => chatBanList(ctx.db)),

  banFromChat: staffAction(BOUNCERS, 'playerId')
    .input(byPlayer.extend({ days, reason }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const player = await subordinate(ctx, input.playerId)
      if (player === actor) fail('Nie możesz wyrzucić samego siebie.')
      const guilt = escapeBBCode(input.reason)
      await banFromChat(tx, {
        playerId: player.id,
        room: null,
        resets: input.days * CHAT_RESETS_PER_DAY,
        reason: guilt,
        byId: actor.id,
      })
      await record(ctx, `Zakaz wstępu do karczmy na ${dayCount(input.days)} za: ${guilt}.`, player.id)
      return done(
        `${actor.gendered('Zablokowałeś', 'Zablokowałaś')} wysyłanie wiadomości na czacie przez gracza ${player.name}.`,
      )
    }),

  /** Zdejmuje wszystkie zakazy gracza, także te nałożone w pojedynczej izbie. */
  unbanFromChat: staffAction(BOUNCERS, 'playerId')
    .input(byPlayer)
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const player = await subordinate(ctx, input.playerId)
      if (!(await unbanFromChat(tx, player.id, actor.id))) fail('Ten gracz nie ma zakazu wstępu do karczmy.')
      await record(ctx, 'Zniesienie zakazu wstępu do karczmy.', player.id)
      return done(
        `${actor.gendered('Odblokowałeś', 'Odblokowałaś')} wysyłanie wiadomości na czacie przez gracza ${player.name}.`,
      )
    }),

  /** Rozmowy w izbach klanów należą do klanów, więc sprzątanie karczmy ich nie dotyka. */
  clearTavern: staffAction(RULERS).mutation(async ({ ctx }) => {
    for (const room of CHAT_ROOMS) await clearChat(ctx.tx, room)
    await record(ctx, 'Wyczyszczenie karczmy.')
    return done(`${ctx.actor.gendered('Wyczyściłeś', 'Wyczyściłaś')} karczmę.`)
  }),

  tavernArchive: staffPage('innkeeperStuff')
    .input(z.object({ room: z.enum(CHAT_ROOMS), page: z.number().int().positive() }))
    .query(({ ctx, input }) => chatArchive(ctx.db, input.room, input.page)),
})
