import {
  escapeBBCode,
  playerTag,
  rules,
  TRIBE_GRANT_LEVELS,
  TRIBE_LOGO,
  TRIBE_PERMISSION_KEYS,
  TRIBE_PERMISSIONS,
  TRIBE_TAG_LENGTH,
  type TribeGrants,
  type TribePermission,
} from '@orodlin/shared'
import { and, asc, count, eq } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { fail, forbid } from '../../core/errors.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { tribeMembers, tribeRanks, tribes } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import { removeImage } from '../../core/uploads.ts'
import { blockingMailFrom, isMailBanned, sendMail } from '../mail/service.ts'
import { permittedAction, permittedPage } from './access.ts'
import { lockTribeNames, requireFreeTag, tribeTag } from './directory.ts'
import { ownRank } from './members.ts'
import { activeMemberIds, notifyTribe } from './service.ts'

const permission = z.enum(TRIBE_PERMISSION_KEYS as [TribePermission, ...TribePermission[]])

export const ranksRouter = router({
  list: permittedPage('rankManage').query(async ({ ctx }) =>
    ctx.db
      .select({
        id: tribeRanks.id,
        name: tribeRanks.name,
        tagSuffix: tribeRanks.tagSuffix,
        permissions: tribeRanks.permissions,
        members: count(tribeMembers.playerId),
      })
      .from(tribeRanks)
      .leftJoin(tribeMembers, eq(tribeMembers.rankId, tribeRanks.id))
      .where(eq(tribeRanks.tribeId, ctx.membership.tribeId))
      .groupBy(tribeRanks.id)
      .orderBy(asc(tribeRanks.id)),
  ),

  add: permittedAction('rankManage')
    .input(
      z.object({
        name: rules.text(50, 'Nazwa rangi'),
        tagSuffix: z.string().trim().max(TRIBE_TAG_LENGTH, 'Tag zamykający jest zbyt długi'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      await ctx.tx.insert(tribeRanks).values({ ...input, tribeId: ctx.membership.tribeId })
      return done(`Dodano nową rangę: ${escapeBBCode(input.name)}.`)
    }),

  remove: permittedAction('rankManage')
    .input(z.object({ rankId: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const rank = await ownRank(ctx.tx, ctx.membership.tribeId, input.rankId)
      await ctx.tx.delete(tribeRanks).where(eq(tribeRanks.id, rank.id))
      return done('Ranga została usunięta.')
    }),

  setGrant: permittedAction('rankManage')
    .input(z.object({ rankId: rules.id, permission, level: z.enum(TRIBE_GRANT_LEVELS).nullable() }))
    .mutation(async ({ ctx, input }) => {
      const rank = await ownRank(ctx.tx, ctx.membership.tribeId, input.rankId)
      const permissions: TribeGrants = { ...rank.permissions }
      if (input.level) permissions[input.permission] = input.level
      else delete permissions[input.permission]
      await ctx.tx.update(tribeRanks).set({ permissions }).where(eq(tribeRanks.id, rank.id))
      return done(
        `Zmieniłeś uprawnienie rangi ${escapeBBCode(rank.name)}: ${TRIBE_PERMISSIONS[input.permission]}.`,
      )
    }),
})

const webAddress = z.url({ protocol: /^https?$/, hostname: z.regexes.domain })
const website = z
  .string()
  .trim()
  .max(200)
  .refine((value) => !value || webAddress.safeParse(value).success, 'Podaj prawidłowy adres strony WWW')

export const profileRouter = router({
  form: permittedPage('profileEdit').query(({ ctx }) => {
    const { id, name, tag, logo, website, publicMessage, privateMessage } = ctx.membership.tribe
    return { id, name, tag, logo, website, publicMessage, privateMessage, limits: TRIBE_LOGO }
  }),

  save: permittedAction('profileEdit')
    .input(
      z.object({
        tag: tribeTag,
        website,
        publicMessage: z.string().trim().max(10_000),
        privateMessage: z.string().trim().max(10_000),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      await lockTribeNames(tx)
      await requireFreeTag(tx, input.tag, membership.tribeId)
      await tx
        .update(tribes)
        .set({
          ...input,
          publicMessage: await censor(tx, input.publicMessage),
          privateMessage: await censor(tx, input.privateMessage),
        })
        .where(eq(tribes.id, membership.tribeId))
      await notifyTribe(
        tx,
        membership.tribeId,
        'profileEdit',
        `Gracz ${playerTag(actor)} zmienił profil klanowy.`,
      )
      return done('Dane zapisane pomyślnie.')
    }),

  removeLogo: permittedAction('profileEdit').mutation(async ({ ctx }) => {
    const { actor, tx, membership } = ctx
    if (!membership.tribe.logo) fail('Klan nie ma herbu.')
    await tx.update(tribes).set({ logo: null }).where(eq(tribes.id, membership.tribeId))
    await removeImage(membership.tribe.logo)
    await notifyTribe(tx, membership.tribeId, 'profileEdit', `Gracz ${playerTag(actor)} usunął herb klanu.`)
    return done('Usunąłeś herb klanu.')
  }),
})

const mayMail = permittedPage('mailSend')

export const mailingRouter = router({
  /** Rangi i klanowicze, do których można napisać. */
  recipients: mayMail.query(async ({ ctx }) => {
    const { tribeId } = ctx.membership
    const memberIds = await activeMemberIds(ctx.db, tribeId)
    const refs = await playerRefs(ctx.db, memberIds)
    return {
      ranks: await ctx.db
        .select({ id: tribeRanks.id, name: tribeRanks.name })
        .from(tribeRanks)
        .where(eq(tribeRanks.tribeId, tribeId))
        .orderBy(asc(tribeRanks.id)),
      players: memberIds.filter((id) => id !== ctx.me.id).map((id) => refs.get(id)!),
    }
  }),

  send: permittedAction('mailSend')
    .input(
      z.object({
        title: rules.text(60, 'Tytuł wiadomości'),
        body: rules.text(10_000, 'Treść wiadomości'),
        rankIds: z.array(rules.id).max(200),
        playerIds: z.array(rules.id).max(1000),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      if (await isMailBanned(tx, actor.id)) forbid('Władze zabroniły Ci wysyłania wiadomości.')
      const chosen = await tx
        .select({ playerId: tribeMembers.playerId, rankId: tribeMembers.rankId })
        .from(tribeMembers)
        .where(and(eq(tribeMembers.tribeId, membership.tribeId), eq(tribeMembers.active, true)))
        .orderBy(asc(tribeMembers.playerId))
      const recipients = chosen
        .filter(
          ({ playerId, rankId }) =>
            input.playerIds.includes(playerId) || (rankId !== null && input.rankIds.includes(rankId)),
        )
        .map(({ playerId }) => playerId)
        .filter((playerId) => playerId !== actor.id)
      if (!recipients.length) fail('Wybierz przynajmniej jednego adresata.')
      const refs = await playerRefs(tx, recipients)
      const blocking = await blockingMailFrom(tx, actor.id, recipients)
      const reached = recipients.filter((id) => !blocking.has(id))
      await sendMail(tx, { from: actor.id, to: reached, subject: `KLAN: ${input.title}`, body: input.body })
      const report = recipients.map((id) => ({ player: refs.get(id)!, delivered: !blocking.has(id) }))
      const sent = reached.length
      return done(`Wysłane wiadomości: ${sent} z ${report.length}.`, {
        tone: sent ? ('success' as const) : ('danger' as const),
        report,
      })
    }),
})
