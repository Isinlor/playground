import { escapeBBCode, playerTag, plural, rules } from '@orodlin/shared'
import { and, asc, count, desc, eq, sql } from 'drizzle-orm'
import { z } from 'zod'
import { playerTopic, publish } from '../../core/bus.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { players, tribeMembers } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { buildingAction, buildingPage } from './access.ts'
import { tribeChatBans, tribeChatMessages, tribeChatPresence } from './schema.ts'
import { tribeHasPermission } from './service.ts'

const SHOWN_MESSAGES = 30
/** Kto milczy dłużej, ten wyszedł z karczmy. */
const PRESENCE_SECONDS = 30
const BOUNCER = 'Barnaba'
const CLEANER = 'Zocha'

const resets = (total: number) => `${total} ${plural(total, 'reset', 'resety', 'resetów')}`

async function banOf(tx: Executor, tribeId: number, playerId: number) {
  const [ban] = await tx
    .select()
    .from(tribeChatBans)
    .where(and(eq(tribeChatBans.tribeId, tribeId), eq(tribeChatBans.playerId, playerId)))
  return ban ?? null
}
const presentIn = (tx: Executor, tribeId: number) =>
  tx
    .select({ id: tribeChatPresence.playerId })
    .from(tribeChatPresence)
    .innerJoin(players, eq(players.id, tribeChatPresence.playerId))
    .where(
      and(
        eq(tribeChatPresence.tribeId, tribeId),
        sql`${tribeChatPresence.seenAt} > now() - make_interval(secs => ${PRESENCE_SECONDS})`,
      ),
    )
    .orderBy(asc(players.name))

/** Odświeża karczmę u wszystkich, którzy w niej siedzą. */
async function refreshRoom(tx: Tx, tribeId: number): Promise<void> {
  for (const { id } of await presentIn(tx, tribeId)) await publish(tx, playerTopic(id), 'tribes')
}
async function say(tx: Tx, tribeId: number, who: { authorId: number } | { speaker: string }, body: string) {
  await tx.insert(tribeChatMessages).values({ tribeId, body, ...who })
  await refreshRoom(tx, tribeId)
}

const tavernAction = buildingAction('tribechat')
/** Dawne polecenia `!ban`, `!unban`, `!clear` i `!bot`. */
const innkeeper = tavernAction.use(({ ctx, next }) => {
  ctx.membership.require('chatManage')
  return next()
})

/** Karczma klanowa: rozmowy na żywo. */
export const tavernRouter = router({
  room: buildingPage('tribechat').query(async ({ ctx }) => {
    const { db, me, membership } = ctx
    const { tribeId } = membership
    const canManage = membership.can('chatManage')
    const messages = await db
      .select()
      .from(tribeChatMessages)
      .where(eq(tribeChatMessages.tribeId, tribeId))
      .orderBy(desc(tribeChatMessages.id))
      .limit(SHOWN_MESSAGES)
    const [all] = await db
      .select({ total: count() })
      .from(tribeChatMessages)
      .where(eq(tribeChatMessages.tribeId, tribeId))
    const bans = canManage
      ? await db.select().from(tribeChatBans).where(eq(tribeChatBans.tribeId, tribeId))
      : []
    const present = (await presentIn(db, tribeId)).map(({ id }) => id)
    const refs = await playerRefs(db, [
      ...messages.map((message) => message.authorId),
      ...bans.map((ban) => ban.playerId),
      ...present,
    ])
    const mine = canManage ? null : await banOf(db, tribeId, me.id)
    return {
      canManage,
      ban: mine && { resetsLeft: mine.resetsLeft, reason: mine.reason },
      total: all!.total,
      present: present.map((id) => refs.get(id)!),
      messages: messages.reverse().map(({ id, body, createdAt, authorId, speaker }) => ({
        id,
        body,
        createdAt,
        speaker,
        author: authorId === null ? null : refs.get(authorId)!,
      })),
      bans: bans.map(({ playerId, resetsLeft, reason }) => ({
        player: refs.get(playerId)!,
        resetsLeft,
        reason,
      })),
    }
  }),

  /** Znak życia wysyłany przez otwartą stronę karczmy. */
  sitDown: tavernAction.mutation(async ({ ctx }) => {
    const { actor, tx, membership } = ctx
    const { tribeId } = membership
    if (!membership.can('chatManage') && (await banOf(tx, tribeId, actor.id))) return done('')
    const wasHere = (await presentIn(tx, tribeId)).some(({ id }) => id === actor.id)
    await tx
      .insert(tribeChatPresence)
      .values({ playerId: actor.id, tribeId })
      .onConflictDoUpdate({
        target: tribeChatPresence.playerId,
        set: { tribeId, seenAt: sql`now()` },
      })
    if (!wasHere) await refreshRoom(tx, tribeId)
    return done('')
  }),

  say: tavernAction
    .input(z.object({ text: rules.text(500, 'Wiadomość') }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const { tribeId } = membership
      const ban = membership.can('chatManage') ? null : await banOf(tx, tribeId, actor.id)
      if (ban) {
        fail(`Nie możesz pisać w karczmie, ponieważ zostałeś z niej wyrzucony na ${resets(ban.resetsLeft)}.`)
      }
      await say(tx, tribeId, { authorId: actor.id }, input.text)
      return done('')
    }),

  announce: innkeeper
    .input(z.object({ speaker: rules.text(30, 'Kto mówi'), text: rules.text(500, 'Wiadomość') }))
    .mutation(async ({ ctx, input }) => {
      await say(ctx.tx, ctx.membership.tribeId, { speaker: input.speaker }, input.text)
      return done('')
    }),

  clear: innkeeper.mutation(async ({ ctx }) => {
    const { tribeId } = ctx.membership
    await ctx.tx.delete(tribeChatMessages).where(eq(tribeChatMessages.tribeId, tribeId))
    await say(ctx.tx, tribeId, { speaker: CLEANER }, 'Karczma wymieciona, nie bałaganić mi tu!')
    return done('Karczma została posprzątana.')
  }),

  ban: innkeeper
    .input(
      z.object({
        playerId: rules.id,
        resets: rules.amount.max(1000, 'Nie można wyrzucić gracza na tak długo'),
        reason: rules.text(200, 'Powód'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const { tribeId } = membership
      const [found] = await tx
        .select({ id: players.id, name: players.name })
        .from(tribeMembers)
        .innerJoin(players, eq(players.id, tribeMembers.playerId))
        .where(
          and(
            eq(tribeMembers.playerId, input.playerId),
            eq(tribeMembers.tribeId, tribeId),
            eq(tribeMembers.active, true),
          ),
        )
      const player = must(found, 'Ten gracz nie jest w twoim klanie!')
      if (await tribeHasPermission(tx, player.id, 'chatManage')) {
        fail('Nie możesz wyrzucić z karczmy kogoś, kto jej pilnuje.')
      }
      const values = { reason: input.reason, resetsLeft: input.resets, bannedById: actor.id }
      await tx
        .insert(tribeChatBans)
        .values({ tribeId, playerId: player.id, ...values })
        .onConflictDoUpdate({ target: [tribeChatBans.tribeId, tribeChatBans.playerId], set: values })
      const reason = escapeBBCode(input.reason)
      await say(
        tx,
        tribeId,
        { speaker: BOUNCER },
        `Gracz ${playerTag(player)} został wyrzucony z karczmy z powodu: ${reason}`,
      )
      await tx.delete(tribeChatPresence).where(eq(tribeChatPresence.playerId, player.id))
      await addLog(
        tx,
        player.id,
        `Masz zakaz wchodzenia do karczmy klanowej na ${resets(input.resets)} z przyczyny: ${reason}. Zablokował cię ${playerTag(actor)}.`,
        'tribe',
      )
      return done(`Wyrzuciłeś z karczmy gracza ${playerTag(player)} na ${resets(input.resets)}.`)
    }),

  unban: innkeeper.input(z.object({ playerId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const [lifted] = await tx
      .delete(tribeChatBans)
      .where(and(eq(tribeChatBans.tribeId, membership.tribeId), eq(tribeChatBans.playerId, input.playerId)))
      .returning()
    if (!lifted) return fail('Ten gracz może swobodnie wchodzić do karczmy.')
    await addLog(
      tx,
      input.playerId,
      `Gracz ${playerTag(actor)} odblokował ci możliwość wchodzenia do karczmy klanowej.`,
      'tribe',
    )
    return done('Gracz może znów wchodzić do karczmy.')
  }),
})
