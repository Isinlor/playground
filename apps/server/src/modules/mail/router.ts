import { escapeBBCode, type Permission, playerTag, rules } from '@orodlin/shared'
import { and, asc, count, desc, eq, exists, inArray, isNotNull, isNull, max, sql } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail, forbid, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { permissionsOf, playersWith } from '../../core/permissions.ts'
import { DEAD_SOUL, playerRef, playerRefs } from '../../core/player-ref.ts'
import { players } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { mailBlocks, mailCopies, mailMessages, mailThreads } from './schema.ts'
import { addMessage, deleteCopies, isMailBanned, MAX_SUBJECT, sendMail } from './service.ts'

const THREADS_PER_PAGE = 30
const MAX_BODY = 20_000
/** Kto odbiera pocztę urzędową. */
const OFFICERS: readonly Permission[] = ['princeStuff', 'techStuff', 'innkeeperStuff']
/** Kogo nie wolno zablokować. */
const UNBLOCKABLE: readonly Permission[] = ['adminStuff', 'techStuff', 'princeStuff']

const body = rules.text(MAX_BODY, 'Wiadomość')
const act = action.meta({ incomplete: true, during: '*' })
const view = page.meta({ incomplete: true })

async function hasAny(tx: Executor, playerId: number, wanted: readonly Permission[]): Promise<boolean> {
  const permissions = await permissionsOf(tx, playerId)
  return wanted.some((permission) => permissions.has(permission))
}

/** Sprawdza, czy gracz może napisać do odbiorcy. Listy urzędowe omijają blokady i zakazy. */
async function assertCanWrite(actor: Actor, to: number, official: boolean): Promise<void> {
  const { tx } = actor
  if (to === actor.id) fail('Nie możesz sam do siebie wysłać listu.')
  const [recipient] = await tx.select({ id: players.id }).from(players).where(eq(players.id, to))
  must(recipient, 'Nie ma takiego gracza.')
  if (official) {
    if (!(await hasAny(tx, to, OFFICERS))) {
      fail('Pocztę urzędową możesz wysłać tylko do Karczmarza, Księcia, Władcy lub Technicznego.')
    }
    return
  }
  if (await isMailBanned(tx, actor.id)) forbid('Władze zabroniły Ci wysyłania wiadomości.')
  const [block] = await tx
    .select()
    .from(mailBlocks)
    .where(and(eq(mailBlocks.ownerId, to), eq(mailBlocks.blockedId, actor.id)))
  if (block) fail('Ten gracz blokuje wiadomości od Ciebie.')
}

/** Egzemplarz listu z własnej skrzynki; cudzego nie da się wskazać. */
async function ownCopy(tx: Tx, ownerId: number, messageId: number) {
  const [copy] = await tx
    .select()
    .from(mailCopies)
    .where(and(eq(mailCopies.messageId, messageId), eq(mailCopies.ownerId, ownerId)))
  return must(copy, 'To nie Twoja wiadomość.')
}

export const mailRouter = router({
  threads: view
    .input(z.object({ page: z.number().int().positive().default(1) }))
    .query(async ({ ctx, input }) => {
      const partnerId = sql<number | null>`max(case when ${mailMessages.senderId} = ${ctx.me.id}
        then ${mailMessages.recipientId} else ${mailMessages.senderId} end)`
      const unread = sql<number>`count(*) filter (where ${mailCopies.readAt} is null)`.mapWith(Number)
      const saved = sql<number>`count(*) filter (where ${mailCopies.saved})`.mapWith(Number)
      const lastAt = max(mailMessages.createdAt)
      const mine = eq(mailCopies.ownerId, ctx.me.id)
      const rows = await ctx.db
        .select({
          id: mailThreads.id,
          subject: mailThreads.subject,
          official: mailThreads.official,
          partnerId,
          messages: count(),
          unread,
          saved,
          lastAt: lastAt.mapWith(mailMessages.createdAt),
        })
        .from(mailCopies)
        .innerJoin(mailMessages, eq(mailMessages.id, mailCopies.messageId))
        .innerJoin(mailThreads, eq(mailThreads.id, mailMessages.threadId))
        .where(mine)
        .groupBy(mailThreads.id)
        .orderBy(desc(sql`${unread} > 0`), desc(sql`${saved} > 0`), desc(lastAt), desc(mailThreads.id))
        .limit(THREADS_PER_PAGE)
        .offset((input.page - 1) * THREADS_PER_PAGE)
      const [total] = await ctx.db
        .select({ count: sql<number>`count(distinct ${mailMessages.threadId})`.mapWith(Number) })
        .from(mailCopies)
        .innerJoin(mailMessages, eq(mailMessages.id, mailCopies.messageId))
        .where(mine)
      const refs = await playerRefs(
        ctx.db,
        rows.map((row) => row.partnerId),
      )
      return {
        pages: Math.max(1, Math.ceil(total!.count / THREADS_PER_PAGE)),
        threads: rows.map(({ partnerId, ...row }) => ({
          ...row,
          partner: refs.get(partnerId!) ?? DEAD_SOUL,
        })),
      }
    }),

  thread: view.input(z.object({ id: rules.id })).query(async ({ ctx, input }) => {
    const [thread] = await ctx.db.select().from(mailThreads).where(eq(mailThreads.id, input.id))
    const messages = await ctx.db
      .select({
        id: mailMessages.id,
        senderId: mailMessages.senderId,
        recipientId: mailMessages.recipientId,
        body: mailMessages.body,
        createdAt: mailMessages.createdAt,
        readAt: mailCopies.readAt,
        saved: mailCopies.saved,
      })
      .from(mailMessages)
      .innerJoin(mailCopies, eq(mailCopies.messageId, mailMessages.id))
      .where(and(eq(mailMessages.threadId, input.id), eq(mailCopies.ownerId, ctx.me.id)))
      .orderBy(asc(mailMessages.id))
    if (!thread || !messages.length) fail('Nie ma takiej wiadomości.')
    const partnerId = messages
      .flatMap((m) => [m.senderId, m.recipientId])
      .find((id) => id !== null && id !== ctx.me.id)
    const refs = await playerRefs(ctx.db, [ctx.me.id, partnerId ?? null])
    return {
      id: thread.id,
      subject: thread.subject,
      official: thread.official,
      partner: partnerId ? (refs.get(partnerId) ?? null) : null,
      messages: messages.map(({ senderId, recipientId, readAt, ...message }) => ({
        ...message,
        unread: readAt === null,
        mine: senderId === ctx.me.id,
        sender: refs.get(senderId ?? 0) ?? DEAD_SOUL,
      })),
    }
  }),

  /** Władze, którym można zgłosić złamanie prawa. */
  officers: view.query(async ({ ctx }) => {
    const refs = await playerRefs(ctx.db, await playersWith(ctx.db, 'princeStuff'))
    return [...refs.values()].filter((ref) => ref.id !== ctx.me.id)
  }),

  /** Otwarcie wątku oznacza go jako przeczytany. */
  markRead: act.input(z.object({ threadId: rules.id })).mutation(async ({ ctx, input }) => {
    const inThread = ctx.tx
      .select({ id: mailMessages.id })
      .from(mailMessages)
      .where(eq(mailMessages.threadId, input.threadId))
    await ctx.tx
      .update(mailCopies)
      .set({ readAt: new Date() })
      .where(
        and(
          eq(mailCopies.ownerId, ctx.actor.id),
          isNull(mailCopies.readAt),
          inArray(mailCopies.messageId, inThread),
        ),
      )
    return done('')
  }),

  send: act
    .input(
      z.object({
        to: rules.id,
        subject: z
          .string()
          .trim()
          .max(MAX_SUBJECT, `Temat może mieć najwyżej ${MAX_SUBJECT} znaków`)
          .default(''),
        body,
        official: z.boolean().default(false),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      await assertCanWrite(ctx.actor, input.to, input.official)
      await sendMail(ctx.tx, { ...input, from: ctx.actor.id, keepCopy: true })
      return done('Wiadomość wysłana.')
    }),

  reply: act.input(z.object({ threadId: rules.id, body })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const [message] = await tx
      .select({
        senderId: mailMessages.senderId,
        recipientId: mailMessages.recipientId,
        official: mailThreads.official,
      })
      .from(mailMessages)
      .innerJoin(mailThreads, eq(mailThreads.id, mailMessages.threadId))
      .where(
        and(
          eq(mailMessages.threadId, input.threadId),
          exists(
            tx
              .select({ one: sql`1` })
              .from(mailCopies)
              .where(and(eq(mailCopies.messageId, mailMessages.id), eq(mailCopies.ownerId, actor.id))),
          ),
        ),
      )
      .limit(1)
    if (!message) fail('Nie ma takiej wiadomości.')
    const to = message.senderId === actor.id ? message.recipientId : message.senderId
    if (to === null) fail('Na tę wiadomość nie można odpowiedzieć.')
    // Urzędowo odpowiada tylko gracz pisany do władz; odpowiedź władz podlega zwykłym zasadom.
    await assertCanWrite(actor, to, message.official && (await hasAny(tx, to, OFFICERS)))
    await addMessage(tx, input.threadId, { from: actor.id, to, body: input.body, keepCopy: true })
    return done('Wiadomość wysłana.')
  }),

  setSaved: act
    .input(z.object({ messageId: rules.id, saved: z.boolean() }))
    .mutation(async ({ ctx, input }) => {
      await ownCopy(ctx.tx, ctx.actor.id, input.messageId)
      await ctx.tx
        .update(mailCopies)
        .set({ saved: input.saved, readAt: new Date() })
        .where(and(eq(mailCopies.messageId, input.messageId), eq(mailCopies.ownerId, ctx.actor.id)))
      return done(input.saved ? 'Wiadomość zapisana.' : 'Wiadomość nie jest już zapisana.')
    }),

  deleteMessage: act.input(z.object({ messageId: rules.id })).mutation(async ({ ctx, input }) => {
    await ownCopy(ctx.tx, ctx.actor.id, input.messageId)
    await deleteCopies(
      ctx.tx,
      and(eq(mailCopies.messageId, input.messageId), eq(mailCopies.ownerId, ctx.actor.id)),
    )
    return done('Wiadomość usunięta.')
  }),

  deleteThreads: act
    .input(z.object({ ids: z.array(rules.id).min(1, 'Nie zaznaczyłeś żadnego wątku.').max(500) }))
    .mutation(async ({ ctx, input }) => {
      const inThreads = ctx.tx
        .select({ id: mailMessages.id })
        .from(mailMessages)
        .where(inArray(mailMessages.threadId, input.ids))
      await deleteCopies(
        ctx.tx,
        and(eq(mailCopies.ownerId, ctx.actor.id), inArray(mailCopies.messageId, inThreads)),
      )
      return done('Zaznaczone wątki zostały usunięte.')
    }),

  /** Usuwa wszystko oprócz listów zapisanych i nieprzeczytanych. */
  clear: act.mutation(async ({ ctx }) => {
    await deleteCopies(
      ctx.tx,
      and(eq(mailCopies.ownerId, ctx.actor.id), eq(mailCopies.saved, false), isNotNull(mailCopies.readAt)),
    )
    return done('Poczta wyczyszczona.')
  }),

  report: act
    .input(z.object({ messageId: rules.id, officerId: rules.id, reason: rules.text(2000, 'Uzasadnienie') }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      await ownCopy(tx, actor.id, input.messageId)
      const [message] = await tx
        .select()
        .from(mailMessages)
        .innerJoin(mailThreads, eq(mailThreads.id, mailMessages.threadId))
        .where(eq(mailMessages.id, input.messageId))
      const { mail_messages: letter, mail_threads: thread } = message!
      if (letter.senderId === actor.id) fail('Nie można zgłosić wiadomości własnego autorstwa.')
      if (!(await hasAny(tx, input.officerId, ['princeStuff']))) {
        fail('Zgłoszenie możesz wysłać tylko do władz krainy.')
      }
      const author = letter.senderId ? playerTag(await playerRef(tx, letter.senderId)) : DEAD_SOUL.name
      const sentAt = letter.createdAt.toLocaleString('pl-PL', { timeZone: 'Europe/Warsaw' })
      await addLog(
        tx,
        input.officerId,
        `[b]Zgłoszenie złamania prawa[/b]\nZgłaszający: ${playerTag(actor)}\n` +
          `Autor zgłoszonej wiadomości: ${author}\n\n` +
          `Komentarz od zgłaszającego:\n${escapeBBCode(input.reason)}\n\n` +
          `Oryginalna wiadomość:\n[b]Data:[/b] ${sentAt}\n[b]Tytuł:[/b] ${escapeBBCode(thread.subject)}\n` +
          `[quote]${letter.body}[/quote]\n` +
          'Zgłoszenie wygenerowane automatycznie, przesłane do Ciebie z wyboru zgłaszającego.',
        'staff',
      )
      return done('Wiadomość zgłoszona.')
    }),

  blocked: view.query(async ({ ctx }) => {
    const rows = await ctx.db.select().from(mailBlocks).where(eq(mailBlocks.ownerId, ctx.me.id))
    const refs = await playerRefs(
      ctx.db,
      rows.map((row) => row.blockedId),
    )
    return [...refs.values()].sort((a, b) => a.name.localeCompare(b.name, 'pl'))
  }),

  block: act.input(z.object({ playerId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    if (input.playerId === actor.id) fail('Nie możesz zablokować samego siebie.')
    const [target] = await tx.select({ id: players.id }).from(players).where(eq(players.id, input.playerId))
    must(target, 'Nie ma takiego gracza.')
    if (await hasAny(tx, input.playerId, UNBLOCKABLE)) fail('Nie możesz zablokować listów od władz krainy.')
    await tx.insert(mailBlocks).values({ ownerId: actor.id, blockedId: input.playerId }).onConflictDoNothing()
    return done('Gracz zbanowany.')
  }),

  unblock: act.input(z.object({ playerId: rules.id })).mutation(async ({ ctx, input }) => {
    await ctx.tx
      .delete(mailBlocks)
      .where(and(eq(mailBlocks.ownerId, ctx.actor.id), eq(mailBlocks.blockedId, input.playerId)))
    return done('Gracz odbanowany.')
  }),
})
