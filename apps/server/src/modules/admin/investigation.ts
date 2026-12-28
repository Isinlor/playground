import { rules } from '@orodlin/shared'
import { and, count, desc, eq, gt, ilike, inArray, ne, notExists, or, sql } from 'drizzle-orm'
import { z } from 'zod'
import { must } from '../../core/errors.ts'
import { marketInput, marketPage } from '../../core/market.ts'
import { DEAD_SOUL, playerRef, playerRefs } from '../../core/player-ref.ts'
import { logEntries, players } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { bans, loginAttempts, signupAlerts } from '../auth/schema.ts'
import { mailMessages, mailThreads } from '../mail/schema.ts'
import { profileVisits } from '../players/schema.ts'
import { assertNotSuperior, record, staffAction, staffPage } from './access.ts'
import { staffActions } from './schema.ts'

const PER_PAGE = 30
const MAX_IDS = 100
const ALERTS = 50
const LETTERS_IN_THREAD = 200

const detective = staffPage('adminStuff')

/** Numery graczy wpisane po przecinku: „1, 2, 123, 17”. */
const idList = z
  .string()
  .trim()
  .regex(/^\d{1,9}(\s*,\s*\d{1,9})*$/, 'Zły ciąg ID! Tylko cyfry oddzielone przecinkami.')
  .transform((text) => [...new Set(text.split(',').map(Number))])
  .refine((ids) => ids.length <= MAX_IDS, `Najwyżej ${MAX_IDS} numerów naraz`)

/** Filtry dzienników; gwiazdka w treści zastępuje dowolny ciąg znaków. */
const logFilters = {
  ids: z.literal('').or(idList).nullish(),
  text: z.string().trim().max(100).default(''),
}
const contains = (column: typeof logEntries.body | typeof staffActions.body, text: string) =>
  text ? ilike(column, `%${text.replace(/[\\%_]/g, '\\$&').replaceAll('*', '%')}%`) : undefined

const pageInput = z.number().int().positive().default(1)
const pageCount = (total: number) => Math.max(1, Math.ceil(total / PER_PAGE))

/** To, po czym rozpoznaje się wiele kont jednej osoby. */
async function dossiers(tx: Executor, ids: number[]) {
  if (!ids.length) return []
  const rows = await tx
    .select({
      id: players.id,
      email: players.email,
      ip: players.lastIp,
      gold: sql<number>`${players.gold} + ${players.bank}`.mapWith(Number),
      age: players.age,
      logins: players.logins,
      visits: sql<number>`coalesce(${profileVisits.visits}, 0)`.mapWith(Number),
      lastSeenAt: players.lastSeenAt,
    })
    .from(players)
    .leftJoin(profileVisits, eq(profileVisits.playerId, players.id))
    .where(inArray(players.id, ids))
    .orderBy(players.id)
  const refs = await playerRefs(tx, ids)
  return rows.map(({ id, ...row }) => ({ ...row, player: refs.get(id)! }))
}

/** Konta podejrzanie podobne pod wybranym względem. Haseł porównać się nie da: baza ich nie zna. */
const KINSHIP = {
  ip: sql`nullif(${players.lastIp}, '')`,
  network: sql`substring(${players.lastIp} from '^\\d+\\.\\d+\\.\\d+\\.')`,
  mailbox: sql`split_part(lower(${players.email}), '@', 1)`,
  emailStart: null,
} as const
const kinship = z.object({
  by: z.enum(['ip', 'network', 'history', 'mailbox', 'emailStart']),
  /** Ile pierwszych liter adresu porównywać (tylko `emailStart`). */
  letters: z
    .number({ error: 'Podaj liczbę' })
    .int()
    .min(3, 'Porównaj co najmniej 3 litery')
    .max(30)
    .default(8),
  page: pageInput,
})

function groupsBy(tx: Executor, { by, letters }: z.infer<typeof kinship>) {
  const ids = (column: typeof players.id | typeof loginAttempts.playerId) =>
    sql<number[]>`array_agg(distinct ${column} order by ${column})`
  if (by === 'history') {
    return tx
      .select({ key: sql<string>`${loginAttempts.ip}`.as('key'), ids: ids(loginAttempts.playerId).as('ids') })
      .from(loginAttempts)
      .where(and(eq(loginAttempts.result, 'success'), sql`${loginAttempts.playerId} is not null`))
      .groupBy(loginAttempts.ip)
      .having(gt(sql`count(distinct ${loginAttempts.playerId})`, 1))
      .as('kin')
  }
  const trait = by === 'emailStart' ? sql`left(lower(${players.email}), ${letters}::int)` : KINSHIP[by]!
  const traits = tx
    .select({ id: players.id, trait: sql<string>`${trait}`.as('trait') })
    .from(players)
    .as('traits')
  return tx
    .select({ key: sql<string>`${traits.trait}`.as('key'), ids: ids(traits.id as never).as('ids') })
    .from(traits)
    .where(sql`${traits.trait} is not null`)
    .groupBy(traits.trait)
    .having(gt(count(), 1))
    .as('kin')
}

export const investigationRouter = router({
  // --- dzienniki -----------------------------------------------------------------------
  journal: detective
    .input(marketInput(['time', 'author', 'text'], logFilters))
    .query(async ({ ctx, input }) => {
      const { actorId, playerId, body, createdAt, id } = staffActions
      const query = ctx.db
        .select()
        .from(staffActions)
        .where(
          and(
            input.ids ? or(inArray(actorId, input.ids), inArray(playerId, input.ids)) : undefined,
            contains(body, input.text),
          ),
        )
        .$dynamic()
      const { offers, ...position } = await marketPage(
        ctx.db,
        query,
        input,
        { time: createdAt, author: actorId, text: body },
        id,
      )
      const refs = await playerRefs(
        ctx.db,
        offers.flatMap((row) => [row.actorId, row.playerId]),
      )
      return {
        ...position,
        entries: offers.map((row) => ({
          id: row.id,
          author: refs.get(row.actorId ?? 0) ?? DEAD_SOUL,
          player: refs.get(row.playerId ?? 0) ?? null,
          body: row.body,
          createdAt: row.createdAt,
        })),
      }
    }),

  /** Czyszczenie też zostawia ślad: nikt nie zatrze za sobą wszystkiego. */
  clearJournal: staffAction('adminStuff').mutation(async ({ ctx }) => {
    const removed = await ctx.tx.delete(staffActions).returning({ id: staffActions.id })
    await record(ctx, `Wyczyszczenie dziennika władz (wpisów: ${removed.length}).`)
    return done(`Logi wyczyszczone (wpisów: ${removed.length}).`)
  }),

  playerLogs: detective
    .input(marketInput(['time', 'author', 'text'], logFilters))
    .query(async ({ ctx, input }) => {
      const query = ctx.db
        .select()
        .from(logEntries)
        .where(
          and(
            input.ids ? inArray(logEntries.playerId, input.ids) : undefined,
            contains(logEntries.body, input.text),
          ),
        )
        .$dynamic()
      const { offers, ...position } = await marketPage(
        ctx.db,
        query,
        input,
        { time: logEntries.createdAt, author: logEntries.playerId, text: logEntries.body },
        logEntries.id,
      )
      const refs = await playerRefs(
        ctx.db,
        offers.map((row) => row.playerId),
      )
      return {
        ...position,
        entries: offers.map(({ id, playerId, body, createdAt }) => ({
          id,
          author: refs.get(playerId)!,
          player: null,
          body,
          createdAt,
        })),
      }
    }),

  // --- wielokrotne konta ---------------------------------------------------------------
  /** Adresy IP, z których korzysta więcej niż jeden gracz; zbanowani po ID już się nie liczą. */
  sharedIps: staffPage('spyIP')
    .input(z.object({ page: pageInput }))
    .query(async ({ ctx, input }) => {
      const banned = ctx.db
        .select({ one: sql`1` })
        .from(bans)
        .where(and(eq(bans.kind, 'id'), sql`${bans.value} = ${players.id}::text`))
      const shared = ctx.db
        .select({
          ip: players.lastIp,
          ids: sql<number[]>`array_agg(${players.id} order by ${players.id})`.as('ids'),
        })
        .from(players)
        .where(and(ne(players.lastIp, ''), notExists(banned)))
        .groupBy(players.lastIp)
        .having(gt(count(), 1))
        .as('shared')
      const [found] = await ctx.db.select({ total: count() }).from(shared)
      const rows = await ctx.db
        .select()
        .from(shared)
        .orderBy(shared.ip)
        .limit(PER_PAGE)
        .offset((input.page - 1) * PER_PAGE)
      const refs = await playerRefs(
        ctx.db,
        rows.flatMap((row) => row.ids),
      )
      return {
        pages: pageCount(found!.total),
        addresses: rows.map(({ ip, ids }) => ({ ip, players: ids.map((id) => refs.get(id)!) })),
      }
    }),

  accountGroups: detective.input(kinship).query(async ({ ctx, input }) => {
    const groups = groupsBy(ctx.db, input)
    const [found] = await ctx.db.select({ total: count() }).from(groups)
    const rows = await ctx.db
      .select()
      .from(groups)
      .orderBy(desc(sql`cardinality(${groups.ids})`), groups.key)
      .limit(PER_PAGE)
      .offset((input.page - 1) * PER_PAGE)
    const accounts = await dossiers(ctx.db, [...new Set(rows.flatMap((row) => row.ids))])
    return {
      total: found!.total,
      pages: pageCount(found!.total),
      groups: rows.map(({ key, ids }) => ({
        key,
        accounts: accounts.filter((account) => ids.includes(account.player.id)),
      })),
    }
  }),

  /** Nowe konta, które przy rejestracji przypominały już istniejące. */
  signupAlerts: detective.query(async ({ ctx }) => {
    const rows = await ctx.db.select().from(signupAlerts).orderBy(desc(signupAlerts.id)).limit(ALERTS)
    const refs = await playerRefs(
      ctx.db,
      rows.flatMap((row) => [row.playerId, ...row.similarIds]),
    )
    return rows.map(({ id, playerId, ip, similarIds, createdAt }) => ({
      id,
      player: refs.get(playerId)!,
      ip,
      similar: similarIds.flatMap((similarId) => refs.get(similarId) ?? []),
      createdAt,
    }))
  }),

  compare: detective.input(z.object({ ids: idList })).query(({ ctx, input }) => dossiers(ctx.db, input.ids)),

  // --- cudza poczta --------------------------------------------------------------------
  playerMail: detective
    .input(z.object({ playerId: rules.id, page: pageInput }))
    .query(async ({ ctx, input }) => {
      const { playerId } = input
      const player = await playerRef(ctx.db, playerId)
      if (!player.id) must(null, 'Nie ma takiego gracza.')
      await assertNotSuperior(ctx.db, ctx.permissions, playerId)
      const threads = ctx.db
        .select({
          id: mailMessages.threadId,
          letters: count().as('letters'),
          senderId: sql<
            number | null
          >`(array_agg(${mailMessages.senderId} order by ${mailMessages.id}))[1]`.as('sender'),
          recipientId: sql<
            number | null
          >`(array_agg(${mailMessages.recipientId} order by ${mailMessages.id}))[1]`.as('recipient'),
          lastAt: sql`max(${mailMessages.createdAt})`.mapWith(mailMessages.createdAt).as('last_at'),
        })
        .from(mailMessages)
        .groupBy(mailMessages.threadId)
        .having(
          sql`bool_or(${mailMessages.senderId} = ${playerId} or ${mailMessages.recipientId} = ${playerId})`,
        )
        .as('threads')
      const [found] = await ctx.db.select({ total: count() }).from(threads)
      const rows = await ctx.db
        .select({
          id: threads.id,
          subject: mailThreads.subject,
          letters: threads.letters,
          senderId: threads.senderId,
          recipientId: threads.recipientId,
          lastAt: threads.lastAt,
        })
        .from(threads)
        .innerJoin(mailThreads, eq(mailThreads.id, threads.id))
        .orderBy(desc(threads.lastAt), desc(threads.id))
        .limit(PER_PAGE)
        .offset((input.page - 1) * PER_PAGE)
      const refs = await playerRefs(
        ctx.db,
        rows.flatMap((row) => [row.senderId, row.recipientId]),
      )
      return {
        player,
        pages: pageCount(found!.total),
        threads: rows.map(({ senderId, recipientId, ...row }) => ({
          ...row,
          sender: refs.get(senderId ?? 0) ?? DEAD_SOUL,
          recipient: refs.get(recipientId ?? 0) ?? DEAD_SOUL,
        })),
      }
    }),

  mailThread: detective.input(z.object({ id: rules.id })).query(async ({ ctx, input }) => {
    const [thread] = await ctx.db.select().from(mailThreads).where(eq(mailThreads.id, input.id))
    const { subject } = must(thread, 'Nie ma takiej rozmowy.')
    const letters = await ctx.db
      .select()
      .from(mailMessages)
      .where(eq(mailMessages.threadId, input.id))
      .orderBy(mailMessages.id)
      .limit(LETTERS_IN_THREAD)
    // Rozmowę z kimś, kto stoi wyżej, czyta tylko równy mu rangą.
    const people = new Set(letters.flatMap((letter) => [letter.senderId, letter.recipientId]))
    for (const id of people) if (id !== null) await assertNotSuperior(ctx.db, ctx.permissions, id)
    const refs = await playerRefs(ctx.db, people)
    return {
      id: input.id,
      subject,
      letters: letters.map(({ id, senderId, body, createdAt }) => ({
        id,
        sender: refs.get(senderId ?? 0) ?? DEAD_SOUL,
        body,
        createdAt,
      })),
    }
  }),
})
