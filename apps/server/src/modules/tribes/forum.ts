import { rules } from '@orodlin/shared'
import { and, asc, desc, eq, exists, ilike, or, sql } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { must } from '../../core/errors.ts'
import { DEAD_SOUL, type PlayerRef, playerRefs } from '../../core/player-ref.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { anywhereMemberAction, anywhereMemberPage } from './access.ts'
import { tribeReplies, tribeTopicReads, tribeTopics } from './schema.ts'

const NO_TOPIC = 'Nie ma takiego tematu.'
const topicId = z.object({ topicId: rules.id })
const body = rules.text(20_000, 'Treść')
/** Znaki specjalne wzorca LIKE w szukanym słowie znaczą tylko siebie. */
const likePattern = (word: string) => `%${word.replace(/[\\%_]/g, '\\$&')}%`

async function ownTopic(tx: Executor, tribeId: number, id: number) {
  const [topic] = await tx
    .select()
    .from(tribeTopics)
    .where(and(eq(tribeTopics.id, id), eq(tribeTopics.tribeId, tribeId)))
  return must(topic, NO_TOPIC)
}
const authorOf = (refs: Map<number, PlayerRef>, id: number | null): PlayerRef =>
  (id !== null && refs.get(id)) || DEAD_SOUL

const manage = anywhereMemberAction.use(({ ctx, next }) => {
  ctx.membership.require('forumManage')
  return next()
})

/** Forum klanu; czytać i pisać można z dowolnego miejsca. */
export const forumRouter = router({
  topics: anywhereMemberPage
    .input(z.object({ search: z.string().trim().max(100).default('') }).default({ search: '' }))
    .query(async ({ ctx, input }) => {
      const { db, me, membership } = ctx
      const pattern = likePattern(input.search)
      const found = input.search
        ? or(
            ilike(tribeTopics.title, pattern),
            ilike(tribeTopics.body, pattern),
            exists(
              db
                .select({ id: tribeReplies.id })
                .from(tribeReplies)
                .where(and(eq(tribeReplies.topicId, tribeTopics.id), ilike(tribeReplies.body, pattern))),
            ),
          )
        : undefined
      const rows = await db
        .select({
          id: tribeTopics.id,
          title: tribeTopics.title,
          sticky: tribeTopics.sticky,
          authorId: tribeTopics.authorId,
          isNew: sql<boolean>`${tribeTopicReads.readAt} is null or ${tribeTopicReads.readAt} < ${tribeTopics.activeAt}`,
          replies: db.$count(tribeReplies, eq(tribeReplies.topicId, tribeTopics.id)),
        })
        .from(tribeTopics)
        .leftJoin(
          tribeTopicReads,
          and(eq(tribeTopicReads.topicId, tribeTopics.id), eq(tribeTopicReads.playerId, me.id)),
        )
        .where(and(eq(tribeTopics.tribeId, membership.tribeId), found))
        .orderBy(desc(tribeTopics.sticky), asc(tribeTopics.id))
      const refs = await playerRefs(
        db,
        rows.map((row) => row.authorId),
      )
      return {
        canManage: membership.can('forumManage'),
        topics: rows.map(({ authorId, ...topic }) => ({ ...topic, author: authorOf(refs, authorId) })),
      }
    }),

  topic: anywhereMemberPage.input(topicId).query(async ({ ctx, input }) => {
    const { db, membership } = ctx
    const topic = await ownTopic(db, membership.tribeId, input.topicId)
    const replies = await db
      .select()
      .from(tribeReplies)
      .where(eq(tribeReplies.topicId, topic.id))
      .orderBy(asc(tribeReplies.id))
    const refs = await playerRefs(db, [topic.authorId, ...replies.map((reply) => reply.authorId)])
    const post = (row: { id: number; authorId: number | null; body: string; createdAt: Date }) => ({
      id: row.id,
      body: row.body,
      createdAt: row.createdAt,
      author: authorOf(refs, row.authorId),
    })
    return {
      canManage: membership.can('forumManage'),
      title: topic.title,
      sticky: topic.sticky,
      ...post(topic),
      replies: replies.map(post),
    }
  }),

  add: anywhereMemberAction
    .input(z.object({ title: rules.text(100, 'Temat'), body, sticky: z.boolean().default(false) }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      if (input.sticky) membership.require('forumManage')
      const [topic] = await tx
        .insert(tribeTopics)
        .values({
          title: await censor(tx, input.title),
          body: await censor(tx, input.body),
          sticky: input.sticky,
          tribeId: membership.tribeId,
          authorId: actor.id,
        })
        .returning()
      await tx.insert(tribeTopicReads).values({ playerId: actor.id, topicId: topic!.id })
      return done('Temat dodany.', { goto: `/moj-klan/forum/${topic!.id}` })
    }),

  reply: anywhereMemberAction.input(topicId.extend({ body })).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const topic = await ownTopic(tx, membership.tribeId, input.topicId)
    await tx
      .insert(tribeReplies)
      .values({ topicId: topic.id, authorId: actor.id, body: await censor(tx, input.body) })
    await tx.update(tribeTopics).set({ activeAt: sql`now()` }).where(eq(tribeTopics.id, topic.id))
    return done('Odpowiedź dodana.')
  }),

  /** Wywoływane przez stronę tematu po jego wyświetleniu. */
  markRead: anywhereMemberAction.input(topicId).mutation(async ({ ctx, input }) => {
    const topic = await ownTopic(ctx.tx, ctx.membership.tribeId, input.topicId)
    await ctx.tx
      .insert(tribeTopicReads)
      .values({ playerId: ctx.actor.id, topicId: topic.id })
      .onConflictDoUpdate({
        target: [tribeTopicReads.playerId, tribeTopicReads.topicId],
        set: { readAt: sql`now()` },
      })
    return done('')
  }),

  setSticky: manage.input(topicId.extend({ sticky: z.boolean() })).mutation(async ({ ctx, input }) => {
    const topic = await ownTopic(ctx.tx, ctx.membership.tribeId, input.topicId)
    await ctx.tx.update(tribeTopics).set({ sticky: input.sticky }).where(eq(tribeTopics.id, topic.id))
    return done(input.sticky ? 'Przykleiłeś temat.' : 'Odkleiłeś temat.')
  }),

  removeTopic: manage.input(topicId).mutation(async ({ ctx, input }) => {
    const topic = await ownTopic(ctx.tx, ctx.membership.tribeId, input.topicId)
    await ctx.tx.delete(tribeTopics).where(eq(tribeTopics.id, topic.id))
    return done('Temat wykasowany.', { goto: '/moj-klan/forum' })
  }),

  removeReply: manage.input(z.object({ replyId: rules.id })).mutation(async ({ ctx, input }) => {
    const [reply] = await ctx.tx
      .select({ id: tribeReplies.id })
      .from(tribeReplies)
      .innerJoin(tribeTopics, eq(tribeTopics.id, tribeReplies.topicId))
      .where(and(eq(tribeReplies.id, input.replyId), eq(tribeTopics.tribeId, ctx.membership.tribeId)))
    await ctx.tx.delete(tribeReplies).where(eq(tribeReplies.id, must(reply, 'Nie ma takiego wpisu.').id))
    return done('Post wykasowany.')
  }),
})
