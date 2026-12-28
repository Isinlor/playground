import { type Permission, playerTag, rules } from '@orodlin/shared'
import { and, count, desc, eq, isNotNull, isNull } from 'drizzle-orm'
import { z } from 'zod'
import { censor } from '../../core/censor.ts'
import { forbid, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { withAuthors } from '../../core/player-ref.ts'
import { action, done, page, publicPage, router } from '../../core/trpc.ts'
import type { Tx } from '../../db/client.ts'
import { comments, gossip, updates } from './schema.ts'
import {
  COMMENT_SUBJECTS,
  type CommentSubject,
  commentsOn,
  commentTarget,
  findSubject,
  latestUpdates,
  publishUpdate,
  signUpdates,
  withCommentCounts,
} from './service.ts'

const LATEST = 10
const COMMENTS_PER_PAGE = 25
const story = z.object({
  title: rules.text(100, 'Tytuł'),
  body: rules.text(20_000, 'Treść'),
  fable: z.boolean(),
})
const byId = z.object({ id: rules.id })

// --- plotki ------------------------------------------------------------------------
const moderator = action.meta({ can: ['adminStuff', 'princeStuff', 'gamemasterStuff'] })
const published = isNotNull(gossip.publishedAt)
const waiting = isNull(gossip.acceptedAt)

async function waitingGossip(tx: Tx, id: number) {
  const [row] = await tx
    .select()
    .from(gossip)
    .where(and(eq(gossip.id, id), waiting))
    .for('update')
  return must(row, 'Nie ma takiej plotki w poczekalni.')
}

const gossipRouter = router({
  board: page.query(async ({ ctx }) => {
    const { db } = ctx
    const rows = await db
      .select()
      .from(gossip)
      .where(published)
      .orderBy(desc(gossip.publishedAt))
      .limit(LATEST)
    const [queue] = await db
      .select({ waiting: count(), accepted: count(gossip.acceptedAt) })
      .from(gossip)
      .where(isNull(gossip.publishedAt))
    return {
      items: await withCommentCounts(db, 'gossip', await withAuthors(db, rows)),
      waiting: queue!.waiting - queue!.accepted,
      accepted: queue!.accepted,
    }
  }),

  show: page.input(byId).query(async ({ ctx, input }) => {
    const rows = await ctx.db
      .select()
      .from(gossip)
      .where(and(eq(gossip.id, input.id), published))
    must(rows[0], 'Nie ma takiej plotki.')
    return (await withAuthors(ctx.db, rows))[0]!
  }),

  add: action.input(story).mutation(async ({ ctx, input }) => {
    if (input.fable && !ctx.permissions.has('viewFable')) forbid('Nie możesz rozgłaszać plotek fabularnych.')
    await ctx.tx.insert(gossip).values({
      authorId: ctx.actor.id,
      title: await censor(ctx.tx, input.title),
      body: await censor(ctx.tx, input.body),
      fable: input.fable,
    })
    const added = ctx.actor.gendered('Dodałeś', 'Dodałaś')
    return done(`${added} już plotkę do poczekalni. Teraz zajmą się nią odpowiedni ludzie.`, {
      goto: '/plotki',
    })
  }),

  queue: page
    .meta({ can: ['adminStuff', 'princeStuff', 'gamemasterStuff'] })
    .query(async ({ ctx }) =>
      withAuthors(ctx.db, await ctx.db.select().from(gossip).where(waiting).orderBy(gossip.id)),
    ),

  edit: moderator.input(story.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    await waitingGossip(ctx.tx, id)
    await ctx.tx
      .update(gossip)
      .set({ ...fields, body: await censor(ctx.tx, input.body) })
      .where(eq(gossip.id, id))
    return done('Zmodyfikowano tekst.')
  }),

  accept: moderator.input(byId).mutation(async ({ ctx, input }) => {
    const { title, authorId } = await waitingGossip(ctx.tx, input.id)
    await ctx.tx.update(gossip).set({ acceptedAt: new Date() }).where(eq(gossip.id, input.id))
    if (authorId) {
      const verdict = `Twoja plotka [b]${title}[/b] została zaakceptowana przez ${playerTag(ctx.actor)}.`
      await addLog(ctx.tx, authorId, verdict)
    }
    return done('Tekst dodany do Plotek!')
  }),

  reject: moderator.input(byId).mutation(async ({ ctx, input }) => {
    const { title, authorId } = await waitingGossip(ctx.tx, input.id)
    await ctx.tx.delete(gossip).where(eq(gossip.id, input.id))
    if (authorId) {
      const verdict = `Twoja plotka [b]${title}[/b] została odrzucona przez ${playerTag(ctx.actor)}.`
      await addLog(ctx.tx, authorId, verdict)
    }
    return done('Tekst wykasowany!')
  }),
})

// --- wieści ------------------------------------------------------------------------
const herald = action.meta({ can: ['adminStuff', 'techStuff'] })

const updatesRouter = router({
  /** Dostępne także dla gości, na stronie głównej i w „Aktualnościach”. */
  public: publicPage.query(({ ctx }) => latestUpdates(ctx.db, LATEST)),

  board: page.query(async ({ ctx }) =>
    withCommentCounts(ctx.db, 'update', await latestUpdates(ctx.db, LATEST)),
  ),

  show: page.input(byId).query(async ({ ctx, input }) => {
    const rows = await ctx.db.select().from(updates).where(eq(updates.id, input.id))
    must(rows[0], 'Nie ma takiej wieści.')
    return (await signUpdates(ctx.db, rows))[0]!
  }),

  add: herald.input(story).mutation(async ({ ctx, input }) => {
    const body = await censor(ctx.tx, input.body)
    await publishUpdate(ctx.tx, { ...input, body, authorId: ctx.actor.id })
    return done('Wieść dodana.', { goto: '/wiesci' })
  }),

  edit: herald.input(story.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    const [row] = await ctx.tx
      .update(updates)
      .set({
        ...fields,
        body: await censor(ctx.tx, input.body),
        editorId: ctx.actor.id,
        editedAt: new Date(),
      })
      .where(eq(updates.id, id))
      .returning()
    must(row, 'Nie ma takiej wieści.')
    return done('Wieść zmodyfikowana.', { goto: `/wiesci/${id}` })
  }),
})

// --- komentarze --------------------------------------------------------------------
const NO_COMMENTS: Record<CommentSubject, string> = {
  gossip: 'Nie ma takiej plotki.',
  update: 'Nie ma takiej wieści.',
  article: 'Nie ma takiego artykułu.',
  text: 'Nie ma takiego tekstu.',
  poll: 'Nie ma takiej ankiety!',
}
/** Kto oprócz książąt pilnuje porządku w komentarzach. */
function canModerate(permissions: Set<Permission>, subject: CommentSubject, fable: boolean): boolean {
  if (permissions.has('princeStuff')) return true
  if (subject === 'article') return permissions.has('editorStuff')
  if (subject === 'text') return permissions.has('librarianStuff')
  return fable && permissions.has('gamemasterStuff')
}
const target = z.object({ subject: z.enum(COMMENT_SUBJECTS), id: rules.id })

const commentsRouter = router({
  list: page.input(target.extend({ page: rules.id })).query(async ({ ctx, input }) => {
    const { db } = ctx
    const subject = must(await findSubject(db, input.subject, input.id), NO_COMMENTS[input.subject])
    const about = commentsOn(input.subject, input.id)
    const [total] = await db.select({ count: count() }).from(comments).where(about)
    const rows = await db
      .select({
        id: comments.id,
        authorId: comments.authorId,
        body: comments.body,
        createdAt: comments.createdAt,
      })
      .from(comments)
      .where(about)
      .orderBy(desc(comments.id))
      .limit(COMMENTS_PER_PAGE)
      .offset((input.page - 1) * COMMENTS_PER_PAGE)
    return {
      total: total!.count,
      pages: Math.max(1, Math.ceil(total!.count / COMMENTS_PER_PAGE)),
      comments: await withAuthors(db, rows),
      canRemove: canModerate(ctx.permissions, input.subject, subject.fable),
    }
  }),

  add: action
    .input(target.extend({ body: rules.text(5000, 'Komentarz') }))
    .mutation(async ({ ctx, input }) => {
      must(await findSubject(ctx.tx, input.subject, input.id), NO_COMMENTS[input.subject])
      await ctx.tx.insert(comments).values({
        ...commentTarget(input.subject, input.id),
        authorId: ctx.actor.id,
        body: await censor(ctx.tx, input.body),
      })
      return done('Komentarz dodany!')
    }),

  remove: action.input(target.extend({ commentId: rules.id })).mutation(async ({ ctx, input }) => {
    const subject = must(await findSubject(ctx.tx, input.subject, input.id), NO_COMMENTS[input.subject])
    if (!canModerate(ctx.permissions, input.subject, subject.fable)) {
      forbid('Nie masz prawa usuwać komentarzy.')
    }
    const [row] = await ctx.tx
      .delete(comments)
      .where(and(eq(comments.id, input.commentId), commentsOn(input.subject, input.id)))
      .returning()
    must(row, 'Nie ma takiego komentarza.')
    return done('Komentarz skasowany!')
  }),
})

export const newsRouter = router({
  gossip: gossipRouter,
  updates: updatesRouter,
  comments: commentsRouter,
})
