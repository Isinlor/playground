import { rules } from '@orodlin/shared'
import { and, desc, eq, inArray, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { logEntries, players, unvisited } from '../../core/schema.ts'
import { getSetting } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { markNew, markVisited } from '../../core/visits.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { withCommentCounts } from '../news/service.ts'
import { pollOptions, polls, pollVotes } from './schema.ts'
import { pollResults, population } from './service.ts'

const LATEST = 10
const SUMMONS =
  'Spełnij swój obywatelski obowiązek i zagłosuj w nowej ankiecie. Znajdziesz ją tutaj: [b][url=/ankiety]Hala Zgromadzeń[/url][/b].'
const question = rules.text(1000, 'Pytanie')
const label = rules.text(300, 'Odpowiedź')
const days = z
  .number({ error: 'Podaj liczbę dni' })
  .int()
  .min(1, 'Ankieta musi potrwać co najmniej dzień')
  .max(365)
const ruler = action.meta({ can: 'adminStuff' })

const latest = async (tx: Executor, limit: number, id?: number) => {
  const rows = await tx
    .select()
    .from(polls)
    .where(id === undefined ? undefined : eq(polls.id, id))
    .orderBy(desc(polls.id))
    .limit(limit)
  return withCommentCounts(tx, 'poll', await pollResults(tx, rows))
}
const ownVote = async (tx: Executor, pollId: number, playerId: number) => {
  const [vote] = await tx
    .select({ optionId: pollVotes.optionId })
    .from(pollVotes)
    .where(and(eq(pollVotes.pollId, pollId), eq(pollVotes.playerId, playerId)))
  return vote?.optionId ?? null
}

/** Wznowiona ankieta znów czeka na tych, którzy jeszcze nie głosowali. */
async function remindNonVoters(tx: Tx, pollId: number): Promise<void> {
  await markNew(tx, 'poll')
  const voters = tx.select({ id: pollVotes.playerId }).from(pollVotes).where(eq(pollVotes.pollId, pollId))
  await tx.delete(unvisited).where(and(eq(unvisited.kind, 'poll'), inArray(unvisited.playerId, voters)))
}

export const pollsRouter = router({
  current: page.query(async ({ ctx }) => {
    const [poll] = await latest(ctx.db, 1)
    const myVote = poll ? await ownVote(ctx.db, poll.id, ctx.me.id) : null
    return {
      poll: poll ?? null,
      myVote,
      canVote: poll !== undefined && poll.daysLeft > 0 && myVote === null,
      record: await getSetting(ctx.db, 'pollTurnoutRecord'),
    }
  }),

  recent: page.query(({ ctx }) => latest(ctx.db, LATEST)),

  show: page.input(z.object({ id: rules.id })).query(async ({ ctx, input }) => {
    const [poll] = await latest(ctx.db, 1, input.id)
    return must(poll, 'Nie ma takiej ankiety!')
  }),

  vote: action
    .input(z.object({ optionId: z.number({ error: 'Zaznacz odpowiedź' }).int() }))
    .mutation(async ({ ctx, input }) => {
      const [poll] = await ctx.tx.select().from(polls).orderBy(desc(polls.id)).limit(1).for('share')
      if (!poll?.daysLeft) fail('Głosowanie już się zakończyło.')
      const [option] = await ctx.tx
        .select()
        .from(pollOptions)
        .where(and(eq(pollOptions.id, input.optionId), eq(pollOptions.pollId, poll.id)))
      must(option, 'Nie ma takiej odpowiedzi.')
      const added = await ctx.tx
        .insert(pollVotes)
        .values({ pollId: poll.id, optionId: input.optionId, playerId: ctx.actor.id })
        .onConflictDoNothing()
        .returning()
      if (!added.length) fail(`Już ${ctx.actor.gendered('głosowałeś', 'głosowałaś')} w tej ankiecie.`)
      await markVisited(ctx.tx, ctx.actor.id, 'poll')
      return done('Dziękujemy za oddanie głosu.')
    }),

  create: ruler
    .input(
      z.object({
        question,
        days,
        options: z.array(label).min(2, 'Podaj co najmniej dwie odpowiedzi').max(20),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { tx } = ctx
      // Na poprzednią nikt już nie zagłosuje, choć jej dni płyną dalej i dopiero u ich kresu może paść rekord.
      const [previous] = await tx.select().from(polls).orderBy(desc(polls.id)).limit(1).for('update')
      if (previous) {
        await tx
          .update(polls)
          .set({ members: await population(tx) })
          .where(eq(polls.id, previous.id))
      }
      const [poll] = await tx
        .insert(polls)
        .values({ question: input.question, daysLeft: input.days, authorId: ctx.actor.id })
        .returning()
      await tx
        .insert(pollOptions)
        .values(input.options.map((label, position) => ({ pollId: poll!.id, position, label })))
      await tx.execute(
        sql`insert into ${logEntries} (player_id, body) select ${players.id}, ${SUMMONS} from ${players}`,
      )
      await markNew(tx, 'poll')
      return done('Ankieta dodana.', { goto: '/ankiety' })
    }),

  /** Poprawki w najnowszej ankiecie. Podanie dni przedłuża także zakończone głosowanie. */
  edit: ruler
    .input(
      z.object({
        id: rules.id,
        question,
        days,
        options: z.array(z.object({ id: rules.id, label })),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const [poll] = await ctx.tx.select().from(polls).orderBy(desc(polls.id)).limit(1).for('update')
      if (poll?.id !== input.id) fail('Można zmieniać tylko najnowszą ankietę.')
      await ctx.tx
        .update(polls)
        .set({ question: input.question, daysLeft: input.days, members: null })
        .where(eq(polls.id, poll.id))
      for (const option of input.options) {
        await ctx.tx
          .update(pollOptions)
          .set({ label: option.label })
          .where(and(eq(pollOptions.id, option.id), eq(pollOptions.pollId, poll.id)))
      }
      if (!poll.daysLeft) await remindNonVoters(ctx.tx, poll.id)
      return done('Ankieta została zmieniona!', { goto: '/ankiety' })
    }),
})
