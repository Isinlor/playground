import { count, eq, inArray, sql } from 'drizzle-orm'
import { players, unvisited } from '../../core/schema.ts'
import { getSetting, setSetting } from '../../core/settings.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { pollOptions, polls, pollVotes } from './schema.ts'

type Poll = typeof polls.$inferSelect
const percent = (part: number, whole: number) => (whole ? (part / whole) * 100 : 0)

/** Uprawnieni do głosowania, czyli wszyscy gracze. */
export async function population(tx: Executor): Promise<number> {
  const [row] = await tx.select({ count: count() }).from(players)
  return row!.count
}

/** Wyniki ankiet: głosy na każdą odpowiedź i frekwencja. */
export async function pollResults(tx: Executor, rows: Poll[]) {
  if (!rows.length) return []
  const options = await tx
    .select({
      id: pollOptions.id,
      pollId: pollOptions.pollId,
      label: pollOptions.label,
      votes: count(pollVotes.id),
    })
    .from(pollOptions)
    .leftJoin(pollVotes, eq(pollVotes.optionId, pollOptions.id))
    .where(
      inArray(
        pollOptions.pollId,
        rows.map((poll) => poll.id),
      ),
    )
    .groupBy(pollOptions.id)
    .orderBy(pollOptions.position)
  const current = await population(tx)
  return rows.map((poll) => {
    const own = options.filter((option) => option.pollId === poll.id)
    const votes = own.reduce((sum, option) => sum + option.votes, 0)
    return {
      id: poll.id,
      question: poll.question,
      daysLeft: poll.daysLeft,
      createdAt: poll.createdAt,
      votes,
      turnout: Math.round(percent(votes, poll.members ?? current) * 100) / 100,
      options: own.map(({ id, label, votes: own }) => ({
        id,
        label,
        votes: own,
        percent: Math.round(percent(own, votes)),
      })),
    }
  })
}

/** Kończy głosowanie: zapamiętuje liczbę mieszkańców i ewentualny rekord frekwencji. */
async function closePoll(tx: Tx, poll: Poll): Promise<void> {
  const members = await population(tx)
  const [closed] = await tx
    .update(polls)
    .set({ daysLeft: 0, members })
    .where(eq(polls.id, poll.id))
    .returning()
  const [result] = await pollResults(tx, [closed!])
  const record = await getSetting(tx, 'pollTurnoutRecord')
  if (result!.turnout >= record.percent) {
    await setSetting(tx, 'pollTurnoutRecord', { percent: result!.turnout, at: new Date().toISOString() })
  }
}

export async function passDay(tx: Tx): Promise<void> {
  const open = await tx
    .update(polls)
    .set({ daysLeft: sql`${polls.daysLeft} - 1` })
    .where(sql`${polls.daysLeft} > 0`)
    .returning()
  for (const poll of open) if (poll.daysLeft === 0) await closePoll(tx, poll)
  // Gdy nie ma już na co głosować, znika też przypomnienie w menu.
  if (!open.some((poll) => poll.daysLeft > 0)) await tx.delete(unvisited).where(eq(unvisited.kind, 'poll'))
}
