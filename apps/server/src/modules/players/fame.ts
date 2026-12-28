import { rules } from '@orodlin/shared'
import { asc, desc, eq, sum } from 'drizzle-orm'
import { z } from 'zod'
import { must } from '../../core/errors.ts'
import { playerRef, playerRefs } from '../../core/player-ref.ts'
import { page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { achievementOwners, achievementsOf, landAchievements } from './achievements.ts'
import { reputationEntries } from './schema.ts'

const byId = z.object({ id: rules.id })
const reader = page.meta({ incomplete: true })

async function existingPlayer(tx: Executor, id: number) {
  const ref = await playerRef(tx, id)
  return must(ref.id ? ref : null, 'Nie ma takiego gracza.')
}

/** Osiągnięcia i reputacja. */
export const fameRouter = router({
  achievements: reader.input(byId).query(async ({ ctx, input }) => {
    const isMe = input.id === ctx.me.id
    return {
      player: await existingPlayer(ctx.db, input.id),
      isMe,
      sections: await achievementsOf(ctx.db, input.id, isMe),
    }
  }),

  landAchievements: reader.query(({ ctx }) => landAchievements(ctx.db)),

  achievementOwners: reader
    .input(z.object({ key: z.string().max(50) }))
    .query(async ({ ctx, input }) =>
      must(await achievementOwners(ctx.db, input.key), 'Nie ma takiego osiągnięcia.'),
    ),

  /** Zasłużeni dla krainy oraz to, ilu nowych mieszkańców sprowadził gracz. */
  reputation: reader.query(async ({ ctx }) => {
    const points = sum(reputationEntries.points).mapWith(Number)
    const rows = await ctx.db
      .select({ playerId: reputationEntries.playerId, points })
      .from(reputationEntries)
      .groupBy(reputationEntries.playerId)
      .orderBy(desc(points), asc(reputationEntries.playerId))
    const refs = await playerRefs(
      ctx.db,
      rows.map((row) => row.playerId),
    )
    return {
      myId: ctx.me.id,
      referrals: ctx.me.referrals,
      ranking: rows.map((row) => ({ player: refs.get(row.playerId)!, points: row.points })),
    }
  }),

  /** Za co przyznano graczowi reputację. */
  reputationHistory: reader.input(byId).query(async ({ ctx, input }) => ({
    player: await existingPlayer(ctx.db, input.id),
    entries: await ctx.db
      .select()
      .from(reputationEntries)
      .where(eq(reputationEntries.playerId, input.id))
      .orderBy(desc(reputationEntries.createdAt), desc(reputationEntries.id)),
  })),
})
