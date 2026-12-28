import { formatDecimal, rules, STAT_GENITIVE, STATS } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import { z } from 'zod'
import { action, done, page, router } from '../../../core/trpc.ts'
import { trainingGains } from '../growth.ts'
import { trainedStats } from '../schema.ts'

const ENERGY_PER_TRAINING = 10
const SCHOOLS = ['altara', 'ardulith'] as const

export const trainingRouter = router({
  overview: page.meta({ at: SCHOOLS }).query(({ ctx }) => ({
    town: ctx.me.location,
    energyCost: ENERGY_PER_TRAINING,
    gains: trainingGains(ctx.me.race ?? 'human', ctx.me.class ?? 'artisan'),
    maxTimes: Math.floor(ctx.me.energy / ENERGY_PER_TRAINING),
  })),

  train: action
    .meta({ at: SCHOOLS })
    .input(z.object({ stat: z.enum(STATS, { error: 'Wybierz cechę' }), times: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const { stat, times } = input
      actor.requireAlive('Nie możesz się szkolić, ponieważ jesteś martwy!')
      await actor.spendEnergy(times * ENERGY_PER_TRAINING, 'Nie masz wystarczającej ilości energii.')
      const gain = trainingGains(actor.row.race ?? 'human', actor.row.class ?? 'artisan')[stat] * times
      await actor.raise(stat, gain)
      await tx
        .insert(trainedStats)
        .values({ playerId: actor.id, stat, amount: gain })
        .onConflictDoUpdate({
          target: [trainedStats.playerId, trainedStats.stat],
          set: { amount: sql`${trainedStats.amount} + excluded.amount` },
        })
      return done(`Zyskujesz [b]${formatDecimal(gain)}[/b] ${STAT_GENITIVE[stat]}.`)
    }),
})
