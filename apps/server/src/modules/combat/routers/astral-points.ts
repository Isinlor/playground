import { formatDecimal, STAT_GENITIVE, STATS, type Stat } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../../core/errors.ts'
import { action, done, page, router } from '../../../core/trpc.ts'
import { apGains, totalAp } from '../growth.ts'
import { trainedStats } from '../schema.ts'

/** Do tego wieku (w dniach) można cofnąć rozdanie Astralnych Punktów. */
const RECLAIM_MAX_AGE = 3
const STARTING_STAT = 3

const points = z
  .number({ error: 'Podaj liczbę' })
  .int('Podaj liczbę całkowitą')
  .min(0, 'Podaj liczbę dodatnią')

export const astralPointsRouter = router({
  overview: page.query(({ ctx }) => ({
    ap: ctx.me.ap,
    gains: apGains(ctx.me.race ?? 'human', ctx.me.class ?? 'artisan'),
    canReclaim: ctx.me.age <= RECLAIM_MAX_AGE,
  })),

  spend: action
    .input(z.object(Object.fromEntries(STATS.map((stat) => [stat, points])) as Record<Stat, typeof points>))
    .mutation(async ({ ctx, input }) => {
      const { actor } = ctx
      const sum = STATS.reduce((total, stat) => total + input[stat], 0)
      if (sum === 0) fail('Nie zostały przydzielone żadne Astralne Punkty!')
      if (sum > actor.row.ap) fail('Nie posiadasz tylu Astralnych Punktów!')
      const gains = apGains(actor.row.race ?? 'human', actor.row.class ?? 'artisan')
      const chosen = STATS.filter((stat) => input[stat] > 0)
      await actor.update({ ap: actor.row.ap - sum })
      for (const stat of chosen) await actor.raise(stat, input[stat] * gains[stat])
      const gained = chosen.map(
        (stat) => `[b]${formatDecimal(input[stat] * gains[stat])}[/b] ${STAT_GENITIVE[stat]}`,
      )
      return done(`Zyskujesz: ${gained.join(', ')}.`)
    }),

  /** Cofa rozdanie punktów: cechy wracają do początkowych, zostaje tylko to, co wyćwiczono w szkole. */
  reclaim: action.mutation(async ({ ctx }) => {
    const { actor, tx } = ctx
    if (actor.row.age > RECLAIM_MAX_AGE) fail('Wyrosłeś już z tej zabawki!')
    const ap = totalAp(actor.row.level, actor.row.class ?? 'artisan')
    const regained = ap - actor.row.ap
    if (regained <= 0) fail('Nie możesz odzyskać więcej AP!')
    const trained = await tx.select().from(trainedStats).where(eq(trainedStats.playerId, actor.id))
    const stats = Object.fromEntries(
      STATS.map((stat) => [stat, STARTING_STAT + (trained.find((row) => row.stat === stat)?.amount ?? 0)]),
    )
    await actor.update({ ap, ...stats })
    return done(
      `${actor.gendered('Odzyskałeś', 'Odzyskałaś')} [b]${regained}[/b] Astralnych Punktów. Posiadasz teraz ` +
        `łącznie [b]${ap}[/b] AP, które możesz ponownie przydzielić do wybranych cech.`,
    )
  }),
})
