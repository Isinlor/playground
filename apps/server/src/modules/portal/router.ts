import { z } from 'zod'
import { action, page, router } from '../../core/trpc.ts'
import { getEncounter } from '../../core/world.ts'
import { ASTRAL_PLANE, describePlane, enterPlane, fightGuardian, PLANE_COUNT } from './planes.ts'
import { challengeGuardian, claimPrize, PRIZES, prizes, retreat, TREASURE } from './treasure.ts'

/** Zamek Pierwszych, do którego prowadzi mapa skarbów. */
const treasureRouter = router({
  overview: page.meta({ at: 'portal' }).query(async ({ ctx }) => {
    const encounter = await getEncounter(ctx.db, ctx.me.id)
    /** Nagrody do wyboru albo null, dopóki Strażnik żyje. */
    return { prizes: encounter?.kind === TREASURE ? prizes() : null, dead: ctx.me.hp <= 0 }
  }),
  fight: action.meta({ at: 'portal' }).mutation(({ ctx }) => challengeGuardian(ctx.actor)),
  retreat: action.meta({ at: 'portal' }).mutation(({ ctx }) => retreat(ctx.actor)),
  claim: action
    .meta({ at: 'portal', during: TREASURE })
    .input(z.object({ prize: z.enum(PRIZES) }))
    .mutation(({ ctx, input }) => claimPrize(ctx.actor, input.prize)),
})

/** Astralne plany, do których prowadzą skompletowane mapy astralne. */
const planeRouter = router({
  overview: page
    .meta({ at: 'astral_plane' })
    .query(async ({ ctx }) => ({ plane: describePlane(await getEncounter(ctx.db, ctx.me.id)) })),
  enter: action
    .meta({ at: 'altara' })
    .input(
      z.object({
        tier: z
          .number()
          .int()
          .min(0)
          .max(PLANE_COUNT - 1),
      }),
    )
    .mutation(({ ctx, input }) => enterPlane(ctx.actor, input.tier)),
  fight: action
    .meta({ at: 'astral_plane', during: ASTRAL_PLANE })
    .mutation(({ ctx }) => fightGuardian(ctx.actor)),
})

export const portalRouter = router({ treasure: treasureRouter, plane: planeRouter })
