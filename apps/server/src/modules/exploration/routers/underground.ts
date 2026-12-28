import type { Location } from '@orodlin/shared'
import { action, page, router } from '../../../core/trpc.ts'
import { getEncounter } from '../../../core/world.ts'
import { describeMeeting } from '../meeting.ts'
import { DESCENT_ENERGY, exploreSewers, exploreShaft } from '../underground.ts'

const SEWERS = 'altara' satisfies Location
const SHAFT = 'ardulith' satisfies Location

export const sewersRouter = router({
  overview: page.meta({ at: SEWERS }).query(({ ctx }) => ({ energy: ctx.me.energy, cost: DESCENT_ENERGY })),
  explore: action.meta({ at: SEWERS }).mutation(({ ctx }) => exploreSewers(ctx.actor)),
})

export const shaftRouter = router({
  overview: page.meta({ at: SHAFT }).query(async ({ ctx }) => ({
    energy: ctx.me.energy,
    cost: DESCENT_ENERGY,
    meeting: describeMeeting(await getEncounter(ctx.db, ctx.me.id)),
  })),
  explore: action.meta({ at: SHAFT }).mutation(({ ctx }) => exploreShaft(ctx.actor)),
})
