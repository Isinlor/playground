import { z } from 'zod'
import { action, page, router } from '../../../core/trpc.ts'
import { getEncounter } from '../../../core/world.ts'
import { acceptChallenge, answerRiddle, BRIDGE, declineChallenge, describeBridge } from '../bridge.ts'
import {
  describeMeeting,
  fightAtOnce,
  fightTurnByTurn,
  type HuntingGround,
  MEETING,
  runAway,
} from '../meeting.ts'
import { forestOnFire, HUNTING_GROUNDS, STEP_ENERGY, wander } from '../wandering.ts'

export const expeditionRouter = router({
  overview: page.meta({ at: HUNTING_GROUNDS }).query(async ({ ctx }) => {
    const { me, db } = ctx
    const place = me.location as HuntingGround
    const encounter = await getEncounter(db, me.id)
    return {
      place,
      energy: me.energy,
      stepEnergy: STEP_ENERGY,
      dead: me.hp <= 0,
      closed: place === 'forest' && (await forestOnFire(db)),
      meeting: describeMeeting(encounter),
      bridge: describeBridge(encounter, me),
    }
  }),

  wander: action
    .meta({ at: HUNTING_GROUNDS })
    .input(
      z.object({
        energy: z
          .number({ error: 'Podaj, ile energii chcesz przeznaczyć' })
          .positive('Podaj liczbę większą od zera')
          .multipleOf(STEP_ENERGY, 'Każde zwiedzanie kosztuje 0,5 energii')
          .max(10_000, 'Podana liczba jest za duża'),
      }),
    )
    .mutation(({ ctx, input }) => wander(ctx.actor, input.energy)),
})

const facing = action.meta({ during: MEETING })
/** Potwór na drodze: walka turowa, szybka walka albo ucieczka. */
export const meetingRouter = router({
  fight: facing.mutation(({ ctx }) => fightTurnByTurn(ctx.actor)),
  quickFight: facing.mutation(({ ctx }) => fightAtOnce(ctx.actor)),
  run: facing.mutation(({ ctx }) => runAway(ctx.actor)),
})

const onBridge = action.meta({ during: BRIDGE })
export const bridgeRouter = router({
  accept: onBridge.mutation(({ ctx }) => acceptChallenge(ctx.actor)),
  decline: onBridge.mutation(({ ctx }) => declineChallenge(ctx.actor)),
  answer: onBridge
    .input(
      z.object({ answer: z.string().trim().min(1, 'Podaj odpowiedź').max(100, 'Odpowiedź jest za długa') }),
    )
    .mutation(({ ctx, input }) => answerRiddle(ctx.actor, input.answer)),
})
