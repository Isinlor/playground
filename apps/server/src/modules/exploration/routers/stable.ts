import { LOCATION_PATHS } from '@orodlin/shared'
import { z } from 'zod'
import { fail } from '../../../core/errors.ts'
import { action, done, page, router } from '../../../core/trpc.ts'
import { openPlanes } from '../../portal/planes.ts'
import { mayMeetGuardian, PORTAL_MAP_PIECES } from '../../portal/service.ts'
import { departures, MEANS, STOPS, travel } from '../travel.ts'

export const stableRouter = router({
  overview: page.meta({ at: [...STOPS, 'travel'] }).query(async ({ ctx }) => {
    const { me, db, permissions } = ctx
    const inCapital = me.location === 'altara'
    return {
      location: me.location,
      dead: me.hp <= 0,
      energy: me.energy,
      gold: me.gold,
      departures: departures(me.location),
      /** Starzec przenosi do zamku Pierwszych tego, kto złożył mapę skarbów. */
      oldMan: inCapital && (await mayMeetGuardian(db, me, permissions)),
      planes: inCapital ? await openPlanes(db, me.id) : [],
    }
  }),

  travel: action
    .meta({ at: STOPS })
    .input(z.object({ to: z.enum(STOPS), means: z.enum(MEANS) }))
    .mutation(({ ctx, input }) => travel(ctx.actor, input.to, input.means)),

  followOldMan: action.meta({ at: 'altara' }).mutation(async ({ ctx }) => {
    const { actor, tx, permissions } = ctx
    actor.requireAlive('Nie możesz podróżować, ponieważ jesteś martwy!')
    if (!(await mayMeetGuardian(tx, actor.row, permissions))) fail('Nikt na ciebie nie czeka.')
    await actor.update({ mapPieces: actor.row.mapPieces - PORTAL_MAP_PIECES, location: 'portal' })
    return done(
      'Starzec zamyka oczy i bezgłośnie zaczyna wymawiać jakieś zaklęcie, kreśląc rękami w powietrzu dziwne ' +
        'wzory. Nagle tuż przed tobą otwiera się zielony portal. Starzec patrzy na ciebie i mówi: [i]Ruszaj więc ' +
        'po swoje przeznaczenie i niech szczęście ci sprzyja.[/i] Niepewnie przechodzisz przez portal.',
      { goto: LOCATION_PATHS.portal },
    )
  }),
})
