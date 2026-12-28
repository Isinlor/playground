import { PLACES } from '@orodlin/shared'
import { fail } from '../../../core/errors.ts'
import { action, done, page, router } from '../../../core/trpc.ts'
import { activeEvent } from '../../../core/world.ts'
import type { Executor } from '../../../db/client.ts'
import { healingCost, resurrect } from '../../combat/service.ts'
import type { HuntingGround } from '../meeting.ts'
import { arrive, NEAREST_TOWN } from '../travel.ts'
import { HUNTING_GROUNDS } from '../wandering.ts'

const act = action.meta({ at: HUNTING_GROUNDS })

/** Co stało się z lasem: płonie, jest po pożarze, leżą w nim powalone drzewa albo nic. */
async function forestState(tx: Executor): Promise<'burning' | 'burnt' | 'windfall' | 'calm'> {
  const fire = await activeEvent(tx, 'fire_in_forest')
  if (fire) return fire.main ? 'burning' : 'burnt'
  return (await activeEvent(tx, 'trees_on_ground')) ? 'windfall' : 'calm'
}

export const placeRouter = router({
  overview: page.meta({ at: HUNTING_GROUNDS }).query(async ({ ctx }) => {
    const place = ctx.me.location as HuntingGround
    return {
      place,
      town: NEAREST_TOWN[place],
      forest: place === 'forest' ? await forestState(ctx.db) : null,
      dead: ctx.me.hp <= 0,
      offering: ctx.me.hp <= 0 ? await healingCost(ctx.db, ctx.me) : null,
    }
  }),

  /** Darmowa ścieżka do miasta. Z lasu do Meredith jeździ się ze stajni. */
  walkToTown: act.mutation(async ({ ctx: { actor } }) => {
    actor.requireAlive('Nie możesz podróżować, ponieważ jesteś martwy!')
    const place = actor.row.location as HuntingGround
    if (place === 'forest') fail('Z lasu nie prowadzi do miasta żadna bezpieczna ścieżka.')
    return arrive(actor, NEAREST_TOWN[place], 'Podróż mija ci bez przygód.')
  }),

  /** Dusza zmarłego wraca do miejskiego uzdrowiciela. */
  returnSoul: act.mutation(async ({ ctx: { actor } }) => {
    if (actor.alive) fail('Nie potrzebujesz wskrzeszenia!')
    const town = NEAREST_TOWN[actor.row.location as HuntingGround]
    await actor.update({ location: town })
    const name = { altara: 'Meredith', ardulith: 'Agarakar', town3: 'Pirackiej Przystani' }[town]
    const dead = actor.gendered('martwy', 'martwa')
    return done(`Ponieważ jesteś ${dead}, twa dusza podąża z powrotem do szpitala w ${name}.`, {
      tone: 'info',
      goto: PLACES.hospital.path,
    })
  }),

  /** Pustelnik składa ofiarę z sakwy zmarłego i skrapia go pobłogosławioną wodą. */
  resurrect: act.mutation(async ({ ctx }) => done(await resurrect(ctx.actor))),
})
