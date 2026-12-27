import { rules, type Town } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { playerRef } from '../../core/player-ref.ts'
import { players } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { astralMarket } from './astral.ts'
import { itemMarket, ringMarket } from './items.ts'
import { potionMarket } from './potions.ts'
import { herbMarket, mineralMarket } from './resources.ts'
import { type MarketKey, playerOffers, withdrawAllOffers } from './service.ts'

export const marketRouter = router({
  minerals: mineralMarket,
  herbs: herbMarket,
  items: itemMarket,
  potions: potionMarket,
  astral: astralMarket,
  rings: ringMarket,

  /** Miasto decyduje o tym, jak wygląda plac targowy. */
  square: page.meta({ at: 'town' }).query(({ ctx: { me } }) => ({ town: me.location as Town })),

  /** Ile ofert ma gracz na każdym rynku. */
  seller: page
    .meta({ at: 'town' })
    .input(z.object({ playerId: rules.id }))
    .query(async ({ ctx: { db }, input }) => {
      const [player] = await db.select({ id: players.id }).from(players).where(eq(players.id, input.playerId))
      must(player, 'Nie ma takiego gracza.')
      const offers = Object.entries(await playerOffers(db, input.playerId))
      return {
        player: await playerRef(db, input.playerId),
        counts: Object.fromEntries(offers.map(([market, list]) => [market, list.length])) as Record<
          MarketKey,
          number
        >,
      }
    }),

  myOffers: page.meta({ at: 'town' }).query(({ ctx: { db, me } }) => playerOffers(db, me.id)),

  withdrawEverything: action.meta({ at: 'town' }).mutation(async ({ ctx: { actor, tx } }) => {
    if (!(await withdrawAllOffers(tx, actor.id))) fail('Nie masz na rynkach żadnych ofert.')
    return done(`${actor.gendered('Wycofałeś', 'Wycofałaś')} wszystkie swoje oferty z wszystkich rynków.`)
  }),
})
