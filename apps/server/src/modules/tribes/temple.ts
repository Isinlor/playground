import { and, eq } from 'drizzle-orm'
import { equippedItems, maxManaOf } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { type Player, unvisited } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import { markVisited } from '../../core/visits.ts'
import type { Executor } from '../../db/client.ts'
import { buildingAction, buildingPage } from './access.ts'

/** Znacznik „nieodwiedzone” wraca przy każdym głównym resecie. */
async function manaWaiting(tx: Executor, playerId: number): Promise<boolean> {
  const rows = await tx
    .select({ playerId: unvisited.playerId })
    .from(unvisited)
    .where(and(eq(unvisited.playerId, playerId), eq(unvisited.kind, 'clanTemple')))
  return rows.length > 0
}
const maxMana = async (tx: Executor, player: Player) => maxManaOf(player, await equippedItems(tx, player.id))

/** Świątynia klanowa: raz dziennie przywraca połowę many. */
export const tribeTempleRouter = router({
  overview: buildingPage('temple').query(async ({ ctx }) => ({
    mana: ctx.me.mana,
    maxMana: await maxMana(ctx.db, ctx.me),
    available: await manaWaiting(ctx.db, ctx.me.id),
  })),

  pray: buildingAction('temple').mutation(async ({ ctx }) => {
    const { actor, tx } = ctx
    const max = await maxMana(tx, actor.row)
    if (actor.row.mana >= max) fail('Masz już maksymalną ilość punktów many!')
    if (!(await manaWaiting(tx, actor.id))) fail('Punkty many możesz przywracać tylko raz dziennie!')
    await actor.update({ mana: Math.min(max, actor.row.mana + Math.ceil(max / 2)) })
    await markVisited(tx, actor.id, 'clanTemple')
    return done('Przywróciłeś połowę swoich punktów many.')
  }),
})
