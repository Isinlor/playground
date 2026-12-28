import { and, eq } from 'drizzle-orm'
import { equippedItems } from '../../core/bonuses.ts'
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
/** Świątynia dolicza każdemu szatę i oba pierścienie, nawet takie, które nie wzmacniają umysłu. */
async function templeMana(tx: Executor, player: Player): Promise<number> {
  const equipped = await equippedItems(tx, player.id)
  const power = (type: 'ring' | 'cape') =>
    equipped.filter((item) => item.type === type).reduce((sum, item) => sum + item.power, 0)
  return (player.intelligence + player.willpower + power('ring')) * (1 + power('cape') / 100)
}

/** Świątynia klanowa: raz dziennie przywraca połowę many. */
export const tribeTempleRouter = router({
  overview: buildingPage('temple').query(async ({ ctx }) => ({
    mana: ctx.me.mana,
    maxMana: Math.round(await templeMana(ctx.db, ctx.me)),
    available: await manaWaiting(ctx.db, ctx.me.id),
  })),

  pray: buildingAction('temple').mutation(async ({ ctx }) => {
    const { actor, tx } = ctx
    const max = await templeMana(tx, actor.row)
    if (actor.row.mana >= max) fail('Masz już maksymalną ilość punktów many!')
    if (!(await manaWaiting(tx, actor.id))) fail('Punkty many możesz przywracać tylko raz dziennie!')
    await actor.update({ mana: Math.round(actor.row.mana < max / 2 ? actor.row.mana + max / 2 : max) })
    await markVisited(tx, actor.id, 'clanTemple')
    return done('Przywróciłeś połowę swoich punktów many.')
  }),
})
