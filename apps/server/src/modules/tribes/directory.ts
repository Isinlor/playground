import {
  ALL_TRIBE_GRANTS,
  astralMachineStage,
  formatNumber,
  playerTag,
  rules,
  STARTING_TRIBE_BUILDINGS,
  TRIBE_TAG_LENGTH,
  tribeFoundingPrice,
  tribeLink,
} from '@orodlin/shared'
import { and, asc, count, eq, ne, sql } from 'drizzle-orm'
import { z } from 'zod'
import { playerTopic, publish } from '../../core/bus.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { DEAD_SOUL, playerRefs } from '../../core/player-ref.ts'
import { tribeBuildings, tribeMembers, tribeRanks, tribes } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { tribesAction, tribesPage } from './access.ts'
import { tribeAstral } from './schema.ts'
import { activeMemberIds } from './service.ts'

export const tribeName = rules.text(40, 'Nazwa klanu')
/** Klan może obyć się bez tagu, byle inny klan nie był już bez niego. */
export const tribeTag = z.string().trim().max(TRIBE_TAG_LENGTH, 'Tag klanowy jest zbyt długi')
const NO_SUCH_TRIBE = 'Nie ma takiego klanu.'

async function tribeCount(tx: Executor): Promise<number> {
  const [row] = await tx.select({ total: count() }).from(tribes)
  return row!.total
}

/** Jedna blokada dla wszystkich zmian nazw i tagów, żeby dwa klany nie zajęły tego samego naraz. */
export const lockTribeNames = (tx: Tx) =>
  tx.execute(sql`select pg_advisory_xact_lock(hashtext('tribe-names'))`)

export async function requireFreeTag(tx: Executor, tag: string, exceptTribeId = 0): Promise<void> {
  const [taken] = await tx
    .select({ id: tribes.id })
    .from(tribes)
    .where(and(eq(sql`lower(${tribes.tag})`, tag.toLowerCase()), ne(tribes.id, exceptTribeId)))
  if (taken) fail('Ten tag jest już używany przez inny klan!')
}
async function requireFreeName(tx: Executor, name: string): Promise<void> {
  const [taken] = await tx
    .select({ id: tribes.id })
    .from(tribes)
    .where(eq(sql`lower(${tribes.name})`, name.toLowerCase()))
  if (taken) fail('Podana nazwa klanu jest już zajęta.')
}

/** Klan, do którego gracz należy albo o którego przyjęcie się ubiega. */
async function affiliation(tx: Executor, playerId: number) {
  const [row] = await tx
    .select({ id: tribes.id, name: tribes.name, active: tribeMembers.active })
    .from(tribeMembers)
    .innerJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
    .where(eq(tribeMembers.playerId, playerId))
  return row ?? null
}

/** Klany widziane z zewnątrz: lista, strona publiczna, zakładanie i podania. */
export const directoryRouter = router({
  list: tribesPage.query(async ({ ctx }) => ({
    tribes: await ctx.db
      .select({ id: tribes.id, name: tribes.name, tag: tribes.tag, members: count(tribeMembers.playerId) })
      .from(tribes)
      .leftJoin(tribeMembers, and(eq(tribeMembers.tribeId, tribes.id), eq(tribeMembers.active, true)))
      .groupBy(tribes.id)
      .orderBy(asc(tribes.id)),
    affiliation: await affiliation(ctx.db, ctx.me.id),
    price: tribeFoundingPrice(await tribeCount(ctx.db)),
    gold: ctx.me.gold,
  })),

  view: tribesPage.input(z.object({ id: rules.id })).query(async ({ ctx, input }) => {
    const [found] = await ctx.db
      .select({ tribe: tribes, machineUsed: tribeAstral.machineUsed })
      .from(tribes)
      .leftJoin(tribeAstral, eq(tribeAstral.tribeId, tribes.id))
      .where(eq(tribes.id, input.id))
    const { tribe, machineUsed } = must(found, NO_SUCH_TRIBE)
    const memberIds = await activeMemberIds(ctx.db, tribe.id)
    const refs = await playerRefs(ctx.db, [tribe.ownerId, ...memberIds])
    return {
      id: tribe.id,
      name: tribe.name,
      tag: tribe.tag,
      logo: tribe.logo,
      website: tribe.website,
      publicMessage: tribe.publicMessage,
      wins: tribe.wins,
      losses: tribe.losses,
      owner: refs.get(tribe.ownerId) ?? DEAD_SOUL,
      members: memberIds.map((id) => refs.get(id)!),
      machineStage: astralMachineStage(machineUsed ?? 0),
      affiliation: await affiliation(ctx.db, ctx.me.id),
    }
  }),

  found: tribesAction.input(z.object({ name: tribeName, tag: tribeTag })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const current = await affiliation(tx, actor.id)
    if (current?.active) fail('Nie możesz zakładać klanu, ponieważ jesteś już w innym.')
    if (current) fail('Najpierw wycofaj swoje podanie do klanu.')
    await lockTribeNames(tx)
    const price = tribeFoundingPrice(await tribeCount(tx))
    if (actor.row.gold < price) fail('Nie masz wystarczającej ilości pieniędzy.')
    await requireFreeName(tx, input.name)
    await requireFreeTag(tx, input.tag)
    await actor.pay(price)
    const [tribe] = await tx
      .insert(tribes)
      .values({ ...input, ownerId: actor.id })
      .returning()
    const tribeId = tribe!.id
    await tx
      .insert(tribeBuildings)
      .values(STARTING_TRIBE_BUILDINGS.map((type) => ({ tribeId, type, amount: 1, finished: true })))
    const [rank] = await tx
      .insert(tribeRanks)
      .values({ tribeId, name: 'Założyciel', permissions: ALL_TRIBE_GRANTS })
      .returning()
    await tx.insert(tribeMembers).values({ playerId: actor.id, tribeId, rankId: rank!.id, active: true })
    return done(`Założyłeś klan ${tribeLink(tribe!)} za ${formatNumber(price)} sztuk złota.`, {
      goto: '/moj-klan',
    })
  }),

  join: tribesAction
    .input(z.object({ tribeId: rules.id, petition: z.string().trim().max(500).default('') }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      if (await affiliation(tx, actor.id)) fail('Jesteś już w klanie lub złożyłeś wcześniej podanie.')
      const [tribe] = await tx
        .select({ id: tribes.id, name: tribes.name, ownerId: tribes.ownerId })
        .from(tribes)
        .where(eq(tribes.id, input.tribeId))
        .for('share')
      const { ownerId, name, id } = must(tribe, NO_SUCH_TRIBE)
      await tx.insert(tribeMembers).values({ playerId: actor.id, tribeId: id, petition: input.petition })
      await addLog(tx, ownerId, `Gracz ${playerTag(actor)} wysłał zgłoszenie do Twojego klanu.`, 'tribe')
      await publish(tx, playerTopic(ownerId), 'tribes')
      return done(`Wysłałeś zgłoszenie do klanu ${tribeLink({ id, name })}.`)
    }),

  withdrawPetition: tribesAction.mutation(async ({ ctx }) => {
    const rows = await ctx.tx
      .delete(tribeMembers)
      .where(and(eq(tribeMembers.playerId, ctx.actor.id), eq(tribeMembers.active, false)))
      .returning()
    if (!rows.length) fail('Nie złożyłeś podania do żadnego klanu.')
    return done(
      'Wycofałeś swoje podanie do klanu. Teraz możesz założyć nowy klan lub ubiegać się o przyłączenie do innego.',
    )
  }),
})
