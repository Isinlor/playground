import {
  playerTag,
  rules,
  TRIBE_BUILDING_TYPES,
  TRIBE_BUILDINGS,
  type TribeBuildingType,
} from '@orodlin/shared'
import { eq, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { tribeBuildings } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { memberAction, memberPage, permittedAction } from './access.ts'
import { notifyTribe } from './service.ts'
import { payFromTribe, tribeStock } from './stock.ts'

type BuildingRow = typeof tribeBuildings.$inferSelect
const building = z.object({ type: z.enum(TRIBE_BUILDING_TYPES) })

async function buildingsOf(tx: Executor, tribeId: number): Promise<Map<TribeBuildingType, BuildingRow>> {
  const rows = await tx.select().from(tribeBuildings).where(eq(tribeBuildings.tribeId, tribeId))
  return new Map(rows.map((row) => [row.type as TribeBuildingType, row]))
}
const meetsRequirements = (type: TribeBuildingType, owned: Map<TribeBuildingType, BuildingRow>): boolean =>
  Object.entries(TRIBE_BUILDINGS[type].requires).every(
    ([required, level]) => (owned.get(required as TribeBuildingType)?.amount ?? 0) >= level,
  )

/** Warsztat: rozpoczynanie budów i wkładanie w nie energii. */
export const workshopRouter = router({
  overview: memberPage.query(async ({ ctx }) => {
    const { tribeId } = ctx.membership
    const owned = await buildingsOf(ctx.db, tribeId)
    const inProgress = (type: TribeBuildingType) => owned.get(type)?.finished === false
    return {
      canStart: ctx.membership.can('workshopManage'),
      energy: ctx.me.energy,
      stock: await tribeStock(ctx.db, tribeId),
      inProgress: TRIBE_BUILDING_TYPES.filter(inProgress).map((type) => ({
        type,
        level: owned.get(type)!.amount,
        energyNeeded: owned.get(type)!.energyNeeded,
      })),
      available: TRIBE_BUILDING_TYPES.filter(
        (type) =>
          !inProgress(type) &&
          (owned.get(type)?.amount ?? 0) < TRIBE_BUILDINGS[type].max &&
          meetsRequirements(type, owned),
      ).map((type) => ({ type, level: owned.get(type)?.amount ?? 0 })),
    }
  }),

  start: permittedAction('workshopManage')
    .input(building)
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const { tribeId } = membership
      const info = TRIBE_BUILDINGS[input.type]
      const owned = await buildingsOf(tx, tribeId)
      const current = owned.get(input.type)
      if (current && !current.finished) fail('Ta budowa już trwa.')
      if ((current?.amount ?? 0) >= info.max) fail('Nie można zbudować więcej poziomów tego budynku!')
      if (!meetsRequirements(input.type, owned)) fail('Warunki budowy nie są spełnione!')
      await payFromTribe(
        tx,
        tribeId,
        { gold: info.gold, ...info.resources },
        'Nie można rozpocząć budowy, ponieważ brakuje surowców.',
      )
      await tx
        .insert(tribeBuildings)
        .values({ tribeId, type: input.type, energyNeeded: info.energy })
        .onConflictDoUpdate({
          target: [tribeBuildings.tribeId, tribeBuildings.type],
          set: { energyNeeded: info.energy, finished: false },
        })
      await notifyTribe(
        tx,
        tribeId,
        'workshopManage',
        `Gracz ${playerTag(actor)} rozpoczął budowę budynku (${info.label}).`,
      )
      return done(`Rozpocząłeś budowę: ${info.label}.`)
    }),

  /**
   * Każdy klanowicz może pracować; nadmiar energii ponad potrzeby zostaje przy nim. Robotnicy pracują
   * naraz dla wszystkich klanów: ten sam budynek posuwa się (albo kończy) w każdym, który go ma.
   */
  work: memberAction.input(building.extend({ energy: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const { tribeId } = membership
    const info = TRIBE_BUILDINGS[input.type]
    const site = (await buildingsOf(tx, tribeId)).get(input.type)
    if (!site || site.finished) return fail('Ten budynek nie jest w trakcie budowy.')
    if (actor.row.energy < input.energy) fail('Nie masz wystarczającej ilości energii.')
    const finished = input.energy >= site.energyNeeded
    // Praca innych klanów mogła zejść poniżej zera; wtedy wystarczy przyjść i zamknąć budowę.
    const energy = finished ? Math.max(0, site.energyNeeded) : input.energy
    await actor.spendEnergy(energy)
    await tx
      .update(tribeBuildings)
      .set(
        finished
          ? { energyNeeded: 0, finished, amount: sql`${tribeBuildings.amount} + 1` }
          : { energyNeeded: sql`${tribeBuildings.energyNeeded} - ${energy}` },
      )
      .where(eq(tribeBuildings.type, input.type))
    const exp = Math.ceil((energy * actor.row.level) / 3)
    const promotion = await actor.gainExp(exp)
    await notifyTribe(
      tx,
      tribeId,
      'workshopManage',
      `Gracz ${playerTag(actor)} przeznaczył ${energy} energii na budowę budynku (${info.label}).`,
    )
    const parts = [
      `Przeznaczyłeś ${energy} energii na budowę: ${info.label}. Zdobywasz ${exp} PD.`,
      finished ? 'Budowa została ukończona!' : '',
      promotion,
    ]
    return done(parts.filter(Boolean).join(' '))
  }),
})
