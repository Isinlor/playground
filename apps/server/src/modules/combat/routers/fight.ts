import { rules } from '@orodlin/shared'
import { and, asc, eq, inArray, isNull, ne } from 'drizzle-orm'
import { z } from 'zod'
import { equippedItems } from '../../../core/bonuses.ts'
import { items, potions } from '../../../core/schema.ts'
import { action, page, router } from '../../../core/trpc.ts'
import { enlist } from '../engine.ts'
import { knownBattleSpells, recruit } from '../fighter.ts'
import { actInFight, allowedStances, FIGHT_KIND, getFight, leaveFight } from '../turn-fight.ts'

const target = z.number().int().min(0)
const fightAction = z.discriminatedUnion('type', [
  z.object({
    type: z.literal('attack'),
    target,
    stance: z.enum(['normal', 'defensive', 'aggressive', 'rage']),
  }),
  z.object({ type: z.literal('cast'), target, spellId: rules.id }),
  z.object({ type: z.literal('drink'), potionId: rules.id }),
  z.object({ type: z.literal('reload'), itemId: rules.id }),
  z.object({ type: z.literal('weapon'), itemId: rules.id }),
  z.object({ type: z.literal('rest') }),
  z.object({ type: z.literal('escape') }),
])
const inFight = action.meta({ during: FIGHT_KIND })

export const fightRouter = router({
  /** Trwająca walka turowa i wszystko, co gracz może w niej zrobić; null = z nikim nie walczy. */
  state: page.query(async ({ ctx }) => {
    const { me, db } = ctx
    const fight = await getFight(db, me.id)
    if (!fight) return null
    const { round, rules: fightRules, points, exhaustion, log, result } = fight
    const fighter = enlist(await recruit(db, me))
    const carried = await db
      .select()
      .from(items)
      .where(
        and(
          eq(items.ownerId, me.id),
          eq(items.place, 'backpack'),
          inArray(items.type, ['weapon', 'bow', 'arrows']),
        ),
      )
      .orderBy(asc(items.type), asc(items.name))
    const worn = new Set((await equippedItems(db, me.id)).map(({ type }) => type))
    return {
      round,
      maxRounds: fightRules.maxRounds,
      points,
      exhaustion,
      endurance: fighter.stats.endurance,
      arrows: fighter.gear.arrows?.durability ?? null,
      foes: fight.foes.map(({ name, level, hp, unitHp }, index) => ({
        index,
        name,
        level,
        hp: Math.max(0, hp),
        maxHp: unitHp,
      })),
      log,
      result,
      stances: allowedStances(fighter),
      spells: me.class === 'mage' ? await knownBattleSpells(db, me.id) : [],
      potions: await db
        .select()
        .from(potions)
        .where(and(eq(potions.ownerId, me.id), isNull(potions.marketPrice), ne(potions.type, 'poison')))
        .orderBy(asc(potions.name)),
      quivers: worn.has('bow') && !worn.has('arrows') ? carried.filter(({ type }) => type === 'arrows') : [],
      weapons: carried.filter(({ type }) => type !== 'arrows'),
    }
  }),

  act: inFight
    .input(z.object({ action: fightAction }))
    .mutation(({ ctx, input }) => actInFight(ctx.actor, input.action)),

  leave: inFight.mutation(({ ctx }) => leaveFight(ctx.actor)),
})
