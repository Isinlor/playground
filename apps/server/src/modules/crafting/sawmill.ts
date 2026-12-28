import { formatNumber, rules } from '@orodlin/shared'
import { z } from 'zod'
import { resourcesOf } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { astralProcedures } from './astral.ts'
import {
  ARROW_WOODS,
  arrowBlueprint,
  BOW_WOODS,
  type BowWood,
  bowBlueprint,
  carveArrows,
  carveBow,
  WOOD_TRAITS,
} from './fletching.ts'
import { buyPlan, ownedPlan, ownedPlans, planInput, planShop } from './plans.ts'
import { lumberLicences } from './schema.ts'
import { lumberLicence } from './service.ts'
import { describeWork, findWork } from './works.ts'
import { beginWork, energyPerItem, resumeWork, type Workshop, workName } from './workshop.ts'

const HERE = { at: 'altara' } as const
const CRAFTING = { at: 'altara', alive: true } as const

const sawmill: Workshop<BowWood> = {
  craft: 'sawmill',
  skill: 'fletching',
  skillName: 'stolarstwo',
  effort: () => 1,
  quality: (plan, wood) => (plan.type === 'bow' ? WOOD_TRAITS[wood].quality : 0),
  materials: (plan, wood) => (plan.type === 'bow' ? WOOD_TRAITS[wood].woods : ARROW_WOODS),
  productName: (plan, wood) => (plan.type === 'bow' ? bowBlueprint(plan, wood) : arrowBlueprint(plan)).name,
  make: (plan, wood, maker) => (plan.type === 'bow' ? carveBow(plan, wood, maker) : carveArrows(plan, maker)),
  specialSkill: (maker) => maker.skill,
  trimsExcess: true,
}

/** Kolejne licencje kupuje się po kolei; każda pozwala ścinać następny gatunek drzew. */
const LICENCES = [
  {
    name: 'Licencja ucznia drwalskiego',
    bought: 'ucznia drwalskiego',
    tree: 'sosen',
    gold: 1000,
    mithril: 0,
  },
  {
    name: 'Licencja starszego ucznia',
    bought: 'starszego ucznia',
    tree: 'leszczyny',
    gold: 2000,
    mithril: 10,
  },
  { name: 'Licencja eksperta', bought: 'eksperta', tree: 'cisów', gold: 10_000, mithril: 50 },
  { name: 'Licencja mistrza', bought: 'mistrza', tree: 'wiązów', gold: 50_000, mithril: 250 },
] as const

export const sawmillRouter = router({
  overview: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const plans = await ownedPlans(db, 'sawmill', me.id)
    const resources = await resourcesOf(db, me.id)
    return {
      plans: plans.map((plan) => ({
        id: plan.id,
        name: plan.name,
        type: plan.type as 'bow' | 'arrows',
        level: plan.level,
        wood: plan.materials,
        energy: energyPerItem(sawmill, plan),
      })),
      woods: { pine: resources.pine, hazel: resources.hazel, yew: resources.yew, elm: resources.elm },
      /** Z jakiego drewna powstają strzały i poszczególne odmiany łuków. */
      arrows: ARROW_WOODS,
      bows: BOW_WOODS.map((wood) => ({
        wood,
        suffix: WOOD_TRAITS[wood].suffix,
        woods: WOOD_TRAITS[wood].woods,
      })),
      energy: me.energy,
      work: describeWork(await findWork(db, me.id, 'sawmill'), workName(sawmill)),
    }
  }),
  plans: page.meta(HERE).query(({ ctx }) => planShop(ctx.db, 'sawmill', ctx.me.id)),
  buyPlan: action
    .meta(HERE)
    .input(planInput)
    .mutation(({ ctx, input }) => buyPlan(ctx.actor, 'sawmill', input.planId)),

  carve: action
    .meta(CRAFTING)
    .input(planInput.extend({ wood: z.enum(BOW_WOODS).default('hazel'), energy: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const plan = await ownedPlan(ctx.actor, 'sawmill', input.planId)
      return beginWork(ctx.actor, sawmill, plan, input.wood, input.energy)
    }),
  resume: action
    .meta(CRAFTING)
    .input(z.object({ energy: rules.amount }))
    .mutation(({ ctx, input }) => resumeWork(ctx.actor, sawmill, input.energy)),

  licences: page.meta(HERE).query(async ({ ctx }) => {
    const level = await lumberLicence(ctx.db, ctx.me.id)
    return LICENCES.map((licence, index) => ({
      ...licence,
      state: index < level ? ('owned' as const) : index === level ? ('next' as const) : ('locked' as const),
    }))
  }),
  buyLicence: action.meta(HERE).mutation(async ({ ctx: { actor, tx } }) => {
    const level = await lumberLicence(tx, actor.id)
    const licence = LICENCES[level]
    if (!licence) fail('Nie możesz zakupić kolejnych licencji.')
    await actor.pay(licence.gold, 'Nie stać cię!')
    await actor.take('mithril', licence.mithril, 'Nie masz tyle mithrilu.')
    await tx
      .insert(lumberLicences)
      .values({ playerId: actor.id, level: level + 1 })
      .onConflictDoUpdate({ target: lumberLicences.playerId, set: { level: level + 1 } })
    return done(`Kupiłeś licencję ${licence.bought} za ${formatNumber(licence.gold)} sztuk złota.`)
  }),

  ...astralProcedures(HERE, 'P', 'fletching'),
})
