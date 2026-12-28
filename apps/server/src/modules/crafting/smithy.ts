import { rules } from '@orodlin/shared'
import { z } from 'zod'
import { resourcesOf } from '../../core/actor.ts'
import { action, page, router } from '../../core/trpc.ts'
import { astralProcedures } from './astral.ts'
import { buyPlan, ownedPlan, ownedPlans, planInput, planShop } from './plans.ts'
import { forgeItem, METAL_TRAITS, METALS, type Metal, smithBlueprint, smithEffort } from './smithing.ts'
import { describeWork, findWork } from './works.ts'
import { beginWork, energyPerItem, resumeWork, type Workshop, workName } from './workshop.ts'

const HERE = { at: 'ardulith', alive: true } as const

const smithy: Workshop<Metal> = {
  craft: 'smithy',
  skill: 'smithing',
  skillName: 'kowalstwo',
  effort: smithEffort,
  quality: (_plan, metal) => METAL_TRAITS[metal].quality,
  materials: (_plan, metal) => [metal],
  productName: (plan, metal) => smithBlueprint(plan, metal).name,
  make: forgeItem,
  // Kuźnia liczy tylko wprawę zdobytą wcześniej w tej samej partii.
  specialSkill: (_maker, practice) => practice,
}

export const smithyRouter = router({
  overview: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const plans = await ownedPlans(db, 'smithy', me.id)
    const resources = await resourcesOf(db, me.id)
    return {
      plans: plans.map((plan) => ({
        id: plan.id,
        name: plan.name,
        type: plan.type!,
        level: plan.level,
        bars: plan.materials,
        energy: energyPerItem(smithy, plan),
      })),
      metals: METALS.map((metal) => ({ metal, amount: resources[metal] })),
      energy: me.energy,
      work: describeWork(await findWork(db, me.id, 'smithy'), workName(smithy)),
    }
  }),
  plans: page.meta(HERE).query(({ ctx }) => planShop(ctx.db, 'smithy', ctx.me.id)),
  buyPlan: action
    .meta(HERE)
    .input(planInput)
    .mutation(({ ctx, input }) => buyPlan(ctx.actor, 'smithy', input.planId)),

  forge: action
    .meta(HERE)
    .input(planInput.extend({ metal: z.enum(METALS), energy: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const plan = await ownedPlan(ctx.actor, 'smithy', input.planId)
      return beginWork(ctx.actor, smithy, plan, input.metal, input.energy)
    }),
  resume: action
    .meta(HERE)
    .input(z.object({ energy: rules.amount }))
    .mutation(({ ctx, input }) => resumeWork(ctx.actor, smithy, input.energy)),

  ...astralProcedures(HERE, 'P', 'smithing'),
})
