import { formatDecimal, formatNumber, type Resource, rules } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { resourcesOf } from '../../core/actor.ts'
import { useSkill } from '../../core/bonuses.ts'
import { must } from '../../core/errors.ts'
import { addPotion, potionSpec } from '../../core/inventory.ts'
import { potionCatalog } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { astralProcedures } from './astral.ts'
import { type Brew, brewEnergy, brewPotion } from './brewing.ts'
import { buyPlan, ownedPlan, ownedPlans, planInput, planShop } from './plans.ts'

const HERE = { at: 'altara' } as const
const SKILL_PER_ENERGY = 0.01

/** Łączy identyczne mikstury w jeden wpis. */
function mergeBrews(brews: readonly Brew[]): Brew[] {
  const merged = new Map<string, Brew>()
  for (const brew of brews) {
    const key = `${brew.potion.name}:${brew.potion.power}`
    const known = merged.get(key)
    if (known) known.amount += brew.amount
    else merged.set(key, { ...brew })
  }
  return [...merged.values()]
}

export const alchemyRouter = router({
  overview: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const recipes = await ownedPlans(db, 'alchemy', me.id)
    const { illani, illanias, nutari, dynallca } = await resourcesOf(db, me.id)
    return {
      recipes: recipes.map((recipe) => ({
        id: recipe.id,
        name: recipe.name,
        level: recipe.level,
        herbs: recipe.herbs,
        energy: brewEnergy(recipe.level),
      })),
      herbs: { illani, illanias, nutari, dynallca },
      energy: me.energy,
    }
  }),
  recipes: page.meta(HERE).query(({ ctx }) => planShop(ctx.db, 'alchemy', ctx.me.id)),
  buyRecipe: action
    .meta(HERE)
    .input(planInput)
    .mutation(({ ctx, input }) => buyPlan(ctx.actor, 'alchemy', input.planId)),

  brew: action
    .meta({ ...HERE, alive: true })
    .input(planInput.extend({ amount: rules.amount }))
    .mutation(async ({ ctx: { actor, tx }, input: { planId, amount } }) => {
      const plan = await ownedPlan(actor, 'alchemy', planId, 'Nie masz takiego przepisu.')
      const energy = Math.round(brewEnergy(plan.level) * amount * 100) / 100
      await actor.spendEnergy(energy, 'Nie masz tyle energii!')
      for (const [herb, needed] of Object.entries(plan.herbs) as [Resource, number][]) {
        await actor.take(herb, needed * amount, 'Nie masz tylu ziół!')
      }
      const [found] = await tx.select().from(potionCatalog).where(eq(potionCatalog.name, plan.name))
      const recipe = { level: plan.level, potion: potionSpec(must(found)) }
      const { level, class: characterClass } = actor.row
      const artisan = characterClass === 'artisan'
      const alchemist = { artisan, level, stats: actor.row, skill: await useSkill(actor, 'alchemy') }

      const brews = Array.from({ length: amount }, () => brewPotion(recipe, alchemist))
      const potions = mergeBrews(brews)
      for (const { potion, amount: made } of potions) {
        await addPotion(tx, { ownerId: actor.id }, potion, made)
      }
      const factor = artisan ? 2 : 1
      const exp = Math.round(brews.reduce((sum, brew) => sum + brew.exp, 0) * factor)
      const skill = Math.round(energy * SKILL_PER_ENERGY * factor * 1000) / 1000
      await actor.raise('alchemy', skill)
      const levelUp = await actor.gainExp(exp)
      const list = potions
        .map((made) => `[b]${made.potion.name}[/b] (+${made.potion.power}) × ${formatNumber(made.amount)}`)
        .join(', ')
      return done(
        `Wykonałeś: ${list}. Zdobywasz [b]${formatNumber(exp)}[/b] PD oraz [b]${formatDecimal(skill)}[/b] ` +
          `poziomu w umiejętności alchemia. ${levelUp}`.trim(),
      )
    }),

  ...astralProcedures(HERE, 'R', 'alchemy'),
})
