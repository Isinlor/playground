import { formatNumber, rules } from '@orodlin/shared'
import { and, asc, eq, sql } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { done } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { type Craft, type CraftPlan, craftPlans, playerCraftPlans } from './schema.ts'

export const planInput = z.object({ planId: rules.id })

/** Wszystkie plany warsztatu z informacją, czy gracz już je ma. */
export const planShop = (db: Executor, craft: Craft, playerId: number) =>
  db
    .select({
      id: craftPlans.id,
      name: craftPlans.name,
      type: craftPlans.type,
      level: craftPlans.level,
      price: craftPlans.price,
      owned: sql<boolean>`${playerCraftPlans.planId} is not null`,
    })
    .from(craftPlans)
    .leftJoin(
      playerCraftPlans,
      and(eq(playerCraftPlans.planId, craftPlans.id), eq(playerCraftPlans.playerId, playerId)),
    )
    .where(eq(craftPlans.craft, craft))
    .orderBy(asc(craftPlans.level), asc(craftPlans.price))

export async function ownedPlans(db: Executor, craft: Craft, playerId: number): Promise<CraftPlan[]> {
  const rows = await db
    .select({ plan: craftPlans })
    .from(playerCraftPlans)
    .innerJoin(craftPlans, eq(craftPlans.id, playerCraftPlans.planId))
    .where(and(eq(playerCraftPlans.playerId, playerId), eq(craftPlans.craft, craft)))
    .orderBy(asc(craftPlans.level), asc(craftPlans.price))
  return rows.map((row) => row.plan)
}

/** Plan należący do gracza; odmowa, gdy go nie kupił. */
export async function ownedPlan(
  actor: Actor,
  craft: Craft,
  planId: number,
  message = 'Nie masz takiego planu!',
): Promise<CraftPlan> {
  const plans = await ownedPlans(actor.tx, craft, actor.id)
  return must(
    plans.find((plan) => plan.id === planId),
    message,
  )
}

const TEXTS = {
  plan: { owned: 'Masz już taki plan!', missing: 'Nie ma takiego planu.', bought: 'nowy plan przedmiotu' },
  recipe: { owned: 'Masz już taki przepis!', missing: 'Nie ma takiego przepisu.', bought: 'nowy przepis na' },
}

export async function buyPlan(actor: Actor, craft: Craft, planId: number, check?: (plan: CraftPlan) => void) {
  const texts = craft === 'alchemy' ? TEXTS.recipe : TEXTS.plan
  const [found] = await actor.tx
    .select()
    .from(craftPlans)
    .where(and(eq(craftPlans.id, planId), eq(craftPlans.craft, craft)))
  const plan = must(found, texts.missing)
  check?.(plan)
  const added = await actor.tx
    .insert(playerCraftPlans)
    .values({ playerId: actor.id, planId })
    .onConflictDoNothing()
    .returning()
  if (!added.length) fail(texts.owned)
  await actor.pay(plan.price, 'Nie stać cię!')
  return done(
    `Zapłaciłeś [b]${formatNumber(plan.price)}[/b] sztuk złota i kupiłeś za to ${texts.bought}: [b]${plan.name}[/b].`,
  )
}
