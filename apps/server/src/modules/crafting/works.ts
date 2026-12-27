import { formatDecimal } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import type { Executor } from '../../db/client.ts'
import { type Craft, type CraftPlan, craftPlans, type UnfinishedWork, unfinishedWorks } from './schema.ts'

export const energyText = (energy: number): string => `${formatDecimal(energy)} energii`

const percentOf = (used: number, needed: number): number => Math.round((used / needed) * 100)
/** Energia ma dwa miejsca po przecinku; zaokrąglenie usuwa błędy zmiennoprzecinkowe. */
const round2 = (value: number): number => Math.round(value * 100) / 100
const ownWork = (playerId: number, craft: Craft) =>
  and(eq(unfinishedWorks.playerId, playerId), eq(unfinishedWorks.craft, craft))

export type Work = UnfinishedWork & { plan: CraftPlan }

export async function findWork(db: Executor, playerId: number, craft: Craft): Promise<Work | null> {
  const [row] = await db
    .select({ work: unfinishedWorks, plan: craftPlans })
    .from(unfinishedWorks)
    .innerJoin(craftPlans, eq(craftPlans.id, unfinishedWorks.planId))
    .where(ownWork(playerId, craft))
  return row ? { ...row.work, plan: row.plan } : null
}

/** Zaczęta praca w postaci potrzebnej stronie warsztatu. */
export const describeWork = (work: Work | null, name: (work: Work) => string) =>
  work && {
    name: name(work),
    percent: percentOf(work.energyUsed, work.energyNeeded),
    energyLeft: round2(work.energyNeeded - work.energyUsed),
  }

export async function requireNoWork(actor: Actor, craft: Craft): Promise<void> {
  if (await findWork(actor.tx, actor.id, craft)) {
    fail('Nie możesz wykonywać nowego przedmiotu, ponieważ pracujesz już nad jednym!')
  }
}

/** Odkłada zaczęty przedmiot na warsztat i zwraca komunikat dla gracza. */
export async function startWork(
  actor: Actor,
  work: Omit<typeof unfinishedWorks.$inferInsert, 'playerId'>,
  name: string,
): Promise<string> {
  await actor.tx.insert(unfinishedWorks).values({ ...work, playerId: actor.id })
  return (
    `Pracowałeś nad [b]${name}[/b], zużywając ${energyText(work.energyUsed)}, ` +
    `i wykonałeś go w ${percentOf(work.energyUsed, work.energyNeeded)} procentach. ` +
    `Aby ukończyć przedmiot, potrzebujesz jeszcze ${energyText(round2(work.energyNeeded - work.energyUsed))}.`
  )
}

/**
 * Wkłada energię w zaczęty przedmiot. Gdy to wystarcza, zdejmuje go z warsztatu
 * i zwraca `finished: true`; losowanie wyniku należy do warsztatu.
 */
export async function continueWork(
  actor: Actor,
  craft: Craft,
  energy: number,
  name: (work: Work) => string,
): Promise<{ finished: true; work: Work } | { finished: false; message: string }> {
  const work = must(await findWork(actor.tx, actor.id, craft), 'Nie wykonujesz takiego przedmiotu!')
  const left = round2(work.energyNeeded - work.energyUsed)
  // Relikty potrzebują ułamkowej energii, a gracz podaje liczbę całkowitą.
  if (energy > Math.ceil(left)) fail('Nie możesz przeznaczyć na przedmiot więcej energii niż trzeba!')
  const spent = Math.min(energy, left)
  await actor.spendEnergy(spent)
  if (spent === left) {
    await actor.tx.delete(unfinishedWorks).where(ownWork(actor.id, craft))
    return { finished: true, work }
  }
  const energyUsed = round2(work.energyUsed + spent)
  await actor.tx.update(unfinishedWorks).set({ energyUsed }).where(ownWork(actor.id, craft))
  return {
    finished: false,
    message:
      `Poświęciłeś na wykonanie [b]${name(work)}[/b] kolejne ${energyText(spent)}. ` +
      `Teraz jest on wykonany w ${percentOf(energyUsed, work.energyNeeded)} procentach. ` +
      `Aby go ukończyć, potrzebujesz ${energyText(round2(left - spent))}.`,
  }
}
