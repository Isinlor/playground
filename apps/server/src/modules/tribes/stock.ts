import { formatNumber, RESOURCE_LABELS, RESOURCES, type Resource } from '@orodlin/shared'
import { and, eq, gte, sql } from 'drizzle-orm'
import { fail } from '../../core/errors.ts'
import { tribeResources, tribes } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'

export type TribeGoods = 'gold' | Resource
export const TRIBE_GOODS = ['gold', ...RESOURCES] as const

/** Cały majątek klanu: złoto i surowce, z zerami dla brakujących. */
export async function tribeStock(tx: Executor, tribeId: number): Promise<Record<TribeGoods, number>> {
  const stock = Object.fromEntries(TRIBE_GOODS.map((key) => [key, 0])) as Record<TribeGoods, number>
  const [tribe] = await tx.select({ gold: tribes.gold }).from(tribes).where(eq(tribes.id, tribeId))
  stock.gold = tribe?.gold ?? 0
  const rows = await tx.select().from(tribeResources).where(eq(tribeResources.tribeId, tribeId))
  for (const row of rows) stock[row.resource] = row.amount
  return stock
}

export async function giveToTribe(tx: Executor, tribeId: number, goods: TribeGoods, amount: number) {
  if (amount <= 0) return
  if (goods === 'gold') {
    await tx
      .update(tribes)
      .set({ gold: sql`${tribes.gold} + ${amount}` })
      .where(eq(tribes.id, tribeId))
    return
  }
  await tx
    .insert(tribeResources)
    .values({ tribeId, resource: goods, amount })
    .onConflictDoUpdate({
      target: [tribeResources.tribeId, tribeResources.resource],
      set: { amount: sql`${tribeResources.amount} + excluded.amount` },
    })
}

/** Zdejmuje dobro ze stanu klanu; zwraca false, gdy klan ma go za mało. */
export async function takeFromTribe(
  tx: Executor,
  tribeId: number,
  goods: TribeGoods,
  amount: number,
): Promise<boolean> {
  if (amount <= 0) return true
  const rows =
    goods === 'gold'
      ? await tx
          .update(tribes)
          .set({ gold: sql`${tribes.gold} - ${amount}` })
          .where(and(eq(tribes.id, tribeId), gte(tribes.gold, amount)))
          .returning({ id: tribes.id })
      : await tx
          .update(tribeResources)
          .set({ amount: sql`${tribeResources.amount} - ${amount}` })
          .where(
            and(
              eq(tribeResources.tribeId, tribeId),
              eq(tribeResources.resource, goods),
              gte(tribeResources.amount, amount),
            ),
          )
          .returning({ id: tribeResources.tribeId })
  return rows.length > 0
}

export type TribeCost = Partial<Record<TribeGoods, number>>
export const costEntries = (cost: TribeCost) => Object.entries(cost) as [TribeGoods, number][]

/** Klan płaci wszystko naraz; brak czegokolwiek przerywa akcję (i wycofuje transakcję). */
export async function payFromTribe(tx: Executor, tribeId: number, cost: TribeCost, message: string) {
  for (const [goods, amount] of costEntries(cost)) {
    if (!(await takeFromTribe(tx, tribeId, goods, amount))) fail(message)
  }
}

export const goodsLabel = (goods: TribeGoods): string => (goods === 'gold' ? 'Złoto' : RESOURCE_LABELS[goods])
/** Np. „Złoto: 1 000, Mithril: 10”. */
export const describeGoods = (cost: TribeCost): string =>
  costEntries(cost)
    .filter(([, amount]) => amount > 0)
    .map(([goods, amount]) => `${goodsLabel(goods)}: ${formatNumber(amount)}`)
    .join(', ')
