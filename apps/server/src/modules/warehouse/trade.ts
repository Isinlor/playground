import { formatNumber, plural, RESOURCE_GENITIVE, type Resource } from '@orodlin/shared'
import { and, desc, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { goldPrices } from './prices.ts'
import { type WarehouseDay, warehouseDays } from './schema.ts'

/** Pierwszy dzień ery, a tym towarem nikt jeszcze nie handlował. */
export const untouchedStart = ({ day, sold, bought }: WarehouseDay): boolean =>
  day === 1 && sold + bought === 0

/** Dzisiejszy stan i ceny wszystkich towarów. */
export const today = (tx: Executor): Promise<WarehouseDay[]> =>
  tx
    .selectDistinctOn([warehouseDays.resource])
    .from(warehouseDays)
    .orderBy(warehouseDays.resource, desc(warehouseDays.day))

/** Historia towaru od najnowszego dnia. */
export const historyOf = (tx: Executor, resource: Resource): Promise<WarehouseDay[]> =>
  tx.select().from(warehouseDays).where(eq(warehouseDays.resource, resource)).orderBy(desc(warehouseDays.day))

async function lockGood(tx: Tx, resource: Resource): Promise<WarehouseDay> {
  const [row] = await tx
    .select()
    .from(warehouseDays)
    .where(eq(warehouseDays.resource, resource))
    .orderBy(desc(warehouseDays.day))
    .limit(1)
    .for('update')
  return must(row, 'Magazyn nie handluje tym towarem.')
}

export const updateGood = (tx: Tx, { resource, day }: WarehouseDay, patch: Partial<WarehouseDay>) =>
  tx
    .update(warehouseDays)
    .set(patch)
    .where(and(eq(warehouseDays.resource, resource), eq(warehouseDays.day, day)))

const deal = (amount: number, resource: Resource, gold: number) =>
  `${formatNumber(amount)} ${plural(amount, 'sztukę', 'sztuki', 'sztuk')} ${RESOURCE_GENITIVE[resource]} za ` +
  `${formatNumber(gold)} ${plural(gold, 'sztukę', 'sztuki', 'sztuk')} złota.`

/** Gracz sprzedaje magazynowi; gdy poda za dużo, sprzedaje wszystko, co ma. */
export async function sellToWarehouse(actor: Actor, resource: Resource, wanted: number): Promise<string> {
  const amount = Math.min(wanted, await actor.amountOf(resource))
  if (!amount) fail(`Nie masz ani jednej sztuki ${RESOURCE_GENITIVE[resource]}!`)
  const good = await lockGood(actor.tx, resource)
  const gold = amount * goldPrices(good.price).sell
  await actor.take(resource, amount)
  await actor.earn(gold)
  // Pierwsza dostawa towaru w pierwszym dniu ery zastępuje zapas początkowy, zamiast go powiększyć.
  await updateGood(actor.tx, good, {
    sold: good.sold + amount,
    stock: untouchedStart(good) ? amount : good.stock + amount,
  })
  return `Sprzedałeś ${deal(amount, resource, gold)}`
}

/** Gracz kupuje z magazynu; gdy poda za dużo, dostaje tyle, ile jest i na ile go stać. */
export async function buyFromWarehouse(actor: Actor, resource: Resource, wanted: number): Promise<string> {
  const good = await lockGood(actor.tx, resource)
  if (!good.stock) fail(`W magazynie nie ma ani jednej sztuki ${RESOURCE_GENITIVE[resource]}!`)
  const price = goldPrices(good.price).buy
  const amount = Math.min(wanted, good.stock, Math.floor(actor.row.gold / price))
  if (!amount) fail('Nie masz tylu sztuk złota przy sobie!')
  await actor.pay(amount * price)
  await actor.give(resource, amount)
  await updateGood(actor.tx, good, { bought: good.bought + amount, stock: good.stock - amount })
  return `Kupiłeś ${deal(amount, resource, amount * price)}`
}
