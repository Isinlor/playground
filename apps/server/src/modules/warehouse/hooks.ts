import { desc, lte } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { rng } from '../../core/rng.ts'
import { getSetting, setSetting } from '../../core/settings.ts'
import type { Tx } from '../../db/client.ts'
import { GOODS, HISTORY_DAYS, nextPrice } from './prices.ts'
import { type WarehouseDay, warehouseDays } from './schema.ts'
import { updateGood } from './trade.ts'

/** Co dziesiąty dzień z szansą 1 do 10 przybywa karawana z dalekich krain. */
const CARAVAN_INTERVAL = 10
const CARAVAN_CHANCE = 10

async function caravanArrives(tx: Tx): Promise<boolean> {
  // Główny reset zaczął już nowy dzień, a karawana przyjeżdża na koniec poprzedniego.
  const day = (await getSetting(tx, 'day')) - 1
  return day % CARAVAN_INTERVAL === 0 && rng.int(1, CARAVAN_CHANCE) === CARAVAN_CHANCE
}

/** Karawana wykupuje losową część zapasu, co liczy się jak zakupy graczy. */
async function sellToCaravan(tx: Tx, good: WarehouseDay): Promise<WarehouseDay> {
  const taken = Math.round((good.stock * rng.int(1, 100)) / 100)
  const left = { bought: good.bought + taken, stock: good.stock - taken }
  await updateGood(tx, good, left)
  return { ...good, ...left }
}

/** Zamyka dzień handlu i ustala ceny na następny. Ceny ruszają się dopiero po dziesięciu dniach ery. */
async function openNextDay(tx: Tx): Promise<void> {
  const rows = await tx.select().from(warehouseDays).orderBy(desc(warehouseDays.day)).for('update')
  const histories = GOODS.map(({ resource }) => rows.filter((row) => row.resource === resource))
  const complete = histories.every((history) => history.length === HISTORY_DAYS)
  const caravan = complete && (await caravanArrives(tx))
  await setSetting(tx, 'caravan', caravan)

  for (const [latest, ...older] of histories) {
    const today = caravan ? await sellToCaravan(tx, latest!) : latest!
    await tx.insert(warehouseDays).values({
      day: today.day + 1,
      resource: today.resource,
      price: complete ? nextPrice([today, ...older]) : today.price,
      stock: today.stock,
    })
  }
  const lastDay = Math.max(...rows.map((row) => row.day))
  await tx.delete(warehouseDays).where(lte(warehouseDays.day, lastDay + 1 - HISTORY_DAYS))
}

/** Pierwszy dzień ery: ceny wyjściowe i zapas, z którym skład zaczyna handel. */
async function openWarehouse(tx: Tx): Promise<void> {
  await tx.insert(warehouseDays).values(GOODS.map((good) => ({ day: 1, ...good })))
}

export const hooks: ModuleHooks = {
  seed: openWarehouse,
  daily: openNextDay,
  async newEra(tx) {
    await tx.delete(warehouseDays)
    await openWarehouse(tx)
  },
}
