import { escapeBBCode } from '@orodlin/shared'
import { and, asc, desc, eq, getTableColumns, inArray, sql } from 'drizzle-orm'
import { fail, must } from '../../core/errors.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { ASSASSINATION_LOSS, type NewCore, wildCore } from './formulas.ts'
import { coreSpecies, cores } from './schema.ts'

/** Chowaniec razem z danymi swojego gatunku. */
const columns = {
  ...getTableColumns(cores),
  species: coreSpecies.name,
  arena: coreSpecies.arena,
  tier: coreSpecies.tier,
  maturity: coreSpecies.maturity,
  talents: coreSpecies.talents,
}
export const selectCores = (tx: Executor) =>
  tx.select(columns).from(cores).innerJoin(coreSpecies, eq(coreSpecies.id, cores.speciesId)).$dynamic()
export type Core = Awaited<ReturnType<typeof selectCores>>[number]

/** „Burek (Wilk)” albo samo „Wilk”, gdy chowaniec nie ma imienia. */
export const coreLabel = (core: Pick<Core, 'name' | 'species'>): string =>
  core.name ? `${core.name} (${core.species})` : core.species
/** Nazwa do dziennika i komunikatów. */
export const coreTag = (core: Pick<Core, 'name' | 'species'>): string =>
  `[b]${escapeBBCode(coreLabel(core))}[/b]`

/** Blokuje chowańce w stałej kolejności, co zapobiega zakleszczeniom. */
export async function lockCores(tx: Tx, ids: readonly number[]): Promise<Map<number, Core>> {
  if (!ids.length) return new Map()
  const rows = await selectCores(tx)
    .where(inArray(cores.id, [...ids]))
    .orderBy(asc(cores.id))
    .for('update', { of: cores })
  return new Map(rows.map((core) => [core.id, core]))
}

export async function addCore(tx: Tx, ownerId: number, core: NewCore): Promise<void> {
  await tx.insert(cores).values({ ownerId, ...core })
}

/** Daje graczowi dzikiego chowańca podanego gatunku; zwraca nazwę gatunku. */
export async function giveWildCore(tx: Tx, ownerId: number, speciesId: number): Promise<string> {
  const [species] = await tx.select().from(coreSpecies).where(eq(coreSpecies.id, speciesId))
  await addCore(tx, ownerId, wildCore(must(species, 'Nie ma takiego gatunku chowańca.')))
  return species!.name
}

const reduced = (
  column: (typeof cores)[keyof typeof cores & ('attack' | 'defence' | 'speed' | 'maxHp')],
  by: number,
) => sql`round((${column} * ${1 - by}::float8)::numeric, 3)::float8`

/** Choroba lub uraz: zmniejsza atak, obronę i szybkość o podaną część (0.05 = 5%). */
export async function weakenCore(tx: Tx, coreId: number, by: number): Promise<void> {
  await tx
    .update(cores)
    .set({
      attack: reduced(cores.attack, by),
      defence: reduced(cores.defence, by),
      speed: reduced(cores.speed, by),
    })
    .where(eq(cores.id, coreId))
}

/** Wszystkie chowańce w krainie: numer chowańca → numer właściciela. */
export async function coreOwners(tx: Executor): Promise<Map<number, number>> {
  const rows = await tx.select({ id: cores.id, ownerId: cores.ownerId }).from(cores)
  return new Map(rows.map(({ id, ownerId }) => [id, ownerId]))
}

/** Skrytobójstwo: chowaniec ginie, traci 2,5% wszystkich cech i znika z rynku, ale zostaje na arenie. */
export async function killCore(tx: Tx, core: Pick<Core, 'id' | 'status'>): Promise<void> {
  await weakenCore(tx, core.id, ASSASSINATION_LOSS)
  await tx
    .update(cores)
    .set({
      hp: 0,
      maxHp: reduced(cores.maxHp, ASSASSINATION_LOSS),
      ...(core.status === 'market' ? { status: 'idle', price: null } : {}),
    })
    .where(eq(cores.id, core.id))
}

const onMarket = (ownerId: number) => and(eq(cores.ownerId, ownerId), eq(cores.status, 'market'))
/** Chowańce, które gracz wystawił na sprzedaż, od najnowszego. */
export const coreOffersOf = (tx: Executor, ownerId: number): Promise<Core[]> =>
  selectCores(tx).where(onMarket(ownerId)).orderBy(desc(cores.id))
/** Zdejmuje z rynku wszystkie chowańce gracza; zwraca ich liczbę. */
export async function withdrawCores(tx: Tx, ownerId: number): Promise<number> {
  const withdrawn = await tx
    .update(cores)
    .set({ status: 'idle', price: null })
    .where(onMarket(ownerId))
    .returning({ id: cores.id })
  return withdrawn.length
}

/** Przenosi chowańca właściciela do strażnicy, skąd nie może walczyć, trenować ani zmienić właściciela. */
export async function stationCore(tx: Tx, ownerId: number, coreId: number): Promise<Core> {
  const core = (await lockCores(tx, [coreId])).get(coreId)
  if (core?.ownerId !== ownerId) fail('To nie Twój chowaniec!')
  if (core.status === 'outpost') fail('Ten chowaniec znajduje się aktualnie w Strażnicy!')
  if (core.status === 'market') fail('Ten chowaniec jest wystawiony na sprzedaż.')
  await tx.update(cores).set({ status: 'outpost' }).where(eq(cores.id, coreId))
  return core
}
/** Odsyła chowańca ze strażnicy z powrotem na polanę. */
export async function recallCore(tx: Tx, coreId: number): Promise<void> {
  await tx.update(cores).set({ status: 'idle' }).where(eq(cores.id, coreId))
}
/** Chowańce polegli w obronie strażnicy przepadają na zawsze. */
export async function removeCores(tx: Tx, coreIds: readonly number[]): Promise<void> {
  if (coreIds.length) await tx.delete(cores).where(inArray(cores.id, [...coreIds]))
}
