import { and, asc, eq, inArray } from 'drizzle-orm'
import { addItem, type NewItem, type StackKey, sameItem } from '../../core/inventory.ts'
import { type Item, items } from '../../core/schema.ts'
import type { Tx } from '../../db/client.ts'

/** Ile strzał mieści pełny kołczan. */
export const QUIVER = 35

/** Strzały są tego samego rodzaju, jeśli różni je tylko liczba sztuk w kołczanie. */
export const sameArrows = (a: NewItem, b: NewItem, ignoring: readonly StackKey[] = []): boolean =>
  sameItem(a, b, ['durability', ...ignoring])

export const countArrows = (quivers: readonly Pick<Item, 'amount' | 'durability'>[]): number =>
  quivers.reduce((sum, row) => sum + row.amount * row.durability, 0)

export async function spareArrows(
  tx: Tx,
  ownerId: number,
  like: NewItem,
  ignoring?: readonly StackKey[],
): Promise<Item[]> {
  const rows = await tx
    .select()
    .from(items)
    .where(and(eq(items.ownerId, ownerId), eq(items.place, 'backpack'), eq(items.type, 'arrows')))
    .orderBy(asc(items.id))
    .for('update')
  return rows.filter((row) => sameArrows(row, like, ignoring))
}

/**
 * Dokłada strzały do plecaka: wszystkie takie same trafiają do pełnych kołczanów, a reszta do jednego
 * napoczętego. Cechy, które mogą się różnić (`ignoring`), przejmują od strzał już leżących w plecaku.
 */
export async function addArrows(
  tx: Tx,
  ownerId: number,
  spec: NewItem,
  count: number,
  ignoring?: readonly StackKey[],
): Promise<void> {
  const spare = await spareArrows(tx, ownerId, spec, ignoring)
  if (spare.length) {
    await tx.delete(items).where(
      inArray(
        items.id,
        spare.map((row) => row.id),
      ),
    )
  }
  const like = {
    ...spec,
    ...Object.fromEntries((ignoring ?? []).map((key) => [key, (spare[0] ?? spec)[key]])),
  }
  const total = countArrows(spare) + count
  const full = Math.floor(total / QUIVER)
  const rest = total % QUIVER
  if (full) await addItem(tx, { ownerId }, { ...like, durability: QUIVER }, { amount: full })
  if (rest) await addItem(tx, { ownerId }, { ...like, durability: rest })
}

/** Wyjmuje z plecaka jeden kołczan takich strzał, najpełniejszy, jaki się da. Zwraca liczbę strzał. */
export async function takeQuiver(tx: Tx, ownerId: number, spec: NewItem): Promise<number> {
  const count = Math.min(QUIVER, countArrows(await spareArrows(tx, ownerId, spec)))
  await addArrows(tx, ownerId, spec, -count)
  return count
}
