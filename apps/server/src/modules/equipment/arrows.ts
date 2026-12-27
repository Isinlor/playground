import { isDeepStrictEqual } from 'node:util'
import { and, eq, inArray } from 'drizzle-orm'
import { addItem, itemSpec, type NewItem } from '../../core/inventory.ts'
import { items } from '../../core/schema.ts'
import type { Tx } from '../../db/client.ts'

/** Ile strzał mieści pełny kołczan. */
export const QUIVER = 35

/** Strzały są tego samego rodzaju, jeśli różni je tylko liczba sztuk w kołczanie. */
export const sameArrows = (a: NewItem, b: NewItem): boolean =>
  isDeepStrictEqual({ ...itemSpec(a), durability: 0 }, { ...itemSpec(b), durability: 0 })

export async function spareArrows(tx: Tx, ownerId: number, like: NewItem) {
  const rows = await tx
    .select()
    .from(items)
    .where(and(eq(items.ownerId, ownerId), eq(items.place, 'backpack'), eq(items.type, 'arrows')))
    .for('update')
  return rows.filter((row) => sameArrows(row, like))
}

/**
 * Dokłada strzały do plecaka: wszystkie identyczne trafiają do pełnych kołczanów,
 * a reszta do jednego napoczętego.
 */
export async function addArrows(tx: Tx, ownerId: number, spec: NewItem, count: number): Promise<void> {
  const spare = await spareArrows(tx, ownerId, spec)
  if (spare.length) {
    await tx.delete(items).where(
      inArray(
        items.id,
        spare.map((row) => row.id),
      ),
    )
  }
  const total = spare.reduce((sum, row) => sum + row.amount * row.durability, count)
  const full = Math.floor(total / QUIVER)
  const rest = total % QUIVER
  if (full) await addItem(tx, { ownerId }, { ...spec, durability: QUIVER }, { amount: full })
  if (rest) await addItem(tx, { ownerId }, { ...spec, durability: rest })
}
