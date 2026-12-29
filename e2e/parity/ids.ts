import { and, asc, eq, type SQL } from 'drizzle-orm'
import type { PgColumn, PgTable } from 'drizzle-orm/pg-core'
import { legacyRows } from './legacy.ts'
import { modernDb, schema } from './modern.ts'

/** Identyfikatory rzeczy gracza: PHP dostaje je w adresie strony, nowa gra w poleceniu. */

/** Najstarszy wiersz tabeli MySQL spełniający warunek. */
export async function legacyId(table: string, where: string): Promise<number> {
  const [row] = await legacyRows<{ id: number }>(`SELECT id FROM ${table} WHERE ${where} ORDER BY id LIMIT 1`)
  if (!row) throw new Error(`PHP: brak wiersza w ${table}: ${where}`)
  return row.id
}
/** Najstarszy wiersz tabeli Postgresa spełniający warunki. */
export async function modernId(table: PgTable & { id: PgColumn }, ...where: SQL[]): Promise<number> {
  const [row] = await modernDb
    .select({ id: table.id })
    .from(table)
    .where(and(...where))
    .orderBy(asc(table.id))
    .limit(1)
  if (!row) throw new Error('Nowa gra: brak szukanego wiersza')
  return row.id as number
}

const STATUS = { backpack: 'U', equipped: 'E', house: 'H', market: 'R' }
export type ItemPlace = keyof typeof STATUS
/** Pierwszy przedmiot gracza leżący w danym miejscu, na życzenie o podanej nazwie. */
export const legacyItem = (owner: number, place: ItemPlace = 'backpack', name?: string) =>
  legacyId('equipment', `owner=${owner} AND status='${STATUS[place]}'${name ? ` AND name='${name}'` : ''}`)
export const modernItem = (owner: number, place: ItemPlace = 'backpack', name?: string) =>
  modernId(
    schema.items,
    eq(schema.items.ownerId, owner),
    eq(schema.items.place, place),
    ...(name ? [eq(schema.items.name, name)] : []),
  )
