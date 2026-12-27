import { type AnyColumn, asc, count, desc, type SQL, type Subquery } from 'drizzle-orm'
import type { PgSelect } from 'drizzle-orm/pg-core'
import { z } from 'zod'
import type { Executor } from '../db/client.ts'

/**
 * Lista ofert dowolnego rynku: filtry, sortowanie i strony liczone w bazie.
 *
 *   list: page.input(marketInput(['name', 'price'], { sellerId: rules.id.nullish() })).query(({ ctx, input }) =>
 *     marketPage(ctx.db, query.where(…), input, { name: items.name, price: items.marketPrice }, items.id))
 */
export const MARKET_PAGE_SIZE = 30

/** Dane wejściowe listy: `sorts` to kolumny, po których wolno sortować (pierwsza jest domyślna). */
export const marketInput = <S extends string, F extends z.ZodRawShape>(
  sorts: readonly [S, ...S[]],
  filters: F,
) =>
  z.object({
    sort: z.enum(sorts).default(sorts[0] as never),
    descending: z.boolean().default(false),
    page: z.number().int().positive().default(1),
    ...filters,
  })

export interface MarketPage<Row> {
  offers: Row[]
  total: number
  pages: number
  /** Strona faktycznie zwrócona: numer spoza zakresu daje ostatnią. */
  page: number
}

/** Wykonuje zapytanie o oferty dla jednej strony. Oferty równe pod względem sortowania idą od najnowszej. */
export async function marketPage<Q extends PgSelect, S extends string>(
  tx: Executor,
  query: Q,
  input: { sort: S; descending: boolean; page: number },
  sorts: Record<S, AnyColumn | SQL>,
  offerId: AnyColumn,
): Promise<MarketPage<Awaited<Q>[number]>> {
  const matching: Subquery = query.as('offers')
  const [found] = await tx.select({ total: count() }).from(matching)
  const total = found!.total
  const pages = Math.max(1, Math.ceil(total / MARKET_PAGE_SIZE))
  const page = Math.min(input.page, pages)
  const direction = input.descending ? desc : asc
  const offers = await query
    .orderBy(direction(sorts[input.sort]), desc(offerId))
    .limit(MARKET_PAGE_SIZE)
    .offset((page - 1) * MARKET_PAGE_SIZE)
  return { offers, total, pages, page }
}
