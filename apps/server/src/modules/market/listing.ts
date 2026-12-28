import { rules } from '@orodlin/shared'
import { type AnyColumn, ilike, type SQL, sql } from 'drizzle-orm'
import { z } from 'zod'
import type { MarketPage } from '../../core/market.ts'
import { DEAD_SOUL, playerRefs } from '../../core/player-ref.ts'
import type { Player } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { chanceLabel, stallTheftEnergy, stallTheftOdds } from '../rogue/service.ts'

/** Rzecz, którą gracz może wystawić: `thing` wybiera ją w akcji `offer`. */
export interface Sellable<Thing> {
  thing: Thing
  label: string
  amount: number
}

export const sellerFilter = { sellerId: rules.id.nullish() }
export const limit = z.number().int().min(0).nullish()
export const nameFilter = z.string().trim().max(60).nullish()

/** Domyślny porządek: od najnowszej oferty. */
export const newestFirst = (offerId: AnyColumn): SQL => sql`-${offerId}`

/** Porządek alfabetyczny z polskimi znakami. */
export const alphabetically = (column: AnyColumn | SQL): SQL => sql`${column} collate "pl-x-icu"`

/** Szuka nazwy zawierającej podany tekst, a gdy gracz użył gwiazdki, pasującej do całego wzorca. */
export function matchesName(column: AnyColumn, name: string | null | undefined): SQL | undefined {
  if (!name) return undefined
  const literal = name.replace(/[\\%_]/g, '\\$&')
  return ilike(column, literal.includes('*') ? literal.replaceAll('*', '%') : `%${literal}%`)
}

/** Porządkuje klucze trzymane w bazie według ich polskich nazw. */
export function byLabel(column: AnyColumn | SQL, labels: Record<string, string>): SQL {
  const keys = Object.keys(labels).sort((a, b) => labels[a]!.localeCompare(labels[b]!, 'pl'))
  const ranks = keys.map((key, rank) => sql`when ${key} then ${rank}::int`)
  return sql`case ${column} ${sql.join(ranks, sql` `)} end`
}

/** Uzupełnia stronę ofert o sprzedawców, a łotrzykowi pokazuje szanse kradzieży. */
export async function presentOffers<Row extends { ownerId: number | null; marketPrice: number | null }>(
  tx: Executor,
  me: Player,
  { offers, ...paging }: MarketPage<Row>,
) {
  const sellerIds = offers.map((offer) => offer.ownerId!)
  const sellers = await playerRefs(tx, sellerIds)
  const odds = me.class === 'rogue' ? await stallTheftOdds(tx, me, sellerIds) : null
  return {
    ...paging,
    offers: offers.map(({ ownerId, marketPrice, ...offer }) => ({
      ...offer,
      price: marketPrice!,
      mine: ownerId === me.id,
      seller: sellers.get(ownerId!) ?? DEAD_SOUL,
      theft:
        odds && ownerId !== me.id
          ? { chance: chanceLabel(odds.get(ownerId!)!), energy: stallTheftEnergy(me.level) }
          : null,
    })),
  }
}
