import { ASTRAL, type AstralKind, astralLabel, rules } from '@orodlin/shared'
import { and, asc, eq, getTableColumns, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { type AstralKey, addAstral, takeAstral } from '../../core/inventory.ts'
import { marketInput, marketPage } from '../../core/market.ts'
import { astralPieces, players } from '../../core/schema.ts'
import { page, router } from '../../core/trpc.ts'
import {
  alphabetically,
  byLabel,
  newestFirst,
  presentOffers,
  type Sellable,
  sellerFilter,
} from './listing.ts'
import { astralOffers } from './schema.ts'
import { NOT_ENOUGH, type Stall, stallActions } from './stall.ts'
import { SNEAK } from './theft.ts'

const KINDS = Object.keys(ASTRAL) as [AstralKind, ...AstralKind[]]
/** Nazwa każdego elementu pod kluczem w rodzaju „M3”: rodzaj i numer przedmiotu. */
const LABELS = Object.fromEntries(
  KINDS.flatMap((kind) => ASTRAL[kind].names.map((name, tier) => [`${kind}${tier}`, name])),
)

const keyOf = ({ kind, tier, piece }: AstralKey): AstralKey => ({ kind, tier, piece })

export const astralStall: Stall<typeof astralOffers, AstralKey, number> = {
  table: astralOffers,
  spec: keyOf,
  label: ({ kind, tier, piece }) => astralLabel(kind, tier, piece),
  async pick(tx, actor, pieceId, amount) {
    const [row] = await tx
      .select()
      .from(astralPieces)
      .where(and(eq(astralPieces.id, pieceId), eq(astralPieces.ownerId, actor.id)))
    const spec = keyOf(must(row, 'Nie masz takiego przedmiotu.'))
    await astralStall.take(tx, actor, spec, amount)
    return spec
  },
  async take(tx, actor, spec, amount) {
    if (!(await takeAstral(tx, { ownerId: actor.id }, spec, amount))) fail(NOT_ENOUGH)
  },
  give: (tx, playerId, spec, amount) => addAstral(tx, { ownerId: playerId }, spec, amount),
  haul: {
    size: 'one',
    success: (loot) => `${SNEAK} jeden z przedmiotów. To Twój szczęśliwy dzień! Kradniesz: ${loot}.`,
    notice: (loot) =>
      `Kiedy przeglądałeś swoje towary na straganie, zauważyłeś, że jednego brakuje. Ktoś prawdopodobnie Cię okradł! Ze stoiska zniknęło: ${loot}.`,
  },
}

const itemKey = sql`${astralOffers.kind} || ${astralOffers.tier}`
const SORTS = {
  newest: newestFirst(astralOffers.id),
  name: byLabel(itemKey, LABELS),
  piece: astralOffers.piece,
  amount: astralOffers.amount,
  price: astralOffers.marketPrice,
  seller: alphabetically(players.name),
}
const listInput = marketInput(['newest', 'name', 'piece', 'amount', 'price', 'seller'], {
  ...sellerFilter,
  kind: z.enum(KINDS).nullish(),
  /** Konkretny element, np. „M3”. */
  item: z
    .string()
    .refine((key) => key in LABELS)
    .nullish(),
})

export const astralMarket = router({
  ...stallActions(astralStall, rules.id),
  list: page
    .meta({ at: 'town' })
    .input(listInput)
    .query(async ({ ctx: { db, me }, input }) => {
      const query = db
        .select(getTableColumns(astralOffers))
        .from(astralOffers)
        .innerJoin(players, eq(players.id, astralOffers.ownerId))
        .where(
          and(
            input.sellerId ? eq(astralOffers.ownerId, input.sellerId) : undefined,
            input.kind ? eq(astralOffers.kind, input.kind) : undefined,
            input.item ? sql`${itemKey} = ${input.item}` : undefined,
          ),
        )
        .$dynamic()
      return presentOffers(db, me, await marketPage(db, query, input, SORTS, astralOffers.id))
    }),
  sellable: page.meta({ at: 'town' }).query(async ({ ctx: { db, me } }): Promise<Sellable<number>[]> => {
    const own = await db
      .select()
      .from(astralPieces)
      .where(eq(astralPieces.ownerId, me.id))
      .orderBy(asc(astralPieces.kind), asc(astralPieces.tier), asc(astralPieces.piece))
    return own.map((row) => ({ thing: row.id, label: astralStall.label(row), amount: row.amount }))
  }),
})
