import type { AstralKind, Resource } from '@orodlin/shared'
import { and, eq, isNotNull, isNull } from 'drizzle-orm'
import { expect, type Game, type Session } from './fixtures.ts'

const { addAstral } = await import('@orodlin/server/core/inventory')

type Owner = { id: number }
type ItemSpec = Parameters<Session['giveItem']>[0]
type PotionSpec = Parameters<Session['givePotion']>[0]

export const SWORD: ItemSpec = {
  name: 'Miecz',
  type: 'weapon',
  power: 12,
  minLevel: 3,
  durability: 40,
  maxDurability: 40,
  repairCost: 5,
  value: 100,
}
export const RING: ItemSpec = { name: 'Pierścień siły', type: 'ring', power: 4, minLevel: 2, value: 50 }
export const QUIVER: ItemSpec = { name: 'Strzały', type: 'arrows', power: 3, durability: 35, value: 10 }
export const POTION: PotionSpec = { name: 'Mikstura życia', type: 'healing', effect: 'Leczy', power: 30 }

// --- wystawianie wprost w bazie -----------------------------------------------------
type Terms = { amount?: number; price?: number }
export async function offerItem(
  game: Game,
  owner: Owner,
  spec: ItemSpec,
  { amount = 1, price = 100 }: Terms = {},
): Promise<number> {
  const { items } = game.schema
  const [row] = await game.db
    .insert(items)
    .values({ ...spec, ownerId: owner.id, place: 'market', amount, marketPrice: price })
    .returning()
  return row!.id
}
export async function offerPotion(
  game: Game,
  owner: Owner,
  spec: PotionSpec,
  { amount = 1, price = 100 }: Terms = {},
): Promise<number> {
  const { potions } = game.schema
  const [row] = await game.db
    .insert(potions)
    .values({ ...spec, ownerId: owner.id, amount, marketPrice: price })
    .returning()
  return row!.id
}
export async function offerResource(
  game: Game,
  owner: Owner,
  resource: Resource,
  { amount = 1, price = 100 }: Terms = {},
): Promise<number> {
  const { resourceOffers } = game.schema
  const [row] = await game.db
    .insert(resourceOffers)
    .values({ ownerId: owner.id, resource, amount, marketPrice: price })
    .returning()
  return row!.id
}
type Piece = { kind: AstralKind; tier: number; piece: number }
export async function offerAstral(
  game: Game,
  owner: Owner,
  piece: Piece,
  { amount = 1, price = 100 }: Terms = {},
): Promise<number> {
  const { astralOffers } = game.schema
  const [row] = await game.db
    .insert(astralOffers)
    .values({ ownerId: owner.id, ...piece, amount, marketPrice: price })
    .returning()
  return row!.id
}

// --- jeden opis każdego rynku, żeby te same scenariusze przechodziły na wszystkich -----
export interface MarketCase {
  key: 'items' | 'rings' | 'minerals' | 'herbs' | 'potions' | 'astral'
  title: string
  path: string
  /** Nazwa towaru w tabeli i w komunikatach. */
  goods: string
  /** Nazwa towaru na liście „Towar” i w „Moich ofertach”. */
  option: string
  /** Daje graczowi towar do zapasów. */
  give: (game: Game, owner: Owner, amount: number) => Promise<unknown>
  /** Wystawia ten sam towar. */
  offer: (game: Game, owner: Owner, terms?: Terms) => Promise<number>
  /** Ile sztuk gracz ma w zapasach. */
  owned: (game: Game, owner: Owner) => Promise<number>
  /** Wystawione oferty jako pary [ilość, cena], od najstarszej. */
  offers: (game: Game, owner: Owner) => Promise<[amount: number, price: number][]>
  /** Zmienia ofertę za plecami gracza. */
  change: (game: Game, offerId: number, change: { price?: number; ownerId?: number }) => Promise<unknown>
}

const itemCase = (
  spec: ItemSpec,
  rest: Pick<MarketCase, 'key' | 'title' | 'path' | 'option'>,
): MarketCase => ({
  ...rest,
  goods: spec.name,
  give: (game, owner, amount) =>
    game.db.insert(game.schema.items).values({ ...spec, ownerId: owner.id, amount }),
  offer: (game, owner, terms) => offerItem(game, owner, spec, terms),
  async owned(game, owner) {
    const { items } = game.schema
    const rows = await game.db
      .select()
      .from(items)
      .where(and(eq(items.ownerId, owner.id), eq(items.place, 'backpack'), eq(items.name, spec.name)))
    return rows.reduce((sum, row) => sum + row.amount, 0)
  },
  async offers(game, owner) {
    const { items } = game.schema
    const rows = await game.db
      .select()
      .from(items)
      .where(and(eq(items.ownerId, owner.id), eq(items.place, 'market'), eq(items.name, spec.name)))
      .orderBy(items.id)
    return rows.map((row) => [row.amount, row.marketPrice!])
  },
  change: (game, offerId, { price, ownerId }) =>
    game.db
      .update(game.schema.items)
      .set({ ...(price && { marketPrice: price }), ...(ownerId && { ownerId }) })
      .where(eq(game.schema.items.id, offerId)),
})

const resourceCase = (
  resource: Resource,
  rest: Pick<MarketCase, 'key' | 'title' | 'path' | 'goods'>,
): MarketCase => ({
  ...rest,
  option: rest.goods,
  give: (game, owner, amount) =>
    game.db
      .insert(game.schema.playerResources)
      .values({ playerId: owner.id, resource, amount })
      .onConflictDoUpdate({
        target: [game.schema.playerResources.playerId, game.schema.playerResources.resource],
        set: { amount },
      }),
  offer: (game, owner, terms) => offerResource(game, owner, resource, terms),
  async owned(game, owner) {
    const { playerResources } = game.schema
    const [row] = await game.db
      .select()
      .from(playerResources)
      .where(and(eq(playerResources.playerId, owner.id), eq(playerResources.resource, resource)))
    return row?.amount ?? 0
  },
  async offers(game, owner) {
    const { resourceOffers } = game.schema
    const rows = await game.db
      .select()
      .from(resourceOffers)
      .where(and(eq(resourceOffers.ownerId, owner.id), eq(resourceOffers.resource, resource)))
      .orderBy(resourceOffers.id)
    return rows.map((row) => [row.amount, row.marketPrice])
  },
  change: (game, offerId, { price, ownerId }) =>
    game.db
      .update(game.schema.resourceOffers)
      .set({ ...(price && { marketPrice: price }), ...(ownerId && { ownerId }) })
      .where(eq(game.schema.resourceOffers.id, offerId)),
})

const MAP_PIECE: Piece = { kind: 'M', tier: 1, piece: 2 }

export const MARKETS: MarketCase[] = [
  itemCase(SWORD, {
    key: 'items',
    title: 'Rynek przedmiotów',
    path: '/targowisko/przedmioty',
    option: 'Miecz (atak +12, wytrz. 40/40)',
  }),
  itemCase(RING, {
    key: 'rings',
    title: 'Rynek wyrobów jubilerskich',
    path: '/targowisko/pierscienie',
    option: 'Pierścień siły (+4)',
  }),
  resourceCase('coal', {
    key: 'minerals',
    title: 'Rynek minerałów',
    path: '/targowisko/mineraly',
    goods: 'Bryły węgla',
  }),
  resourceCase('illani', {
    key: 'herbs',
    title: 'Rynek ziół',
    path: '/targowisko/ziola',
    goods: 'Illani',
  }),
  {
    key: 'potions',
    title: 'Rynek mikstur',
    path: '/targowisko/mikstury',
    goods: 'Mikstura życia',
    option: 'Mikstura życia (moc: 30)',
    give: (game, owner, amount) =>
      game.db.insert(game.schema.potions).values({ ...POTION, ownerId: owner.id, amount }),
    offer: (game, owner, terms) => offerPotion(game, owner, POTION, terms),
    async owned(game, owner) {
      const { potions } = game.schema
      const rows = await game.db
        .select()
        .from(potions)
        .where(and(eq(potions.ownerId, owner.id), isNull(potions.marketPrice)))
      return rows.reduce((sum, row) => sum + row.amount, 0)
    },
    async offers(game, owner) {
      const { potions } = game.schema
      const rows = await game.db
        .select()
        .from(potions)
        .where(and(eq(potions.ownerId, owner.id), isNotNull(potions.marketPrice)))
        .orderBy(potions.id)
      return rows.map((row) => [row.amount, row.marketPrice!])
    },
    change: (game, offerId, { price, ownerId }) =>
      game.db
        .update(game.schema.potions)
        .set({ ...(price && { marketPrice: price }), ...(ownerId && { ownerId }) })
        .where(eq(game.schema.potions.id, offerId)),
  },
  {
    key: 'astral',
    title: 'Rynek komponentów astralnych',
    path: '/targowisko/astralne',
    goods: 'Plan ognisty',
    option: 'Plan ognisty, fragment 3',
    give: (game, owner, amount) => addAstral(game.db, { ownerId: owner.id }, MAP_PIECE, amount),
    offer: (game, owner, terms) => offerAstral(game, owner, MAP_PIECE, terms),
    async owned(game, owner) {
      const { astralPieces } = game.schema
      const rows = await game.db.select().from(astralPieces).where(eq(astralPieces.ownerId, owner.id))
      return rows.reduce((sum, row) => sum + row.amount, 0)
    },
    async offers(game, owner) {
      const { astralOffers } = game.schema
      const rows = await game.db
        .select()
        .from(astralOffers)
        .where(eq(astralOffers.ownerId, owner.id))
        .orderBy(astralOffers.id)
      return rows.map((row) => [row.amount, row.marketPrice])
    },
    change: (game, offerId, { price, ownerId }) =>
      game.db
        .update(game.schema.astralOffers)
        .set({ ...(price && { marketPrice: price }), ...(ownerId && { ownerId }) })
        .where(eq(game.schema.astralOffers.id, offerId)),
  },
]

// --- przeglądanie rynku ---------------------------------------------------------------
export const offerRows = (hero: Session) =>
  hero.page.getByRole('table', { name: 'Oferty', exact: true }).locator('tbody tr')

/** Rynki są wspólne dla wszystkich testów, więc oglądamy oferty jednego sprzedawcy. */
export async function browseOffers(hero: Session, path: string, seller: Owner): Promise<void> {
  await hero.goto(`${path}?sprzedawca=${seller.id}`)
  await expect(hero.page.getByLabel('Sprzedający', { exact: true })).toHaveValue(String(seller.id))
}
export async function goldOf(game: Game, player: Owner): Promise<{ gold: number; bank: number }> {
  const { players } = game.schema
  const [row] = await game.db
    .select({ gold: players.gold, bank: players.bank })
    .from(players)
    .where(eq(players.id, player.id))
  return row!
}
