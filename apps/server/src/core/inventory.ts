import type { AstralKind, ItemPlace, Town } from '@orodlin/shared'
import { and, asc, eq, isNull, sql } from 'drizzle-orm'
import type { Executor, Tx } from '../db/client.ts'
import { fail, must } from './errors.ts'
import { rng } from './rng.ts'
import { astralPieces, astralPlans, type Item, items, type Potion, potions } from './schema.ts'

/** Właściciel rzeczy: gracz albo klan. */
export type Owner = { ownerId: number } | { tribeId: number }
const ownerColumns = (owner: Owner) =>
  'ownerId' in owner ? { ownerId: owner.ownerId, tribeId: null } : { ownerId: null, tribeId: owner.tribeId }

export type NewItem = Omit<
  typeof items.$inferInsert,
  'id' | 'ownerId' | 'tribeId' | 'place' | 'marketPrice' | 'town' | 'amount'
>

/** Cechy, które muszą się zgadzać, by dwa przedmioty leżały w jednym stosie. Koszt naprawy do nich nie należy. */
const STACK_KEYS = [
  'name',
  'type',
  'power',
  'minLevel',
  'agilityPenalty',
  'speedBonus',
  'durability',
  'maxDurability',
  'value',
  'twoHanded',
  'magic',
  'reinforced',
  'poison',
  'poisonKind',
] as const
export type StackKey = (typeof STACK_KEYS)[number]
const STACK_DEFAULTS: Partial<Record<StackKey, unknown>> = {
  minLevel: 1,
  twoHanded: false,
  magic: false,
  reinforced: false,
  poisonKind: null,
}
const trait = (item: NewItem, key: StackKey) => item[key] ?? (key in STACK_DEFAULTS ? STACK_DEFAULTS[key] : 0)

/** Wzorzec przedmiotu bez identyfikatora i właściciela (do kopiowania między właścicielami). */
export function itemSpec(item: Item | (NewItem & Partial<Item>)): NewItem {
  const spec: Record<string, unknown> = { repairCost: item.repairCost }
  for (const key of STACK_KEYS) spec[key] = trait(item, key)
  return spec as unknown as NewItem
}
/** Czy te przedmioty mogą leżeć w jednym stosie. */
export const sameItem = (a: NewItem, b: NewItem, ignoring: readonly StackKey[] = []): boolean =>
  STACK_KEYS.every((key) => ignoring.includes(key) || trait(a, key) === trait(b, key))

interface AddOptions {
  amount?: number
  place?: Exclude<ItemPlace, 'market'>
  /** Miasto, w którym stoi szafa; tylko dla `place: 'house'`. */
  town?: Town
  /** Cechy, które tym razem mogą się różnić; dołożone sztuki przejmują je od stosu. */
  ignoring?: readonly StackKey[]
  /** Dodatkowy warunek, który musi spełnić stos, żeby do niego dołożyć. */
  fits?: (stack: Item) => boolean
}

/** Dodaje przedmiot, dokładając go do takiego samego stosu, jeśli taki istnieje. */
export async function addItem(
  tx: Executor,
  owner: Owner,
  spec: NewItem,
  options: AddOptions = {},
): Promise<Item> {
  const amount = options.amount ?? 1
  const place = options.place ?? 'backpack'
  const town = options.town ?? null
  if (amount <= 0) throw new Error('addItem: ilość musi być dodatnia')
  if (place !== 'equipped') {
    const rows = await tx
      .select()
      .from(items)
      .where(
        and(
          'ownerId' in owner ? eq(items.ownerId, owner.ownerId) : eq(items.tribeId, owner.tribeId),
          eq(items.place, place),
          town ? eq(items.town, town) : isNull(items.town),
          eq(items.name, spec.name),
        ),
      )
      .orderBy(asc(items.id))
      .for('update')
    const stack = rows.find((row) => sameItem(row, spec, options.ignoring) && (options.fits?.(row) ?? true))
    if (stack) {
      const [row] = await tx
        .update(items)
        .set({ amount: sql`${items.amount} + ${amount}` })
        .where(eq(items.id, stack.id))
        .returning()
      return row!
    }
  }
  const [row] = await tx
    .insert(items)
    .values({ ...itemSpec(spec), ...ownerColumns(owner), place, town, amount })
    .returning()
  return row!
}

/** Zdejmuje `amount` sztuk ze stosu i zwraca wzorzec zdjętego przedmiotu. */
export async function removeItem(tx: Executor, item: Item, amount = 1): Promise<NewItem> {
  if (amount > item.amount) fail('Nie masz tylu sztuk tego przedmiotu.')
  if (amount === item.amount) await tx.delete(items).where(eq(items.id, item.id))
  else
    await tx
      .update(items)
      .set({ amount: item.amount - amount })
      .where(eq(items.id, item.id))
  return itemSpec(item)
}

/** Tyle kosztuje naprawa sztuki oddzielonej od większego stosu. */
const DETACHED_REPAIR_COST = 10
export const detached = (spec: NewItem): NewItem => ({ ...spec, repairCost: DETACHED_REPAIR_COST })

/** Przedmiot gracza, z blokadą wiersza; błąd, gdy nie należy do niego lub leży gdzie indziej. */
export async function ownItem(tx: Tx, ownerId: number, itemId: number, place?: ItemPlace): Promise<Item> {
  const [item] = await tx
    .select()
    .from(items)
    .where(and(eq(items.id, itemId), eq(items.ownerId, ownerId), place ? eq(items.place, place) : undefined))
    .for('update')
  return must(item, 'Nie masz takiego przedmiotu.')
}

export type NewPotion = Pick<Potion, 'name' | 'type' | 'effect' | 'power'>
export const potionSpec = ({ name, type, effect, power }: NewPotion): NewPotion => ({
  name,
  type,
  effect,
  power,
})

export async function addPotion(tx: Executor, owner: Owner, spec: NewPotion, amount = 1): Promise<Potion> {
  if (amount <= 0) throw new Error('addPotion: ilość musi być dodatnia')
  const [stack] = await tx
    .select({ id: potions.id })
    .from(potions)
    .where(
      and(
        'ownerId' in owner ? eq(potions.ownerId, owner.ownerId) : eq(potions.tribeId, owner.tribeId),
        isNull(potions.marketPrice),
        eq(potions.name, spec.name),
        eq(potions.type, spec.type),
        eq(potions.power, spec.power),
      ),
    )
    .limit(1)
    .for('update')
  if (stack) {
    const [row] = await tx
      .update(potions)
      .set({ amount: sql`${potions.amount} + ${amount}` })
      .where(eq(potions.id, stack.id))
      .returning()
    return row!
  }
  const [row] = await tx
    .insert(potions)
    .values({ ...potionSpec(spec), ...ownerColumns(owner), amount })
    .returning()
  return row!
}

export async function removePotion(tx: Executor, potion: Potion, amount = 1): Promise<NewPotion> {
  if (amount > potion.amount) fail('Nie masz tylu mikstur.')
  if (amount === potion.amount) await tx.delete(potions).where(eq(potions.id, potion.id))
  else
    await tx
      .update(potions)
      .set({ amount: potion.amount - amount })
      .where(eq(potions.id, potion.id))
  return potionSpec(potion)
}

export async function ownPotion(tx: Tx, ownerId: number, potionId: number): Promise<Potion> {
  const [potion] = await tx
    .select()
    .from(potions)
    .where(and(eq(potions.id, potionId), eq(potions.ownerId, ownerId), isNull(potions.marketPrice)))
    .for('update')
  return must(potion, 'Nie masz takiej mikstury.')
}

// --- elementy astralne ---------------------------------------------------------
export interface AstralKey {
  kind: AstralKind
  tier: number
  piece: number
}

export async function addAstral(tx: Executor, owner: Owner, key: AstralKey, amount = 1): Promise<void> {
  const player = 'ownerId' in owner
  await tx
    .insert(astralPieces)
    .values({ ...ownerColumns(owner), ...key, amount })
    .onConflictDoUpdate({
      target: [
        player ? astralPieces.ownerId : astralPieces.tribeId,
        astralPieces.kind,
        astralPieces.tier,
        astralPieces.piece,
      ],
      targetWhere: player
        ? sql`${astralPieces.ownerId} is not null`
        : sql`${astralPieces.tribeId} is not null`,
      set: { amount: sql`${astralPieces.amount} + excluded.amount` },
    })
}

/** Zwraca false, gdy właściciel nie ma tylu sztuk. */
export async function takeAstral(tx: Executor, owner: Owner, key: AstralKey, amount = 1): Promise<boolean> {
  const where = and(
    'ownerId' in owner ? eq(astralPieces.ownerId, owner.ownerId) : eq(astralPieces.tribeId, owner.tribeId),
    eq(astralPieces.kind, key.kind),
    eq(astralPieces.tier, key.tier),
    eq(astralPieces.piece, key.piece),
  )
  const [row] = await tx.select().from(astralPieces).where(where).for('update')
  if (!row || row.amount < amount) return false
  if (row.amount === amount) await tx.delete(astralPieces).where(eq(astralPieces.id, row.id))
  else
    await tx
      .update(astralPieces)
      .set({ amount: row.amount - amount })
      .where(eq(astralPieces.id, row.id))
  return true
}

export async function addAstralPlan(
  tx: Executor,
  owner: Owner,
  key: { kind: AstralKind; tier: number },
  amount = 1,
): Promise<void> {
  const player = 'ownerId' in owner
  await tx
    .insert(astralPlans)
    .values({ ...ownerColumns(owner), ...key, amount })
    .onConflictDoUpdate({
      target: [player ? astralPlans.ownerId : astralPlans.tribeId, astralPlans.kind, astralPlans.tier],
      targetWhere: player ? sql`${astralPlans.ownerId} is not null` : sql`${astralPlans.tribeId} is not null`,
      set: { amount: sql`${astralPlans.amount} + excluded.amount` },
    })
}

/** Zużywa komplety planów. Zwraca false, gdy właściciel nie ma ich tylu. */
export async function takeAstralPlan(
  tx: Executor,
  owner: Owner,
  key: { kind: AstralKind; tier: number },
  amount = 1,
): Promise<boolean> {
  const where = and(
    'ownerId' in owner ? eq(astralPlans.ownerId, owner.ownerId) : eq(astralPlans.tribeId, owner.tribeId),
    eq(astralPlans.kind, key.kind),
    eq(astralPlans.tier, key.tier),
  )
  const [row] = await tx.select().from(astralPlans).where(where).for('update')
  if (!row || row.amount < amount) return false
  if (row.amount === amount) await tx.delete(astralPlans).where(eq(astralPlans.id, row.id))
  else
    await tx
      .update(astralPlans)
      .set({ amount: row.amount - amount })
      .where(eq(astralPlans.id, row.id))
  return true
}

const FINDABLE = [
  { kind: 'M', pieces: 4, tiers: 6, label: 'fragment mapy astralnej' },
  { kind: 'P', pieces: 14, tiers: 4, label: 'fragment astralnego planu' },
  { kind: 'R', pieces: 14, tiers: 4, label: 'fragment astralnej receptury' },
  { kind: 'Y', pieces: 14, tiers: 4, label: 'fragment astralnej formuły' },
] as const

/** Szansa 1/`chance` na znalezienie elementu astralnego. Zwraca nazwę znaleziska albo null. */
export async function findAstral(tx: Executor, playerId: number, chance: number): Promise<string | null> {
  if (rng.int(1, chance) !== chance) return null
  const find = rng.pick(FINDABLE)
  const piece = rng.int(0, find.pieces)
  const tier = rng.int(0, find.tiers)
  await addAstral(tx, { ownerId: playerId }, { kind: find.kind, tier, piece })
  return find.label
}
