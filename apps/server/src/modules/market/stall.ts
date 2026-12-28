import { isDeepStrictEqual } from 'node:util'
import { escapeBBCode, formatNumber, playerTag, plural, rules } from '@orodlin/shared'
import { and, desc, eq, isNotNull, type SQL } from 'drizzle-orm'
import { z } from 'zod'
import { type Actor, giveGold } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import type { items, potions } from '../../core/schema.ts'
import { action, done } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import type { astralOffers, resourceOffers } from './schema.ts'
import { type Haul, robStall } from './theft.ts'

/** Każda z tych tabel ma kolumny `id`, `ownerId`, `amount` i `marketPrice`. */
export type OfferTable = typeof items | typeof potions | typeof resourceOffers | typeof astralOffers
/** Wystawiona rzecz: ma cenę i sprzedawcę. */
export type Offer<T extends OfferTable = OfferTable> = T['$inferSelect'] & {
  ownerId: number
  marketPrice: number
}

/** Kram jednego rynku: gdzie leżą oferty i jak towar wędruje między zapasami gracza a targowiskiem. */
export interface Stall<T extends OfferTable, Spec extends object, Thing> {
  table: T
  /** Zawęża tabelę do ofert tego rynku. */
  scope?: SQL
  /** Kolumny, które ma tylko wystawiona rzecz. */
  displayed?: Partial<T['$inferInsert']>
  /** Sam towar, bez właściciela, ceny i ilości. */
  spec: (offer: Offer<T>) => Spec
  /** Czy to ten sam towar, więc oferty w tej samej cenie się łączą; domyślnie przy równych wzorcach. */
  same?: (a: Spec, b: Spec) => boolean
  /** Zmienia towar oddzielony od większej oferty. */
  detached?: (spec: Spec) => Spec
  /** Nazwa towaru zwykłym tekstem. */
  label: (spec: Spec) => string
  /** Nazwa z cechami, do list wyboru; domyślnie sama nazwa. */
  detail?: (spec: Spec) => string
  /** Zabiera z zapasów gracza towar wybrany w formularzu. */
  pick: (tx: Tx, actor: Actor, thing: Thing, amount: number) => Promise<Spec>
  /** Zabiera z zapasów gracza taki sam towar jak w ofercie. */
  take: (tx: Tx, actor: Actor, spec: Spec, amount: number) => Promise<void>
  /** O ile sztuk rośnie oferta, do której sprzedawca dokłada towar; domyślnie o tyle, ile dołożył. */
  restocked?: (spec: Spec, amount: number) => number
  give: (tx: Tx, playerId: number, spec: Spec, amount: number) => Promise<void>
  haul: Haul<Spec>
}

export const NOT_ENOUGH = 'Nie masz tyle sztuk.'
const NO_OFFER = 'Nie ma takiej oferty.'

/** Drizzle nie potrafi pisać do „jednej z kilku” tabel; wspólnych kolumn pilnuje `OfferTable`. */
const writable = (table: OfferTable) => table as typeof items

const onDisplay = <T extends OfferTable>({ table, scope }: { table: T; scope?: SQL }, ...conditions: SQL[]) =>
  and(isNotNull(table.marketPrice), scope, ...conditions)
export const goodsTag = (label: string): string => `[b]${escapeBBCode(label)}[/b]`
const pieces = (amount: number): string =>
  `${formatNumber(amount)} ${plural(amount, 'sztukę', 'sztuki', 'sztuk')}`

/** Oferty gracza na jednym rynku, od najnowszej. */
export async function offersOf<T extends OfferTable>(
  tx: Executor,
  stall: { table: T; scope?: SQL },
  ownerId: number,
): Promise<Offer<T>[]> {
  const rows = await tx
    .select()
    .from(writable(stall.table))
    .where(onDisplay(stall, eq(stall.table.ownerId, ownerId)))
    .orderBy(desc(stall.table.id))
  return rows as unknown as Offer<T>[]
}

/** Operacje na jednej ofercie, wspólne dla wszystkich rynków. */
export function stallKeeping<T extends OfferTable, Spec extends object, Thing>(stall: Stall<T, Spec, Thing>) {
  const table = writable(stall.table)

  async function lock(tx: Tx, offerId: number): Promise<Offer<T>> {
    const [row] = await tx
      .select()
      .from(table)
      .where(onDisplay(stall, eq(table.id, offerId)))
      .for('update')
    if (!row) fail(NO_OFFER)
    return row as unknown as Offer<T>
  }
  async function lockOwn(tx: Tx, ownerId: number, offerId: number): Promise<Offer<T>> {
    const offer = await lock(tx, offerId)
    if (offer.ownerId !== ownerId) fail(NO_OFFER)
    return offer
  }
  const save = (tx: Tx, offerId: number, change: { amount?: number; marketPrice?: number }) =>
    tx.update(table).set(change).where(eq(table.id, offerId))
  const remove = (tx: Tx, offerId: number) => tx.delete(table).where(eq(table.id, offerId))

  /** Zdejmuje część towaru z kramu; wyczerpana oferta znika. */
  async function takeDown(tx: Tx, offer: Offer<T>, amount: number): Promise<void> {
    if (amount === offer.amount) await remove(tx, offer.id)
    else await save(tx, offer.id, { amount: offer.amount - amount })
  }
  /** Taki sam towar tego sprzedawcy, wystawiony już w tej cenie. */
  async function twin(tx: Tx, ownerId: number, spec: Spec, price: number) {
    const own = await offersOf(tx, stall, ownerId)
    const same = stall.same ?? isDeepStrictEqual
    return own.find((offer) => offer.marketPrice === price && same(stall.spec(offer), spec))
  }

  return {
    lock,
    lockOwn,
    save,
    takeDown,
    async display(tx: Tx, ownerId: number, spec: Spec, amount: number, price: number): Promise<void> {
      const same = await twin(tx, ownerId, spec, price)
      if (same) await save(tx, same.id, { amount: same.amount + amount })
      else {
        const row = { ...spec, ...stall.displayed, ownerId, amount, marketPrice: price }
        await tx.insert(table).values(row as unknown as typeof items.$inferInsert)
      }
    },
    async reprice(tx: Tx, offer: Offer<T>, price: number): Promise<void> {
      const same = await twin(tx, offer.ownerId, stall.spec(offer), price)
      if (same) {
        await remove(tx, offer.id)
        await save(tx, same.id, { amount: same.amount + offer.amount })
      } else await save(tx, offer.id, { marketPrice: price })
    },
    /** Zdejmuje wszystkie oferty gracza; zwraca ich liczbę. */
    async clear(tx: Tx, ownerId: number): Promise<number> {
      const own = await offersOf(tx, stall, ownerId)
      for (const offer of own) {
        await remove(tx, offer.id)
        await stall.give(tx, ownerId, stall.spec(offer), offer.amount)
      }
      return own.length
    },
  }
}

const act = action.meta({ at: 'town' })
const offerInput = z.object({ offerId: rules.id })

/** Akcje kupujących, sprzedawców i złodziei, takie same na każdym rynku. */
export function stallActions<T extends OfferTable, Spec extends object, Thing extends z.ZodType>(
  stall: Stall<T, Spec, z.output<Thing>>,
  thing: Thing,
) {
  const keeping = stallKeeping(stall)
  const tagOf = (offer: Offer<T>) => goodsTag(stall.label(stall.spec(offer)))

  return {
    offer: act
      .input(z.object({ thing, amount: rules.amount, price: rules.amount }))
      .mutation(async ({ ctx: { actor, tx }, input }) => {
        const {
          thing: chosen,
          amount,
          price,
        } = input as {
          thing: z.output<Thing>
          amount: number
          price: number
        }
        const spec = await stall.pick(tx, actor, chosen, amount)
        await keeping.display(tx, actor.id, spec, amount, price)
        return done(`${actor.gendered('Dodałeś', 'Dodałaś')} swoją ofertę.`)
      }),

    restock: act
      .input(offerInput.extend({ amount: rules.amount }))
      .mutation(async ({ ctx: { actor, tx }, input }) => {
        const offer = await keeping.lockOwn(tx, actor.id, input.offerId)
        const spec = stall.spec(offer)
        await stall.take(tx, actor, spec, input.amount)
        const added = stall.restocked?.(spec, input.amount) ?? input.amount
        await keeping.save(tx, offer.id, { amount: offer.amount + added })
        return done(`${actor.gendered('Dodałeś', 'Dodałaś')} rzeczy do wybranej oferty.`)
      }),

    changePrice: act
      .input(offerInput.extend({ price: rules.amount }))
      .mutation(async ({ ctx: { actor, tx }, input }) => {
        const offer = await keeping.lockOwn(tx, actor.id, input.offerId)
        if (offer.marketPrice === input.price) fail('Nieprawidłowa cena: oferta już tyle kosztuje.')
        await keeping.reprice(tx, offer, input.price)
        return done(`${actor.gendered('Zmieniłeś', 'Zmieniłaś')} cenę.`)
      }),

    withdraw: act.input(offerInput).mutation(async ({ ctx: { actor, tx }, input }) => {
      const offer = await keeping.lockOwn(tx, actor.id, input.offerId)
      await keeping.takeDown(tx, offer, offer.amount)
      await stall.give(tx, actor.id, stall.spec(offer), offer.amount)
      return done(`${actor.gendered('Wycofałeś', 'Wycofałaś')} swoją ofertę.`)
    }),

    withdrawAll: act.mutation(async ({ ctx: { actor, tx } }) => {
      await keeping.clear(tx, actor.id)
      return done(`${actor.gendered('Wycofałeś', 'Wycofałaś')} wszystkie swoje oferty.`)
    }),

    /** `price` to cena, którą widział kupujący: zmiana oferty w ostatniej chwili nie uszczupli jego sakiewki. */
    buy: act
      .input(offerInput.extend({ amount: rules.amount, price: rules.amount }))
      .mutation(async ({ ctx: { actor, tx }, input }) => {
        const offer = await keeping.lock(tx, input.offerId)
        if (offer.ownerId === actor.id) fail('Nie możesz kupić swoich przedmiotów!')
        if (offer.marketPrice !== input.price) {
          fail('Sprzedający właśnie zmienił cenę. Sprawdź ofertę jeszcze raz.')
        }
        if (input.amount > offer.amount) fail('Nie ma tyle sztuk w ofercie.')
        const cost = input.amount * offer.marketPrice
        await actor.pay(cost, 'Nie stać Cię na to.')
        await keeping.takeDown(tx, offer, input.amount)
        const spec = stall.spec(offer)
        const bought = input.amount < offer.amount ? (stall.detached?.(spec) ?? spec) : spec
        await stall.give(tx, actor.id, bought, input.amount)
        await giveGold(tx, offer.ownerId, cost)
        const goods = `${pieces(input.amount)}: ${tagOf(offer)}`
        await addLog(
          tx,
          offer.ownerId,
          `${playerTag(actor)} ${actor.gendered('zaakceptował', 'zaakceptowała')} Twoją ofertę za ${goods}. ` +
            `Dostałeś ${formatNumber(cost)} sztuk złota do banku.`,
          'market',
        )
        return done(
          `${actor.gendered('Kupiłeś', 'Kupiłaś')} ${goods} i ` +
            `${actor.gendered('zapłaciłeś', 'zapłaciłaś')} za to ${formatNumber(cost)} sztuk złota.`,
        )
      }),

    steal: act.input(offerInput).mutation(async ({ ctx: { actor, tx }, input }) => {
      const offer = await keeping.lock(tx, input.offerId)
      if (offer.ownerId === actor.id) fail('Nie możesz okraść własnego kramu!')
      return robStall(actor, offer, stall.haul, stall.label(stall.spec(offer)), async (amount) => {
        await keeping.takeDown(tx, offer, amount)
        const spec = stall.spec(offer)
        const taken = stall.haul.size === 'spill' ? 1 : amount
        await stall.give(tx, actor.id, stall.haul.disguise?.(spec) ?? spec, taken)
      })
    }),
  }
}
