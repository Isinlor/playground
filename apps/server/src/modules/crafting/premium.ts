import {
  escapeBBCode,
  exchangeValars,
  formatNumber,
  type ItemType,
  plural,
  type Resource,
  rules,
} from '@orodlin/shared'
import { and, asc, eq, inArray, isNull, sql } from 'drizzle-orm'
import type { PgTable, TableConfig } from 'drizzle-orm/pg-core'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addItem, ownItem, removeItem } from '../../core/inventory.ts'
import { itemCatalog, items, players } from '../../core/schema.ts'
import { getSetting } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { houses } from '../houses/schema.ts'
import { spendValars, valarsOf } from '../pages/service.ts'
import { addReputation } from '../players/service.ts'
import { exchangeRates, OFFERS, type Offer } from './exchange.ts'

const RENAME_PRICE = 50
const RENAMEABLE = [
  'weapon',
  'shield',
  'bow',
  'staff',
  'armor',
  'cape',
  'helmet',
  'legs',
] as const satisfies readonly ItemType[]
const RESERVED = ['Admin', 'Staff']

const newName = rules.itemName.refine((name) => !RESERVED.includes(name), 'Zły format nazwy!')

const OFFER_LABELS: Record<Offer, [string, string, string]> = {
  gold: ['sztukę złota', 'sztuki złota', 'sztuk złota'],
  mithril: ['sztukę mithrilu', 'sztuki mithrilu', 'sztuk mithrilu'],
  faith: ['punkt wiary', 'punkty wiary', 'punktów wiary'],
  buildPoints: ['punkt budowlany', 'punkty budowlane', 'punktów budowlanych'],
  reputation: ['punkt reputacji', 'punkty reputacji', 'punktów reputacji'],
  energy: ['punkt energii', 'punkty energii', 'punktów energii'],
}

const grant: Record<Offer, (actor: Actor, amount: number) => Promise<void>> = {
  gold: (actor, amount) => actor.earn(amount),
  mithril: (actor, amount) => actor.give('mithril' satisfies Resource, amount),
  faith: (actor, amount) => actor.update({ faith: actor.row.faith + amount }),
  energy: (actor, amount) => actor.update({ energy: actor.row.energy + amount }),
  reputation: (actor, amount) => addReputation(actor.tx, actor.id, amount, 'pomoc w promocji gry'),
  // Punkty dostaje każdy dom gracza, także w innym mieście; wystawiony na sprzedaż już do niego nie należy.
  async buildPoints(actor, amount) {
    const built = await actor.tx
      .update(houses)
      .set({ buildPoints: sql`${houses.buildPoints} + ${amount}` })
      .where(and(eq(houses.ownerId, actor.id), isNull(houses.salePrice)))
      .returning({ id: houses.id })
    if (!built.length) {
      fail('Jeśli usiłujesz wymienić Valary na punkty budowlane, sprawdź, czy posiadasz dom.')
    }
  },
}

/** Nazwa nie może należeć do innego przedmiotu ani gracza. */
async function requireFreeName(actor: Actor, name: string): Promise<void> {
  const taken = async (table: PgTable<TableConfig>, column: Parameters<typeof eq>[0]) => {
    const rows = await actor.tx
      .select({ one: sql`1` })
      .from(table)
      .where(sql`lower(${column}) = lower(${name})`)
      .limit(1)
    return rows.length > 0
  }
  if (
    (await taken(items, items.name)) ||
    (await taken(itemCatalog, itemCatalog.name)) ||
    (await taken(players, players.name))
  ) {
    fail('Nazwa przedmiotu już zajęta!')
  }
}

export const premiumRouter = router({
  overview: page.query(async ({ ctx: { db, me } }) => {
    const rates = exchangeRates(me.level, await getSetting(db, 'day'))
    const points = await valarsOf(db, me.id)
    return {
      points,
      offers: OFFERS.map((offer) => ({
        offer,
        label: OFFER_LABELS[offer][2],
        rate: rates[offer],
        max: Math.floor(points.balance * rates[offer]),
      })),
      renamePrice: RENAME_PRICE,
      items: await db
        .select()
        .from(items)
        .where(
          and(eq(items.ownerId, me.id), eq(items.place, 'backpack'), inArray(items.type, [...RENAMEABLE])),
        )
        .orderBy(asc(items.type), asc(items.name)),
    }
  }),

  exchange: action
    .input(z.object({ offer: z.enum(OFFERS), amount: rules.amount }))
    .mutation(async ({ ctx: { actor, tx }, input: { offer, amount } }) => {
      const rate = exchangeRates(actor.row.level, await getSetting(tx, 'day'))[offer]
      const { price, spent, gained } = exchangeValars(amount, rate)
      if (price > (await valarsOf(tx, actor.id)).balance) {
        fail('Nie masz wystarczająco dużo Valarów, aby to zrobić!')
      }
      if (!gained) {
        fail(
          'Wybrałeś za mało Valarów do wymiany. Valary wymieniamy tylko w całości, nie dzielimy ich na części.',
        )
      }
      await spendValars(tx, actor.id, spent)
      await grant[offer](actor, gained)
      return done(
        `Wymieniłeś [b]${formatNumber(spent)}[/b] ${plural(spent, 'Valara', 'Valary', 'Valarów')} ` +
          `na [b]${formatNumber(gained)}[/b] ${plural(gained, ...OFFER_LABELS[offer])}.`,
      )
    }),

  renameItem: action
    .input(z.object({ itemId: rules.id, name: newName }))
    .mutation(async ({ ctx: { actor, tx }, input: { itemId, name } }) => {
      const item = await ownItem(tx, actor.id, itemId, 'backpack')
      if (!(RENAMEABLE as readonly ItemType[]).includes(item.type)) {
        fail('Nazwy tego przedmiotu nie można zmienić.')
      }
      await requireFreeName(actor, name)
      await spendValars(tx, actor.id, RENAME_PRICE)
      const spec = await removeItem(tx, item)
      await addItem(tx, { ownerId: actor.id }, { ...spec, name })
      return done(`Zmieniłeś nazwę przedmiotu na: [b]${escapeBBCode(name)}[/b].`)
    }),
})
