import {
  escapeBBCode,
  formatNumber,
  type ItemType,
  plural,
  RESOURCE_LABELS,
  type Resource,
  rules,
} from '@orodlin/shared'
import { and, asc, eq, inArray, sql } from 'drizzle-orm'
import type { PgTable, TableConfig } from 'drizzle-orm/pg-core'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addItem, ownItem, removeItem } from '../../core/inventory.ts'
import { itemCatalog, items, players } from '../../core/schema.ts'
import { getSetting } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { addBuildPoints } from '../houses/service.ts'
import { addReputation } from '../players/service.ts'
import { exchange, exchangeRates, OFFERS, type Offer } from './exchange.ts'
import { metalInName } from './metallurgy.ts'
import { premiumPoints } from './schema.ts'
import { premiumPointsOf } from './service.ts'

const RENAME_PRICE = 50
const MAX_NAME = 25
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
const NOT_ENOUGH = 'Nie masz wystarczająco dużo Valarów, aby to zrobić!'

const newName = z
  .string()
  .trim()
  .max(MAX_NAME, `Nazwa przedmiotu nie może mieć więcej niż ${MAX_NAME} znaków.`)
  .refine(
    (name) =>
      !RESERVED.includes(name) &&
      (rules.itemName.safeParse(name).success || rules.characterName.safeParse(name).success),
    'Zły format nazwy!',
  )

async function pay(actor: Actor, points: number): Promise<void> {
  const paid = await actor.tx
    .update(premiumPoints)
    .set({ balance: sql`${premiumPoints.balance} - ${points}` })
    .where(and(eq(premiumPoints.playerId, actor.id), sql`${premiumPoints.balance} >= ${points}`))
    .returning()
  if (!paid.length) fail(NOT_ENOUGH)
}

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
  async buildPoints(actor, amount) {
    if (!(await addBuildPoints(actor.tx, actor.id, amount, actor.row.location))) {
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
    const points = await premiumPointsOf(db, me.id)
    return {
      points,
      offers: OFFERS.map((offer) => ({
        offer,
        label: OFFER_LABELS[offer][2],
        rate: rates[offer],
        max: exchange(points.balance, rates[offer]).gained,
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
    .input(z.object({ offer: z.enum(OFFERS), points: rules.amount }))
    .mutation(async ({ ctx: { actor, tx }, input }) => {
      const rate = exchangeRates(actor.row.level, await getSetting(tx, 'day'))[input.offer]
      const { spent, gained } = exchange(input.points, rate)
      if (!gained) {
        fail(
          'Wybrałeś za mało Valarów do wymiany. Valary wymieniamy tylko w całości, nie dzielimy ich na części.',
        )
      }
      await pay(actor, spent)
      await grant[input.offer](actor, gained)
      return done(
        `Wymieniłeś [b]${formatNumber(spent)}[/b] ${plural(spent, 'Valara', 'Valary', 'Valarów')} ` +
          `na [b]${formatNumber(gained)}[/b] ${plural(gained, ...OFFER_LABELS[input.offer])}.`,
      )
    }),

  renameItem: action
    .input(z.object({ itemId: rules.id, name: newName }))
    .mutation(async ({ ctx: { actor, tx }, input: { itemId, name } }) => {
      const item = await ownItem(tx, actor.id, itemId, 'backpack')
      if (!(RENAMEABLE as readonly ItemType[]).includes(item.type)) {
        fail('Nazwy tego przedmiotu nie można zmienić.')
      }
      // Huta rozpoznaje metal po końcówce nazwy, więc nazwa nie może udawać droższego.
      const metal = metalInName(name)
      if (metal && metal !== metalInName(item.name)) {
        fail(`Ten przedmiot nie zawiera surowca: ${RESOURCE_LABELS[metal]}.`)
      }
      await requireFreeName(actor, name)
      await pay(actor, RENAME_PRICE)
      const spec = await removeItem(tx, item)
      await addItem(tx, { ownerId: actor.id }, { ...spec, name })
      return done(`Zmieniłeś nazwę przedmiotu na: [b]${escapeBBCode(name)}[/b].`)
    }),
})
