import { escapeBBCode, formatNumber, rules } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { addItem } from '../../core/inventory.ts'
import { itemCatalog, playerSpells, spells } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { staffDice } from '../combat/service.ts'
import { ENCHANTMENT_EFFECTS, ENCHANTMENTS } from './enchanting.ts'

/** Wartość kupionego przedmiotu przy odsprzedaży, jako część ceny. */
const RESALE_PART = 0.75

const act = action.meta({ at: 'town' })
const byId = z.object({ id: rules.id })

export const towerRouter = router({
  overview: page.meta({ at: 'town' }).query(async ({ ctx }) => {
    const { me, db } = ctx
    const known = await db
      .select({ id: playerSpells.spellId })
      .from(playerSpells)
      .where(eq(playerSpells.playerId, me.id))
    const wares = await db
      .select()
      .from(itemCatalog)
      .where(eq(itemCatalog.shop, 'tower'))
      .orderBy(asc(itemCatalog.value), asc(itemCatalog.id))
    return {
      town: me.location,
      spells: (await db.select().from(spells).orderBy(asc(spells.level), asc(spells.id))).map((spell) => ({
        ...spell,
        effect: spell.kind === 'utility' ? ENCHANTMENT_EFFECTS[ENCHANTMENTS[spell.id]!] : null,
        known: known.some(({ id }) => id === spell.id),
      })),
      capes: wares.filter(({ type }) => type === 'cape'),
      staffs: wares
        .filter(({ type }) => type === 'staff')
        .map((staff) => {
          // Najsłabszy i najsilniejszy rzut mocy różdżki w rękach tego gracza.
          const step = (10 * me.level) / staffDice(staff)
          return { ...staff, minPower: Math.floor(step), maxPower: Math.floor(step * staffDice(staff)) }
        }),
    }
  }),

  buySpell: act.input(byId).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const [found] = await tx.select().from(spells).where(eq(spells.id, input.id))
    const spell = must(found, 'Nie ma takiego czaru!')
    const [known] = await tx
      .select()
      .from(playerSpells)
      .where(and(eq(playerSpells.playerId, actor.id), eq(playerSpells.spellId, spell.id)))
    if (known) fail('Masz już taki czar!')
    if (spell.level > actor.row.level) fail('Twój poziom jest za niski dla tej rzeczy!')
    if (spell.kind !== 'utility' && actor.row.class !== 'mage') {
      fail('Tylko mag może używać tego typu czarów!')
    }
    await actor.pay(spell.price, 'Nie stać cię!')
    await tx.insert(playerSpells).values({ playerId: actor.id, spellId: spell.id })
    return done(
      `${actor.gendered('Zapłaciłeś', 'Zapłaciłaś')} [b]${formatNumber(spell.price)}[/b] sztuk złota ` +
        `i ${actor.gendered('kupiłeś', 'kupiłaś')} za to nowy czar: [b]${spell.name}[/b].`,
    )
  }),

  buyItem: act.input(byId).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const [found] = await tx
      .select()
      .from(itemCatalog)
      .where(and(eq(itemCatalog.id, input.id), eq(itemCatalog.shop, 'tower')))
    const { id: _id, shop: _shop, ...ware } = must(found, 'Nie ma takiego przedmiotu!')
    if (ware.minLevel > actor.row.level) fail('Twój poziom jest za niski dla tej rzeczy!')
    if (actor.row.class !== 'mage') fail('Tylko mag może używać tych przedmiotów!')
    await actor.pay(ware.value, 'Nie stać cię!')
    const bought = { ...ware, value: Math.ceil(ware.value * RESALE_PART) }
    // Szaty i różdżki z wieży nie układają się w stosy.
    await addItem(tx, { ownerId: actor.id }, bought, { fits: () => false })
    return done(
      `${actor.gendered('Zapłaciłeś', 'Zapłaciłaś')} [b]${formatNumber(ware.value)}[/b] sztuk złota ` +
        `i ${actor.gendered('kupiłeś', 'kupiłaś')} za to nowy przedmiot: [b]${escapeBBCode(ware.name)}[/b].`,
    )
  }),
})
