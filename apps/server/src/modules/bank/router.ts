import {
  ASTRAL,
  type AstralKind,
  astralLabel,
  escapeBBCode,
  formatNumber,
  isAstralPlanKind,
  phpRound,
  playerTag,
  RESOURCE_LABELS,
  RESOURCES,
  rules,
} from '@orodlin/shared'
import { and, asc, desc, eq, isNull, sum } from 'drizzle-orm'
import { z } from 'zod'
import { type Actor, giveGold, giveResource, resourcesOf } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import {
  addAstral,
  addAstralPlan,
  addItem,
  addPotion,
  detached,
  ownItem,
  ownPotion,
  removeItem,
  removePotion,
  takeAstral,
} from '../../core/inventory.ts'
import { describeItem } from '../../core/items.ts'
import { addLog } from '../../core/log.ts'
import { astralPieces, astralPlans, items, players, potions } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { addArrows, QUIVER } from '../equipment/service.ts'
import { bankDeposits, bankSafes } from './schema.ts'
import { depositPayout, safeLevel } from './service.ts'

/** Cena kolejnych poziomów zabezpieczeń skrytki. */
const SAFE_UPGRADES = [
  { gold: 100_000, mithril: 1500, adamantium: 1000, crystal: 500 },
  { gold: 500_000, mithril: 7500, adamantium: 5000, crystal: 2500 },
  { gold: 5_000_000, mithril: 50_000, adamantium: 50_000, crystal: 25_000 },
  { gold: 15_000_000, mithril: 100_000, adamantium: 75_000, crystal: 40_000 },
  { gold: 30_000_000, mithril: 150_000, adamantium: 100_000, crystal: 60_000 },
  { gold: 60_000_000, mithril: 250_000, adamantium: 150_000, crystal: 120_000 },
]
const DEPOSITS = {
  day: { resets: 11, interest: 1 },
  week: { resets: 77, interest: 10 },
}
const MIN_DEPOSIT = 1000
const WITHDRAWAL_FEE = 0.05

const inTown = page.meta({ at: 'town' })
const act = action.meta({ at: 'town' })
const atDwarves = action.meta({ at: 'ardulith' })
const gift = { playerId: rules.id, amount: rules.amount, note: z.string().trim().max(50).default('') }

async function recipient(actor: Actor, id: number) {
  if (id === actor.id) fail('Nie możesz dotować sam siebie!')
  const [player] = await actor.tx
    .select({ id: players.id, name: players.name })
    .from(players)
    .where(eq(players.id, id))
  return must(player, 'Nie ma takiego gracza!')
}

/** Zapisuje darowiznę w dziennikach obu stron i zwraca komunikat dla dającego. */
async function recordGift(actor: Actor, to: { id: number; name: string }, what: string, note: string) {
  const suffix = note ? `, z dopiskiem: „[b]${escapeBBCode(note)}[/b]”` : ''
  const message = `Przekazałeś graczowi ${playerTag(to)}: ${what}${suffix}.`
  await actor.log(message, 'bank')
  await addLog(actor.tx, to.id, `Gracz ${playerTag(actor)} przekazał Ci: ${what}${suffix}.`, 'bank')
  return done(message)
}

const astralKinds = Object.keys(ASTRAL) as [AstralKind, ...AstralKind[]]

export const bankRouter = router({
  overview: inTown.query(async ({ ctx }) => {
    const { me, db } = ctx
    const level = await safeLevel(db, me.id)
    const [deposits] = await db
      .select({ total: sum(bankDeposits.amount).mapWith(Number) })
      .from(bankDeposits)
      .where(eq(bankDeposits.playerId, me.id))
    const rows = await db.select().from(bankDeposits).where(eq(bankDeposits.playerId, me.id))
    return {
      gold: me.gold,
      bank: me.bank,
      resources: await resourcesOf(db, me.id),
      items: await db
        .select()
        .from(items)
        .where(and(eq(items.ownerId, me.id), eq(items.place, 'backpack')))
        .orderBy(asc(items.name), desc(items.power)),
      potions: await db
        .select()
        .from(potions)
        .where(and(eq(potions.ownerId, me.id), isNull(potions.marketPrice)))
        .orderBy(asc(potions.name)),
      safe: { level, max: SAFE_UPGRADES.length, next: SAFE_UPGRADES[level] ?? null },
      deposits: deposits?.total
        ? {
            total: deposits.total,
            expected: rows.reduce((all, d) => all + depositPayout(d), 0),
          }
        : null,
    }
  }),

  withdraw: act.input(z.object({ amount: rules.amount })).mutation(async ({ ctx, input }) => {
    await ctx.actor.payFromBank(input.amount)
    await ctx.actor.earn(input.amount)
    return done(`Wycofałeś ${formatNumber(input.amount)} sztuk złota.`)
  }),

  deposit: act.input(z.object({ amount: rules.amount })).mutation(async ({ ctx, input }) => {
    await ctx.actor.pay(input.amount)
    await ctx.actor.earnToBank(input.amount)
    return done(`Zdeponowałeś ${formatNumber(input.amount)} sztuk złota.`)
  }),

  sendGold: act.input(z.object(gift)).mutation(async ({ ctx, input }) => {
    const to = await recipient(ctx.actor, input.playerId)
    await ctx.actor.payFromBank(input.amount)
    await giveGold(ctx.tx, to.id, input.amount)
    return recordGift(ctx.actor, to, `${formatNumber(input.amount)} sztuk złota`, input.note)
  }),

  sendResource: act
    .input(z.object({ ...gift, resource: z.enum(RESOURCES) }))
    .mutation(async ({ ctx, input }) => {
      const to = await recipient(ctx.actor, input.playerId)
      await ctx.actor.take(input.resource, input.amount)
      await giveResource(ctx.tx, to.id, input.resource, input.amount)
      const what = `${RESOURCE_LABELS[input.resource]}, ${formatNumber(input.amount)} szt.`
      return recordGift(ctx.actor, to, what, input.note)
    }),

  sendItem: act.input(z.object({ ...gift, itemId: rules.id })).mutation(async ({ ctx, input }) => {
    const to = await recipient(ctx.actor, input.playerId)
    const item = await ownItem(ctx.tx, ctx.actor.id, input.itemId, 'backpack')
    const arrows = item.type === 'arrows'
    if (arrows && item.durability < QUIVER)
      fail(`Strzały przekazuje się pełnymi kołczanami, po ${QUIVER} sztuk.`)
    const spec = await removeItem(ctx.tx, item, input.amount)
    if (arrows) await addArrows(ctx.tx, to.id, spec, input.amount * QUIVER)
    else {
      const given = input.amount < item.amount ? detached(spec) : spec
      await addItem(ctx.tx, { ownerId: to.id }, given, { amount: input.amount })
    }
    return recordGift(ctx.actor, to, `${formatNumber(input.amount)} szt. ${describeItem(item)}`, input.note)
  }),

  sendPotion: act.input(z.object({ ...gift, potionId: rules.id })).mutation(async ({ ctx, input }) => {
    const to = await recipient(ctx.actor, input.playerId)
    const potion = await ownPotion(ctx.tx, ctx.actor.id, input.potionId)
    const spec = await removePotion(ctx.tx, potion, input.amount)
    await addPotion(ctx.tx, { ownerId: to.id }, spec, input.amount)
    const what = `${formatNumber(input.amount)} szt. [b]${escapeBBCode(potion.name)}[/b] (+${potion.power})`
    return recordGift(ctx.actor, to, what, input.note)
  }),

  upgradeSafe: act.mutation(async ({ ctx }) => {
    const { actor, tx } = ctx
    const level = await safeLevel(tx, actor.id)
    const cost = SAFE_UPGRADES[level]
    if (!cost) fail('Nie możesz zwiększyć zabezpieczeń, ponieważ już osiągnąłeś maksymalny poziom!')
    await actor.pay(cost.gold)
    await actor.take('mithril', cost.mithril)
    await actor.take('adamantium', cost.adamantium)
    await actor.take('crystal', cost.crystal)
    await tx
      .insert(bankSafes)
      .values({ playerId: actor.id, level: level + 1 })
      .onConflictDoUpdate({ target: bankSafes.playerId, set: { level: level + 1 } })
    return done(`Zwiększyłeś zabezpieczenia skrytki bankowej do poziomu ${level + 1}.`)
  }),

  astral: inTown.query(async ({ ctx }) => ({
    pieces: await ctx.db.select().from(astralPieces).where(eq(astralPieces.ownerId, ctx.me.id)),
    plans: await ctx.db.select().from(astralPlans).where(eq(astralPlans.ownerId, ctx.me.id)),
  })),

  mergeAstral: act
    .input(z.object({ kind: z.enum(['M', 'P', 'R', 'Y']), tier: z.number().int().min(0).max(6) }))
    .mutation(async ({ ctx, input }) => {
      const owner = { ownerId: ctx.actor.id }
      for (let piece = 0; piece < ASTRAL[input.kind].pieces; piece++) {
        if (!(await takeAstral(ctx.tx, owner, { ...input, piece }))) fail('Nie masz wszystkich fragmentów.')
      }
      await addAstralPlan(ctx.tx, owner, input)
      return done(`Skompletowałeś: ${astralLabel(input.kind, input.tier)}.`)
    }),

  sendAstral: act
    .input(
      z.object({
        playerId: rules.id,
        amount: rules.amount,
        kind: z.enum(astralKinds),
        tier: z.number().int().min(0).max(6),
        piece: z.number().int().min(0).max(14).default(0),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const to = await recipient(ctx.actor, input.playerId)
      const key = {
        kind: input.kind,
        tier: input.tier,
        piece: isAstralPlanKind(input.kind) ? input.piece : 0,
      }
      if (!(await takeAstral(ctx.tx, { ownerId: ctx.actor.id }, key, input.amount))) {
        fail('Nie masz takiej ilości tego komponentu!')
      }
      await addAstral(ctx.tx, { ownerId: to.id }, key, input.amount)
      const what = `[b]${astralLabel(key.kind, key.tier, key.piece)}[/b], ${input.amount} szt.`
      return recordGift(ctx.actor, to, what, '')
    }),

  // --- Krasnoludzki Bank w Agarakar ----------------------------------------------
  deposits: page.meta({ at: 'ardulith' }).query(async ({ ctx }) => ({
    deposits: await ctx.db
      .select()
      .from(bankDeposits)
      .where(eq(bankDeposits.playerId, ctx.me.id))
      .orderBy(asc(bankDeposits.resetsLeft), asc(bankDeposits.id)),
    minimum: MIN_DEPOSIT,
    feePercent: WITHDRAWAL_FEE * 100,
  })),

  openDeposit: atDwarves
    .input(
      z.object({
        term: z.enum(['day', 'week']),
        count: z.number().int().min(1).max(10),
        amount: rules.amount.min(MIN_DEPOSIT, `Minimalna kwota na założenie lokaty: ${MIN_DEPOSIT}`),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { resets, interest } = DEPOSITS[input.term]
      await ctx.actor.pay(input.amount * input.count, 'Nie masz wystarczającej ilości złota!')
      await ctx.tx.insert(bankDeposits).values(
        Array.from({ length: input.count }, () => ({
          playerId: ctx.actor.id,
          amount: input.amount,
          interest,
          resetsLeft: resets,
        })),
      )
      return done(
        `Utworzono lokaty: ${input.count}, w wysokości ${formatNumber(input.amount)} sztuk złota każda.`,
      )
    }),

  closeDeposit: atDwarves.input(z.object({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const [deposit] = await ctx.tx
      .delete(bankDeposits)
      .where(and(eq(bankDeposits.id, input.id), eq(bankDeposits.playerId, ctx.actor.id)))
      .returning()
    const payout = phpRound(must(deposit, 'Nie masz takiej lokaty.').amount * (1 - WITHDRAWAL_FEE))
    await ctx.actor.earn(payout)
    return done(`Wycofałeś ${formatNumber(payout)} sztuk złota.`)
  }),
})
