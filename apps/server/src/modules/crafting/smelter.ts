import { formatDecimal, formatNumber, plural, RESOURCE_LABELS, type Resource, rules } from '@orodlin/shared'
import { and, asc, desc, eq, inArray, lte } from 'drizzle-orm'
import { z } from 'zod'
import { type Actor, resourcesOf } from '../../core/actor.ts'
import { artisanBonus, useSkill } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem, ownItem, removeItem } from '../../core/inventory.ts'
import { type Item, items } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import {
  affordableBars,
  energyPerBar,
  MAX_SMELTER_LEVEL,
  meltOre,
  metalOf,
  metalRank,
  REINFORCER_TRAITS,
  REINFORCERS,
  reinforceCost,
  reinforceExp,
  reinforceStrength,
  reinforceSucceeds,
  SMELTER_COSTS,
  SMELTING,
  SMITH_ITEMS,
  type SmithItem,
  scrapCosts,
  scrapExp,
  scrapItems,
} from './metallurgy.ts'
import { craftPlans, smelters } from './schema.ts'
import { METALS, type Metal } from './smithing.ts'
import { energyText } from './works.ts'

const HERE = { at: 'ardulith', alive: true } as const
const SKILL_PER_SCRAP = 0.01
const TOO_LOW = 'Zbyt niski poziom huty.'

const smelterLevel = async (db: Executor, playerId: number): Promise<number> => {
  const [row] = await db.select().from(smelters).where(eq(smelters.playerId, playerId))
  return row?.level ?? 0
}
const smithItems = (db: Executor, playerId: number, types: readonly SmithItem[] = SMITH_ITEMS) =>
  db
    .select()
    .from(items)
    .where(and(eq(items.ownerId, playerId), eq(items.place, 'backpack'), inArray(items.type, [...types])))
    .orderBy(asc(items.type), asc(items.minLevel), asc(items.name))
const isSmithItem = (item: Item): boolean => (SMITH_ITEMS as readonly string[]).includes(item.type)

/** Sztabki zużyte na wykucie takiego przedmiotu (według planu kowalskiego). */
async function barsIn(db: Executor, item: Item): Promise<number> {
  const [plan] = await db
    .select({ bars: craftPlans.materials })
    .from(craftPlans)
    .where(
      and(
        eq(craftPlans.craft, 'smithy'),
        eq(craftPlans.type, item.type),
        lte(craftPlans.level, Math.max(item.minLevel, 1)),
      ),
    )
    .orderBy(desc(craftPlans.level))
    .limit(1)
  return plan!.bars
}

interface ScrapTotals {
  recovered: number
  maxBars: number
  energy: number
}
async function scrap(actor: Actor, batch: readonly { item: Item; amount: number }[]) {
  const level = await smelterLevel(actor.tx, actor.id)
  let coal = 0
  let energy = 0
  for (const { item, amount } of batch) {
    const metal = metalOf(item.name)
    if (metalRank(metal) > level) fail(TOO_LOW)
    const costs = scrapCosts(metal, item.type, item.minLevel)
    coal += costs.coal * amount
    energy += costs.energy * amount
  }
  energy = Math.round(energy * 100) / 100
  await actor.spendEnergy(energy, 'Nie masz energii, aby przetopić ekwipunek.')
  await actor.take(
    'coal',
    coal,
    `Masz za mało węgla, by rozgrzać piece! Potrzebujesz ${formatNumber(coal)} ${plural(coal, 'bryłki', 'bryłek', 'bryłek')} węgla.`,
  )

  const smelting = await useSkill(actor, 'smelting')
  const totals = new Map<Metal, ScrapTotals>()
  let count = 0
  for (const { item, amount } of batch) {
    const metal = metalOf(item.name)
    const bars = await barsIn(actor.tx, item)
    const total = totals.get(metal) ?? { recovered: 0, maxBars: 0, energy: 0 }
    total.recovered += scrapItems(metal, item.minLevel, amount, bars, smelting)
    total.maxBars += bars * amount
    total.energy += scrapCosts(metal, item.type, item.minLevel).energy * amount
    totals.set(metal, total)
    count += amount
    await removeItem(actor.tx, item, amount)
  }
  let exp = 0
  const gained: string[] = []
  for (const [metal, total] of totals) {
    exp += scrapExp(metal, total.energy, total.recovered, total.maxBars)
    if (!total.recovered) continue
    await actor.give(metal, total.recovered)
    gained.push(`${RESOURCE_LABELS[metal]}: [b]${formatNumber(total.recovered)}[/b]`)
  }
  const skill = Math.round(count * SKILL_PER_SCRAP * 100) / 100
  await actor.raise('smelting', skill)
  const levelUp = await actor.gainExp(exp)
  const result = gained.length
    ? `Uzyskałeś: ${gained.join(', ')}.`
    : 'Nie udało się odzyskać ani jednej sztabki.'
  return done(
    `${result} Zdobywasz [b]${formatDecimal(skill)}[/b] poziomu w umiejętności hutnictwo i ` +
      `[b]${formatNumber(exp)}[/b] PD. Zużyłeś na to ${energyText(energy)}. ${levelUp}`.trim(),
    { tone: gained.length ? 'success' : 'danger' },
  )
}

export const smelterRouter = router({
  overview: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const level = await smelterLevel(db, me.id)
    const stock = await resourcesOf(db, me.id)
    const skill = me.smelting + artisanBonus(me, me.smelting)
    return {
      level,
      next:
        level < MAX_SMELTER_LEVEL
          ? { level: level + 1, cost: SMELTER_COSTS[level]!, metals: METALS.slice(0, level + 1) }
          : null,
      ores: {
        copper_ore: stock.copper_ore,
        tin_ore: stock.tin_ore,
        zinc_ore: stock.zinc_ore,
        iron_ore: stock.iron_ore,
        coal: stock.coal,
      },
      energy: me.energy,
      metals: METALS.slice(0, level).map((metal) => ({
        metal,
        ores: SMELTING[metal].ores,
        max: affordableBars(metal, stock),
        energy: energyPerBar(metal, skill),
      })),
    }
  }),
  upgrade: action.meta(HERE).mutation(async ({ ctx: { actor, tx } }) => {
    const level = await smelterLevel(tx, actor.id)
    const cost = SMELTER_COSTS[level]
    if (cost === undefined) fail('Nie możesz więcej rozbudowywać huty!')
    await actor.pay(cost, 'Nie masz tyle sztuk złota!')
    await tx
      .insert(smelters)
      .values({ playerId: actor.id, level: level + 1 })
      .onConflictDoUpdate({ target: smelters.playerId, set: { level: level + 1 } })
    return done(`Rozbudowałeś swoją hutę do poziomu ${level + 1}.`)
  }),
  smelt: action
    .meta(HERE)
    .input(z.object({ metal: z.enum(METALS), amount: rules.amount }))
    .mutation(async ({ ctx: { actor, tx }, input: { metal, amount } }) => {
      if (metalRank(metal) > (await smelterLevel(tx, actor.id))) fail(TOO_LOW)
      const possible = Math.min(amount, affordableBars(metal, await actor.resources()))
      if (!possible) fail('Nie masz minerałów potrzebnych do wytapiania tego surowca!')
      const melt = meltOre(metal, possible, await useSkill(actor, 'smelting'), actor.row.energy)
      if (!melt.attempts) fail('Nie masz energii, aby wytapiać surowce.')
      await actor.spendEnergy(melt.energy)
      for (const [ore, needed] of Object.entries(SMELTING[metal].ores) as [Resource, number][]) {
        await actor.take(ore, needed * melt.attempts)
      }
      await actor.give(metal, melt.bars)
      const skill = Math.round(melt.skill * 1000) / 1000
      await actor.raise('smelting', skill)
      const levelUp = await actor.gainExp(melt.exp)
      return done(
        `Uzyskałeś ${RESOURCE_LABELS[metal].toLowerCase()}: [b]${formatNumber(melt.bars)}[/b] ` +
          `(prób: ${formatNumber(melt.attempts)}). Zdobywasz [b]${formatDecimal(skill)}[/b] poziomu ` +
          `w umiejętności hutnictwo i [b]${formatNumber(melt.exp)}[/b] PD. ` +
          `Zużyłeś na to ${energyText(melt.energy)}. ${levelUp}`.trim(),
        { tone: melt.bars ? 'success' : 'danger' },
      )
    }),

  gear: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const level = await smelterLevel(db, me.id)
    const rows = await smithItems(db, me.id)
    const { coal } = await resourcesOf(db, me.id)
    return {
      coal,
      energy: me.energy,
      level,
      items: rows.map((item) => {
        const metal = metalOf(item.name)
        return {
          ...item,
          type: item.type as SmithItem,
          metal,
          costs: scrapCosts(metal, item.type, item.minLevel),
          possible: metalRank(metal) <= level,
        }
      }),
    }
  }),
  scrap: action
    .meta(HERE)
    .input(z.object({ itemId: rules.id, amount: rules.amount }))
    .mutation(async ({ ctx: { actor, tx }, input }) => {
      const item = await ownItem(tx, actor.id, input.itemId, 'backpack')
      if (!isSmithItem(item)) fail('Tego przedmiotu nie da się przetopić.')
      if (input.amount > item.amount) fail('Nie masz tylu sztuk tego przedmiotu.')
      return scrap(actor, [{ item, amount: input.amount }])
    }),
  scrapAll: action
    .meta(HERE)
    .input(z.object({ type: z.enum(SMITH_ITEMS) }))
    .mutation(async ({ ctx: { actor, tx }, input }) => {
      const rows = await smithItems(tx, actor.id, [input.type])
      if (!rows.length) fail('Nie masz takiego przedmiotu!')
      return scrap(
        actor,
        rows.map((item) => ({ item, amount: item.amount })),
      )
    }),

  reinforcing: page.meta(HERE).query(async ({ ctx: { db, me } }) => {
    const rows = await smithItems(db, me.id)
    const { adamantium, crystal, meteor } = await resourcesOf(db, me.id)
    return {
      artisan: me.class === 'artisan',
      energy: me.energy,
      stock: { adamantium, crystal, meteor },
      items: rows
        .filter((item) => !item.reinforced)
        .map((item) => ({
          ...item,
          type: item.type as SmithItem,
          costs: Object.fromEntries(
            REINFORCERS.map((mineral) => [mineral, reinforceCost(mineral, item.type, item.minLevel)]),
          ) as Record<(typeof REINFORCERS)[number], number>,
        })),
    }
  }),
  reinforce: action
    .meta(HERE)
    .input(z.object({ itemId: rules.id, mineral: z.enum(REINFORCERS) }))
    .mutation(async ({ ctx: { actor, tx }, input: { itemId, mineral } }) => {
      if (actor.row.class !== 'artisan') fail('Tylko rzemieślnik może wzmacniać przedmioty.')
      const item = await ownItem(tx, actor.id, itemId, 'backpack')
      if (!isSmithItem(item)) fail('Tego przedmiotu nie da się wzmocnić.')
      if (item.reinforced) fail('Przedmiot był już wzmacniany!')
      const { minLevel: level } = item
      const metal = metalOf(item.name)
      const traits = REINFORCER_TRAITS[mineral]
      await actor.spendEnergy(level, 'Nie masz energii, aby wzmocnić przedmiot.')
      await actor.take(
        mineral,
        reinforceCost(mineral, item.type, level),
        'Nie masz minerałów potrzebnych do wzmocnienia tego przedmiotu!',
      )
      const smelting = await useSkill(actor, 'smelting')
      const succeeded = reinforceSucceeds(metal, mineral, smelting)
      const spec = await removeItem(tx, item)
      const skill = succeeded ? level / 50 : level / 100
      await actor.raise('smelting', skill)
      const skillText = `[b]${formatDecimal(skill)}[/b] poziomu w umiejętności hutnictwo`
      if (!succeeded) {
        return done(
          `Niestety nie udało Ci się wzmocnić przedmiotu i uległ on zniszczeniu. Zdobywasz ${skillText}.`,
          { tone: 'danger' },
        )
      }
      const strength = reinforceStrength(mineral, level, smelting)
      await addItem(
        tx,
        { ownerId: actor.id },
        {
          ...spec,
          reinforced: true,
          power: item.power + (traits.power ? strength : 0),
          agilityPenalty: item.agilityPenalty - (traits.agility ? strength : 0),
        },
      )
      const exp = reinforceExp(metal, level)
      const levelUp = await actor.gainExp(exp)
      return done(
        `Udało Ci się wzmocnić przedmiot o ${formatNumber(strength)} ${traits.effect}. ` +
          `Zdobywasz ${skillText} i [b]${formatNumber(exp)}[/b] PD. ${levelUp}`.trim(),
      )
    }),
})
