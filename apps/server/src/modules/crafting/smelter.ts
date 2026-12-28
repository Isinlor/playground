import {
  formatDecimal,
  formatNumber,
  phpRound,
  plural,
  RESOURCE_LABELS,
  type Resource,
  rules,
} from '@orodlin/shared'
import { and, asc, eq, inArray } from 'drizzle-orm'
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
  meltScrap,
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
  smeltingChance,
} from './metallurgy.ts'
import { smelters } from './schema.ts'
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

/**
 * Przetapia stosy jednego lub wielu przedmiotów. Przy całej grupie (`bulk`) PD dają tylko metale,
 * z których coś odzyskano, a jeśli nie odzyskano niczego, węgiel zostaje.
 */
async function scrap(actor: Actor, stacks: readonly Item[], bulk = false) {
  const level = await smelterLevel(actor.tx, actor.id)
  let coal = 0
  let energy = 0
  for (const stack of stacks) {
    if (metalRank(metalOf(stack.name)) > level) fail(TOO_LOW)
    const costs = scrapCosts(stack)
    coal += costs.coal
    energy += costs.energy
  }
  if (energy > actor.row.energy) fail('Nie masz energii, aby przetopić ekwipunek.')
  if (coal > (await actor.amountOf('coal'))) {
    fail(
      `Masz za mało węgla, by rozgrzać piece! Potrzebujesz ${formatNumber(coal)} ` +
        `${plural(coal, 'bryłki', 'bryłek', 'bryłek')} węgla.`,
    )
  }

  const smelting = await useSkill(actor, 'smelting')
  const totals = new Map<Metal, { recovered: number; maxBars: number; energy: number }>()
  let count = 0
  for (const stack of stacks) {
    const metal = metalOf(stack.name)
    const { recovered, maxBars } = meltScrap(stack, smelting)
    const total = totals.get(metal) ?? { recovered: 0, maxBars: 0, energy: 0 }
    totals.set(metal, {
      recovered: total.recovered + recovered,
      maxBars: total.maxBars + maxBars,
      energy: total.energy + scrapCosts(stack).energy,
    })
    count += stack.amount
  }
  let exp = 0
  const gained: string[] = []
  for (const [metal, total] of totals) {
    if (total.recovered || !bulk) exp += scrapExp(metal, total.energy, total.recovered, total.maxBars)
    if (!total.recovered) continue
    await actor.give(metal, total.recovered)
    gained.push(`${RESOURCE_LABELS[metal]}: [b]${formatNumber(total.recovered)}[/b]`)
  }
  await actor.spendEnergy(energy)
  if (gained.length || !bulk) await actor.take('coal', coal)
  const skill = count * SKILL_PER_SCRAP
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
        energy: energyPerBar(metal, smeltingChance(metal, skill)),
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
      const melt = meltOre(metal, possible, await useSkill(actor, 'smelting'), actor.row.energy)
      await actor.spendEnergy(melt.energy)
      for (const [ore, needed] of Object.entries(SMELTING[metal].ores) as [Resource, number][]) {
        await actor.take(ore, needed * melt.attempts)
      }
      await actor.give(metal, melt.bars)
      const skill = phpRound(melt.skill, 3)
      await actor.raise('smelting', skill)
      const levelUp = await actor.gainExp(melt.exp)
      if (!melt.attempts) {
        return done('Nie uzyskałeś ani jednej sztabki: zabrakło Ci minerałów albo energii.', {
          tone: 'danger',
        })
      }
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
          costs: scrapCosts({ ...item, amount: 1 }),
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
      const amount = Math.min(input.amount, item.amount)
      const result = await scrap(actor, [{ ...item, amount }])
      await removeItem(tx, item, amount)
      return result
    }),
  scrapAll: action
    .meta(HERE)
    .input(z.object({ type: z.enum(SMITH_ITEMS) }))
    .mutation(async ({ ctx: { actor, tx }, input }) => {
      const rows = await smithItems(tx, actor.id, [input.type])
      if (!rows.length) fail('Nie masz takiego przedmiotu!')
      const result = await scrap(actor, rows, true)
      for (const item of rows) await removeItem(tx, item, item.amount)
      return result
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
          // Sztuka oddzielona od stosu traci zaklęcie.
          magic: item.magic && item.amount === 1,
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
