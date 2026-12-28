import { ITEM_TYPE_LABELS, type ItemType, rules } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { itemCatalog, monsters, type Shop, spells } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import { addCraftPlan } from '../crafting/service.ts'
import { record, staffAction, staffPage } from './access.ts'

const smith = staffAction('adminStuff')

const MAX_STAT = 1_000_000_000
const whole = (min: number, max = MAX_STAT) =>
  z
    .number({ error: 'Podaj liczbę' })
    .int('Podaj liczbę całkowitą')
    .min(min, `Najmniej ${min}`)
    .max(max, 'Podana liczba jest za duża')
const name = rules.text(60, 'Nazwa').regex(/^[^[\]]*$/, 'Nazwa nie może zawierać nawiasów kwadratowych')
const level = whole(1, 1000)

// --- przedmioty --------------------------------------------------------------------
/** Sklep, który sprzedaje dany rodzaj przedmiotu. Pierścieni nie ma w żadnym katalogu. */
const SHOP_OF = {
  weapon: 'weapons',
  armor: 'armor',
  helmet: 'armor',
  legs: 'armor',
  shield: 'armor',
  bow: 'bows',
  arrows: 'bows',
  staff: 'tower',
  cape: 'tower',
} as const satisfies Partial<Record<ItemType, Shop>>
type SoldType = keyof typeof SHOP_OF
const SOLD_TYPES = Object.keys(SHOP_OF) as [SoldType, ...SoldType[]]

const item = z.object({
  name,
  type: z.enum(SOLD_TYPES, { error: 'Wybierz rodzaj przedmiotu' }),
  value: rules.amount,
  power: whole(0),
  minLevel: level,
  agilityPenalty: whole(-100, 100),
  speedBonus: whole(0),
  durability: whole(1),
  repairCost: whole(0),
  twoHanded: z.boolean(),
})
/** Z różdżek i szat liczy się tylko moc, cena i poziom; nie zużywają się ani nie ciążą. */
const MAGIC_WARE = { agilityPenalty: 0, speedBonus: 0, durability: 1, repairCost: 0 }
const isTwoHanded = (type: ItemType, chosen: boolean) => type === 'bow' || (type === 'weapon' && chosen)

// --- potwory -----------------------------------------------------------------------
const MONSTER_HOMES = ['altara', 'ardulith', 'town3'] as const
const power = z
  .number({ error: 'Podaj liczbę' })
  .positive('Podaj liczbę większą od zera')
  .max(MAX_STAT, 'Podana liczba jest za duża')
const monster = z
  .object({
    name,
    level,
    hp: whole(1),
    agility: power,
    strength: power,
    speed: power,
    endurance: power,
    goldMin: whole(0),
    goldMax: whole(0),
    expMin: whole(0),
    expMax: whole(0),
    location: z.enum(MONSTER_HOMES).nullable(),
    description: z.string().trim().max(10_000, 'Opis: najwyżej 10000 znaków'),
  })
  .refine((beast) => beast.goldMin <= beast.goldMax, {
    path: ['goldMax'],
    error: 'Maksimum złota jest mniejsze od minimum',
  })
  .refine((beast) => beast.expMin <= beast.expMax, {
    path: ['expMax'],
    error: 'Maksimum doświadczenia jest mniejsze od minimum',
  })

// --- plany i czary -----------------------------------------------------------------
const PLAN_TYPES = {
  smithy: ['weapon', 'armor', 'helmet', 'shield', 'legs'],
  sawmill: ['bow', 'arrows'],
} as const satisfies Record<string, readonly ItemType[]>
const plan = z.discriminatedUnion('craft', [
  z.object({ craft: z.literal('smithy'), type: z.enum(PLAN_TYPES.smithy, { error: 'Wybierz rodzaj' }) }),
  z.object({ craft: z.literal('sawmill'), type: z.enum(PLAN_TYPES.sawmill, { error: 'Wybierz rodzaj' }) }),
])
const planStats = z.object({
  name,
  price: rules.amount,
  level,
  materials: whole(1, 100_000),
  twoHanded: z.boolean(),
})
const SPELL_KINDS = { battle: 'bojowy', defence: 'obronny' } as const

export const catalogueRouter = router({
  addItem: smith.input(item).mutation(async ({ ctx, input }) => {
    const { tx, actor } = ctx
    const shop = SHOP_OF[input.type]
    const [taken] = await tx
      .select({ id: itemCatalog.id })
      .from(itemCatalog)
      .where(and(eq(itemCatalog.shop, shop), eq(itemCatalog.name, input.name)))
    if (taken) fail('W tym sklepie jest już przedmiot o takiej nazwie.')
    const { durability, ...stats } = shop === 'tower' ? { ...input, ...MAGIC_WARE } : input
    await tx.insert(itemCatalog).values({
      ...stats,
      shop,
      durability,
      maxDurability: durability,
      twoHanded: isTwoHanded(input.type, input.twoHanded),
    })
    const type = ITEM_TYPE_LABELS[input.type].toLowerCase()
    await record(ctx, `Nowy przedmiot w sklepie: ${input.name} (${type}).`)
    return done(
      `${actor.gendered('Dodałeś', 'Dodałaś')} ${input.name} jako: ${type}, z siłą ${input.power}, za ${input.value} sztuk złota.`,
    )
  }),

  monsters: staffPage('adminStuff').query(({ ctx }) =>
    ctx.db
      .select({
        id: monsters.id,
        name: monsters.name,
        level: monsters.level,
        location: monsters.location,
      })
      .from(monsters)
      .orderBy(asc(monsters.level), asc(monsters.id)),
  ),

  monster: staffPage('adminStuff')
    .input(z.object({ id: rules.id }))
    .query(async ({ ctx, input }) => {
      const [row] = await ctx.db.select().from(monsters).where(eq(monsters.id, input.id))
      return must(row, 'Nie ma takiego potwora.')
    }),

  addMonster: smith.input(monster).mutation(async ({ ctx, input }) => {
    await ctx.tx.insert(monsters).values(input)
    await record(ctx, `Nowy potwór: ${input.name}.`)
    return done(`${ctx.actor.gendered('Dodałeś', 'Dodałaś')} potwora: ${input.name}.`)
  }),

  editMonster: smith.input(z.object({ id: rules.id }).and(monster)).mutation(async ({ ctx, input }) => {
    const { id, ...stats } = input
    const [row] = await ctx.tx
      .update(monsters)
      .set(stats)
      .where(eq(monsters.id, id))
      .returning({ name: monsters.name })
    const { name } = must(row, 'Nie ma takiego potwora.')
    await record(ctx, `Zmiana potwora: ${name}.`)
    const changed = ctx.actor.gendered('Zmieniłeś', 'Zmieniłaś')
    return done(`Edycja zakończona pomyślnie. ${changed} statystyki potworowi: ${name}.`)
  }),

  addSpell: smith
    .input(
      z.object({
        name,
        kind: z.enum(['battle', 'defence'], { error: 'Wybierz rodzaj czaru' }),
        price: rules.amount,
        level,
        power: power.max(1000, 'Podana liczba jest za duża'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const [taken] = await ctx.tx.select({ id: spells.id }).from(spells).where(eq(spells.name, input.name))
      if (taken) fail('Jest już czar o takiej nazwie.')
      await ctx.tx.insert(spells).values(input)
      await record(ctx, `Nowy czar: ${input.name}.`)
      return done(
        `${ctx.actor.gendered('Dodałeś', 'Dodałaś')} czar ${input.name} jako czar ${SPELL_KINDS[input.kind]} z siłą ${input.power} kosztujący ${input.price} dla graczy, którzy osiągnęli poziom ${input.level}.`,
      )
    }),

  /** Plan u kowala (surowcem są sztabki) albo w tartaku (kłody). */
  addPlan: smith.input(planStats.and(plan)).mutation(async ({ ctx, input }) => {
    const twoHanded = isTwoHanded(input.type, input.twoHanded)
    if (!(await addCraftPlan(ctx.tx, { ...input, twoHanded }))) fail('Jest już plan o takiej nazwie.')
    const place = input.craft === 'smithy' ? 'u kowala' : 'w tartaku'
    await record(ctx, `Nowy plan ${place}: ${input.name}.`)
    return done(
      `${ctx.actor.gendered('Dodałeś', 'Dodałaś')} plan ${place}: ${input.name}, za ${input.price} sztuk złota.`,
    )
  }),
})
