import {
  formatDecimal,
  formatNumber,
  growingCost,
  plural,
  RESOURCE_GENITIVE,
  type Town,
} from '@orodlin/shared'
import { and, eq, gt, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { useSkill } from '../../core/bonuses.ts'
import { fail, must } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { type Farm, type FarmField, farmFields, farms, type Herb } from './schema.ts'

/** Miasta, za których murami można założyć farmę. */
export const FARM_TOWNS = ['altara', 'ardulith'] as const satisfies readonly Town[]
export type FarmTown = (typeof FARM_TOWNS)[number]

/** Mithril za pierwszy obszar; kolejny kosztuje tyle razy więcej, ile obszarów gracz już ma. */
export const LAND_PRICE = 15
export const EQUIPMENT_PRICE = { gold: 1000, pine: 10 }
/** Na tyle obsianych albo zebranych obszarów i wysuszonych paczek nasion starcza punkt energii. */
const TASKS_PER_ENERGY = 5
export const HERBS_PER_PACK = 5
/** Suszenie nie udaje się raz na tyle paczek. */
const DRYING_ROLLS = 20
const PACKS_PER_SKILL = 100
const FIELDS_PER_SKILL = 5

export const EQUIPMENT = ['glasshouses', 'irrigation', 'creepers'] as const
export type Equipment = (typeof EQUIPMENT)[number]
const EQUIPMENT_TEXTS: Record<Equipment, { bought: [string, string, string]; full: string }> = {
  glasshouses: {
    bought: ['szklarnię', 'szklarnie', 'szklarni'],
    full: 'Brak miejsca na kolejne szklarnie.',
  },
  irrigation: {
    bought: ['system nawadniający', 'systemy nawadniające', 'systemów nawadniających'],
    full: 'Brak miejsca na kolejne systemy nawadniające.',
  },
  creepers: {
    bought: ['konstrukcję na pnącza', 'konstrukcje na pnącza', 'konstrukcji na pnącza'],
    full: 'Brak miejsca na kolejne konstrukcje na pnącza.',
  },
}

/** Wyposażenie, którego potrzebuje każdy obszar obsiany ziołem, i dzielnik plonu w obu miastach. */
export const HERB_RULES: Record<Herb, { needs: readonly Equipment[]; divisor: Record<FarmTown, number> }> = {
  illani: { needs: [], divisor: { altara: 1, ardulith: 3 } },
  illanias: { needs: ['glasshouses'], divisor: { altara: 3.5, ardulith: 1.5 } },
  nutari: { needs: ['glasshouses', 'irrigation'], divisor: { altara: 2, ardulith: 6 } },
  dynallca: { needs: ['glasshouses', 'irrigation', 'creepers'], divisor: { altara: 6.5, ardulith: 2.5 } },
}

/** Bujność ziół w kolejnych resetach od zasiania; po ostatnim z nich zioła więdną. */
const GROWTH = [0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10, 10, 10, 9, 8, 8, 7, 7]
const PEAK_GROWTH = 10
export const LAST_AGE = GROWTH.length
/** Młodsze zioła niczego nie uczą zbieracza. */
const INSTRUCTIVE_AGE = 4

/** Bujność w procentach pełni rozkwitu. */
export const ripeness = (age: number): number => ((GROWTH[age - 1] ?? 0) / PEAK_GROWTH) * 100

/** Plon z `fields` obszarów; `luck` (od -15 do 15) to odchylenie w procentach. */
export function harvestYield(
  crop: { herb: Herb; town: FarmTown; age: number },
  fields: number,
  skill: number,
  luck: number,
): number {
  const growth = GROWTH[crop.age - 1] ?? 0
  const talent = 1 + (skill + (fields - 1) * 0.1) / 400
  const base = Math.floor(((growth * fields) / HERB_RULES[crop.herb].divisor[crop.town]) * talent)
  return Math.floor(base + (base * luck) / 100)
}

export async function farmOf(tx: Executor, playerId: number, town: Town): Promise<Farm | null> {
  const [farm] = await tx
    .select()
    .from(farms)
    .where(and(eq(farms.playerId, playerId), eq(farms.town, town)))
  return farm ?? null
}
export const fieldsOf = (tx: Executor, playerId: number, town: Town): Promise<FarmField[]> =>
  tx
    .select()
    .from(farmFields)
    .where(and(eq(farmFields.playerId, playerId), eq(farmFields.town, town)))
    .orderBy(farmFields.age, farmFields.id)

export const sownFields = (fields: readonly FarmField[]): number =>
  fields.reduce((sum, field) => sum + field.amount, 0)

const actorFarm = (actor: Actor) => farmOf(actor.tx, actor.id, actor.row.location as FarmTown)
const thisFarm = (farm: Farm) => and(eq(farms.playerId, farm.playerId), eq(farms.town, farm.town))
const energyFor = (tasks: number) => tasks / TASKS_PER_ENERGY

const NO_ENERGY = 'Nie masz tyle energii!'
/** Nagroda za pracę na farmie: umiejętność i doświadczenie zależne od włożonej energii. */
async function reward(actor: Actor, energy: number, skill: number): Promise<string> {
  const exp = Math.floor(energy * actor.row.level)
  await actor.raise('herbalism', skill)
  const levels = await actor.gainExp(exp)
  const experience = `[b]${formatNumber(exp)}[/b] ${plural(exp, 'punkt', 'punkty', 'punktów')} doświadczenia`
  return `Zdobyłeś [b]${formatDecimal(skill)}[/b] do umiejętności zielarstwo oraz ${experience}. ${levels}`.trim()
}

/** Pierwszy obszar zakłada farmę; do istniejącej można dokupić dowolnie wiele naraz. */
export async function buyLand(actor: Actor, amount: number): Promise<string> {
  const farm = await actorFarm(actor)
  const cost = farm ? growingCost(farm.lands, amount, LAND_PRICE) : LAND_PRICE
  await actor.take('mithril', cost, 'Brak wystarczającej ilości mithrilu!')
  if (farm) {
    await actor.tx
      .update(farms)
      .set({ lands: farm.lands + amount })
      .where(thisFarm(farm))
  } else {
    await actor.tx.insert(farms).values({ playerId: actor.id, town: actor.row.location as FarmTown })
  }
  const bought = farm && amount > 1 ? 'nowe obszary ziemi' : 'nowy obszar ziemi'
  return `Dokupiłeś ${bought} do swojej farmy. Zapłaciłeś ${formatNumber(cost)} sztuk mithrilu.`
}

export async function buyEquipment(actor: Actor, kind: Equipment, amount: number): Promise<string> {
  const farm = must(await actorFarm(actor), 'Nie masz farmy, którą można by wyposażyć.')
  const texts = EQUIPMENT_TEXTS[kind]
  if (farm[kind] === farm.lands) fail(texts.full)
  if (farm[kind] + amount > farm.lands) {
    fail('Nie masz miejsca, aby dokupić kolejne ulepszenia do farmy.')
  }
  const cost = { gold: amount * EQUIPMENT_PRICE.gold, pine: amount * EQUIPMENT_PRICE.pine }
  await actor.pay(cost.gold, 'Nie masz tylu pieniędzy przy sobie, aby dokonać zakupu.')
  await actor.take('pine', cost.pine, 'Nie masz tyle drewna sosnowego, aby dokonać zakupu.')
  await actor.tx
    .update(farms)
    .set({ [kind]: farm[kind] + amount })
    .where(thisFarm(farm))
  return (
    `Dokupiłeś ${amount > 1 ? `${formatNumber(amount)} ` : ''}${plural(amount, ...texts.bought)} do swojej farmy. ` +
    `Zapłaciłeś ${formatNumber(cost.gold)} sztuk złota i ${formatNumber(cost.pine)} sosny.`
  )
}

/** Suszy zioła na nasiona: tyle paczek, ile gracz chce i na ile starcza mu ziół oraz energii. */
export async function dryHerbs(actor: Actor, herb: Herb, wanted: number): Promise<string> {
  actor.requireAlive('Nie możesz suszyć ziół, ponieważ jesteś martwy!')
  const herbs = await actor.amountOf(herb)
  const packs = Math.min(
    wanted,
    Math.floor(herbs / HERBS_PER_PACK),
    Math.floor(Math.round(actor.row.energy * TASKS_PER_ENERGY * 100) / 100),
  )
  if (herbs < HERBS_PER_PACK) fail('Nie masz takiej ilości ziół!')
  if (packs < 1) fail(NO_ENERGY)
  let seeds = 0
  for (let i = 0; i < packs; i++) if (rng.int(1, DRYING_ROLLS) > 1) seeds++

  const energy = energyFor(packs)
  await actor.spendEnergy(energy, NO_ENERGY)
  await actor.take(herb, packs * HERBS_PER_PACK)
  await actor.give(`${herb}_seeds`, seeds)
  const gains = await reward(actor, energy, seeds / PACKS_PER_SKILL)
  return (
    `Wysuszyłeś [b]${formatNumber(packs * HERBS_PER_PACK)}[/b] sztuk ziół i otrzymałeś w zamian ` +
    `[b]${formatNumber(seeds)}[/b] ${plural(seeds, 'paczkę', 'paczki', 'paczek')} nasion. ${gains}`
  )
}

const fieldsLabel = (n: number) =>
  `[b]${formatNumber(n)}[/b] ${plural(n, 'obszar', 'obszary', 'obszarów')} farmy`

export async function sowHerbs(actor: Actor, herb: Herb, amount: number): Promise<string> {
  const { tx, id } = actor
  const farm = must(await actorFarm(actor), 'Nie masz farmy, aby siać zioła.')
  const fields = await fieldsOf(tx, id, farm.town)
  const free = farm.lands - sownFields(fields)
  if (free === 0) fail('Nie masz wolnych obszarów na farmie!')
  if (amount > free) fail('Nie masz tyle wolnych obszarów!')
  actor.requireAlive('Nie możesz zasiać ziół, ponieważ jesteś martwy!')
  const energy = energyFor(amount)
  await actor.spendEnergy(energy, NO_ENERGY)
  await actor.take(`${herb}_seeds`, amount, 'Nie masz takiej ilości nasion!')
  for (const kind of HERB_RULES[herb].needs) {
    const used = sownFields(fields.filter((field) => HERB_RULES[field.herb].needs.includes(kind)))
    if (used + amount > farm[kind]) {
      fail('Nie masz odpowiedniego wyposażenia na farmie, aby hodować ten typ ziół!')
    }
  }

  const fresh = fields.find((field) => field.age === 0 && field.herb === herb)
  if (fresh) {
    await tx
      .update(farmFields)
      .set({ amount: fresh.amount + amount })
      .where(eq(farmFields.id, fresh.id))
  } else {
    await tx.insert(farmFields).values({ playerId: id, town: farm.town, herb, amount })
  }
  const gains = await reward(actor, energy, amount / FIELDS_PER_SKILL)
  return `Zasiałeś ${fieldsLabel(amount)} ziołem ${herb}. ${gains}`
}

export async function harvest(actor: Actor, fieldId: number, amount: number): Promise<string> {
  const { tx, id } = actor
  const [field] = await tx
    .select()
    .from(farmFields)
    .where(and(eq(farmFields.id, fieldId), eq(farmFields.playerId, id)))
  if (!field) fail('Nie możesz zbierać cudzych ziół!')
  if (field.town !== actor.row.location) fail('Te zioła rosną na farmie w innym mieście.')
  if (field.age === 0) fail('Te zioła jeszcze nie wyrosły!')
  if (amount > field.amount) fail('Nie możesz zbierać ziół z większej ilości obszarów niż zasiałeś!')
  actor.requireAlive('Nie możesz zbierać ziół, ponieważ jesteś martwy!')
  const energy = energyFor(amount)
  await actor.spendEnergy(energy, NO_ENERGY)

  const skill = await useSkill(actor, 'herbalism')
  const crop = { herb: field.herb, town: field.town as FarmTown, age: field.age }
  const base = harvestYield(crop, amount, skill, rng.int(-15, 15))
  const rich = Math.min(field.richFields, amount)
  const total = base + Math.floor((base / amount) * rich)
  if (amount < field.amount) {
    await tx
      .update(farmFields)
      .set({ amount: field.amount - amount, richFields: field.richFields - rich })
      .where(eq(farmFields.id, field.id))
  } else {
    await tx.delete(farmFields).where(eq(farmFields.id, field.id))
  }
  await actor.give(field.herb, total)
  const gains = await reward(actor, energy, field.age >= INSTRUCTIVE_AGE ? amount / FIELDS_PER_SKILL : 0)
  return `Zebrałeś [b]${formatNumber(total)}[/b] ${plural(total, 'sztukę', 'sztuki', 'sztuk')} ${RESOURCE_GENITIVE[field.herb]} z farmy. ${gains}`
}

/** Każdy reset: zioła rosną, a przejrzałe więdną. */
export async function growHerbs(tx: Tx): Promise<void> {
  await tx.update(farmFields).set({ age: sql`${farmFields.age} + 1` })
  await tx.delete(farmFields).where(gt(farmFields.age, LAST_AGE))
}
