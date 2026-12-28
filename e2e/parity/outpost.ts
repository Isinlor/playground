import type { OutpostArmy, VeteranSlot } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { insert, legacyRows, legacyRun } from './legacy.ts'
import { modernDb, schema } from './modern.ts'
import type { Extra, Pair } from './scenario.ts'
import type { Flat } from './state.ts'

/** Strażnica i chowańce opisane jednym językiem dla obu wersji gry. */

export interface CoreState {
  species: number
  name: string
  attack: number
  defence: number
  speed: number
  hp: number
  maxHp: number
  onSale: boolean
}
interface Bonuses {
  attackBonus: number
  defenceBonus: number
  taxBonus: number
  lossesBonus: number
  upkeepBonus: number
}
export interface OutpostState extends OutpostArmy, Bonuses {
  size: number
  gold: number
  turns: number
  fatigue: number
  morale: number
  attacks: number
  lairs: number
  barracks: number
  beasts: { name: string; attack: number; defence: number; morale: number }[]
  veterans: { name: string; gear: Partial<Record<VeteranSlot, number>> }[]
}
const PLAIN: OutpostState = {
  size: 1,
  gold: 0,
  turns: 3,
  fatigue: 0,
  morale: 0,
  attacks: 0,
  warriors: 0,
  archers: 0,
  catapults: 0,
  barricades: 0,
  lairs: 0,
  barracks: 0,
  attackBonus: 0,
  defenceBonus: 0,
  taxBonus: 0,
  lossesBonus: 0,
  upkeepBonus: 0,
  beasts: [],
  veterans: [],
}
/** Cechy strażnicy → kolumny w PHP. */
const COLUMN = {
  size: 'size',
  gold: 'gold',
  turns: 'turns',
  fatigue: 'fatigue',
  morale: 'morale',
  attacks: 'attacks',
  warriors: 'warriors',
  archers: 'archers',
  catapults: 'catapults',
  barricades: 'barricades',
  lairs: 'fence',
  barracks: 'barracks',
  attackBonus: 'battack',
  defenceBonus: 'bdefense',
  taxBonus: 'btax',
  lossesBonus: 'blost',
  upkeepBonus: 'bcost',
} as const satisfies Partial<Record<keyof OutpostState, string>>
type Field = keyof typeof COLUMN
const FIELDS = Object.keys(COLUMN) as Field[]
const SLOT: Record<VeteranSlot, [name: string, power: string]> = {
  weapon: ['weapon', 'wpower'],
  bow: ['bow', 'bpower'],
  armor: ['armor', 'apower'],
  shield: ['shield', 'spower'],
  helmet: ['helm', 'hpower'],
  legs: ['legs', 'lpower'],
  ring1: ['ring1', 'r1power'],
  ring2: ['ring2', 'r2power'],
}
const SLOTS = Object.entries(SLOT) as [VeteranSlot, [string, string]][]

const insertId = async (sql: string) => ((await legacyRun(sql)) as { insertId: number }).insertId
const legacyOutpostId = async (pair: Pair): Promise<number> => {
  const [row] = await legacyRows<{ id: number }>(`SELECT id FROM outposts WHERE owner=${pair.legacy.id}`)
  return row?.id ?? 0
}

/** Zabiera postaci strażnicę i wszystkie chowańce. */
export async function clearOutpost({ legacy, modern }: Pair): Promise<void> {
  const mine = `(SELECT id FROM outposts WHERE owner=${legacy.id})`
  await legacyRun(
    [
      `DELETE FROM outpost_monsters WHERE outpost IN ${mine}`,
      `DELETE FROM outpost_veterans WHERE outpost IN ${mine}`,
      `DELETE FROM outposts WHERE owner=${legacy.id}`,
      `DELETE FROM coresplayers WHERE owner=${legacy.id}`,
    ].join(';'),
  )
  await modernDb.delete(schema.outposts).where(eq(schema.outposts.playerId, modern.id))
  await modernDb.delete(schema.cores).where(eq(schema.cores.ownerId, modern.id))
}

export interface Twin {
  legacy: number
  modern: number
}
/** Daje postaci chowańca i zwraca jego numery w obu grach. */
export async function putCore({ legacy, modern }: Pair, state: Partial<CoreState> = {}): Promise<Twin> {
  const core = {
    species: 1,
    name: '',
    attack: 10,
    defence: 10,
    speed: 10,
    hp: 20,
    maxHp: 20,
    onSale: false,
    ...state,
  }
  const [row] = await modernDb
    .insert(schema.cores)
    .values({
      ownerId: modern.id,
      speciesId: core.species,
      name: core.name,
      gender: 'male',
      attack: core.attack,
      defence: core.defence,
      speed: core.speed,
      hp: core.hp,
      maxHp: core.maxHp,
      ...(core.onSale ? { status: 'market', price: 100 } : {}),
    })
    .returning()
  const legacyCore = insert('coresplayers', {
    owner: legacy.id,
    base: core.species,
    petname: core.name,
    attack: core.attack,
    defence: core.defence,
    speed: core.speed,
    hp: core.hp,
    max_hp: core.maxHp,
    ...(core.onSale ? { status: 'S', prize: 100 } : {}),
  })
  return { legacy: await insertId(legacyCore), modern: row!.id }
}

/** Stawia strażnicę od nowa. Zwraca numery bestii i weteranów, w podanej kolejności. */
export async function putOutpost(
  pair: Pair,
  state: Partial<OutpostState> = {},
): Promise<{ beasts: Twin[]; veterans: Twin[] }> {
  const full = { ...PLAIN, ...state }
  const playerId = pair.modern.id
  await clearOutpost(pair)
  const fields = Object.fromEntries(FIELDS.map((field) => [field, full[field]])) as Record<Field, number>
  await modernDb.insert(schema.outposts).values({ playerId, ...fields })
  const outpost = await insertId(
    insert('outposts', {
      owner: pair.legacy.id,
      ...Object.fromEntries(FIELDS.map((field) => [COLUMN[field], full[field]])),
    }),
  )
  const beasts: Twin[] = []
  for (const { name, attack, defence, morale } of full.beasts) {
    const core = await putCore(pair, { name })
    await legacyRun(`UPDATE coresplayers SET inOutpost='Y' WHERE id=${core.legacy}`)
    await modernDb.update(schema.cores).set({ status: 'outpost' }).where(eq(schema.cores.id, core.modern))
    const [row] = await modernDb
      .insert(schema.outpostBeasts)
      .values({ playerId, coreId: core.modern, name, attack, defence, morale })
      .returning()
    const legacy = await insertId(
      insert('outpost_monsters', {
        outpost,
        coreId: core.legacy,
        name,
        power: attack,
        defense: defence,
        moralemod: morale,
      }),
    )
    beasts.push({ legacy, modern: row!.id })
  }
  const veterans: Twin[] = []
  for (const { name, gear } of full.veterans) {
    const worn = SLOTS.filter(([slot]) => gear[slot])
    const [row] = await modernDb.insert(schema.outpostVeterans).values({ playerId, name }).returning()
    if (worn.length) {
      await modernDb
        .insert(schema.outpostVeteranGear)
        .values(worn.map(([slot]) => ({ veteranId: row!.id, slot, itemName: slot, power: gear[slot]! })))
    }
    const legacy = await insertId(
      insert('outpost_veterans', {
        outpost,
        name,
        ...Object.fromEntries(
          worn.flatMap(([slot, [column, power]]) => [
            [column, slot],
            [power, gear[slot]!],
          ]),
        ),
      }),
    )
    veterans.push({ legacy, modern: row!.id })
  }
  return { beasts, veterans }
}

/** Porównywalne cechy strażnicy i chowańców postaci. */
export async function takeOutpost(prefix: string, pair: Pair): Promise<Extra> {
  const [legacy, modern] = await Promise.all([takeLegacy(pair), takeModern(pair)])
  const named = (flat: Flat) =>
    Object.fromEntries([...flat].map(([key, value]) => [`${prefix}: ${key}`, value]))
  return { legacy: named(legacy), modern: named(modern) }
}
interface Description {
  fields: Record<Field, number> | null
  beasts: { name: string; attack: number; defence: number; morale: number }[]
  veterans: { name: string; slot: string; item: string; power: number }[]
  /** Chowańce poza strażnicą. */
  cores: Omit<CoreState, 'species'>[]
}
function describe({ fields, beasts, veterans, cores }: Description): Flat {
  const flat: Flat = new Map()
  const add = (key: string, value: number) => {
    const sum = ((flat.get(key) as number) ?? 0) + value
    if (sum) flat.set(key, sum)
    else flat.delete(key)
  }
  for (const field of fields ? FIELDS : []) add(`strażnica ${field}`, fields![field])
  for (const { name, ...stats } of beasts) {
    add(`bestia ${name} sztuk`, 1)
    for (const [key, value] of Object.entries(stats)) add(`bestia ${name} ${key}`, value)
  }
  for (const { name, slot, item, power } of veterans) {
    flat.set(`weteran ${name}`, 1)
    if (item) add(`weteran ${name} ${slot} „${item}”`, power || 0.5)
  }
  for (const { name, onSale, ...stats } of cores) {
    const key = `chowaniec ${name}${onSale ? ' na sprzedaż' : ''}`
    add(`${key} sztuk`, 1)
    for (const [stat, value] of Object.entries(stats)) add(`${key} ${stat}`, value)
  }
  return flat
}
async function takeLegacy(pair: Pair): Promise<Flat> {
  const id = await legacyOutpostId(pair)
  const [row] = await legacyRows(`SELECT * FROM outposts WHERE id=${id}`)
  const beasts = await legacyRows(`SELECT * FROM outpost_monsters WHERE outpost=${id}`)
  const veterans = await legacyRows(`SELECT * FROM outpost_veterans WHERE outpost=${id}`)
  const cores = await legacyRows(`SELECT * FROM coresplayers WHERE owner=${pair.legacy.id} AND inOutpost='N'`)
  return describe({
    fields: row
      ? (Object.fromEntries(FIELDS.map((field) => [field, Number(row[COLUMN[field]])])) as never)
      : null,
    beasts: beasts.map((beast) => ({
      // PHP skleja nazwę gatunku z imieniem; o tożsamości bestii mówi samo imię.
      name: String(beast.name).split(' ').at(-1)!,
      attack: beast.power as number,
      defence: beast.defense as number,
      morale: beast.moralemod as number,
    })),
    veterans: veterans.flatMap((veteran) =>
      SLOTS.map(([slot, [column, power]]) => ({
        name: veteran.name as string,
        slot,
        item: (veteran[column] as string | null) ?? '',
        power: veteran[power] as number,
      })),
    ),
    cores: cores.map((core) => ({
      name: core.petname as string,
      attack: core.attack as number,
      defence: core.defence as number,
      speed: core.speed as number,
      hp: core.hp as number,
      maxHp: core.max_hp as number,
      onSale: core.status === 'S',
    })),
  })
}
async function takeModern({ modern: { id } }: Pair): Promise<Flat> {
  const [row] = await modernDb.select().from(schema.outposts).where(eq(schema.outposts.playerId, id))
  const veterans = await modernDb
    .select()
    .from(schema.outpostVeterans)
    .leftJoin(schema.outpostVeteranGear, eq(schema.outpostVeteranGear.veteranId, schema.outpostVeterans.id))
    .where(eq(schema.outpostVeterans.playerId, id))
  const beasts = await modernDb
    .select()
    .from(schema.outpostBeasts)
    .where(eq(schema.outpostBeasts.playerId, id))
  const cores = await modernDb.select().from(schema.cores).where(eq(schema.cores.ownerId, id))
  return describe({
    fields: row ? { ...row, turns: Math.round(row.turns * 100) / 100 } : null,
    beasts: beasts.map(({ name, attack, defence, morale }) => ({
      name: name.replace(/ \(.*\)$/, ''),
      attack,
      defence,
      morale,
    })),
    veterans: veterans.map(({ outpost_veterans: veteran, outpost_veteran_gear: gear }) => ({
      name: veteran.name,
      slot: gear?.slot ?? '',
      item: gear?.itemName ?? '',
      power: gear?.power ?? 0,
    })),
    cores: cores
      .filter(({ status }) => status !== 'outpost')
      .map(({ name, attack, defence, speed, hp, maxHp, status }) => ({
        name,
        attack,
        defence,
        speed,
        hp,
        maxHp,
        onSale: status === 'market',
      })),
  })
}
