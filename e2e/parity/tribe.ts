import {
  type ArmyMission,
  TRIBE_BUILDING_TYPES,
  type TribeBuildingType,
  type TribeGrantLevel,
  type TribePermission,
} from '@orodlin/shared'
import { eq, inArray, or } from 'drizzle-orm'
import {
  equipmentRow,
  insert,
  legacyRows,
  legacyRun,
  POTION_TYPE,
  RESOURCE_COLUMN,
  readTribeItem,
  readTribePiece,
  readTribePlan,
  readTribePotion,
} from './legacy.ts'
import { modernDb, schema } from './modern.ts'
import type { Extra, Pair } from './scenario.ts'
import { EMPTY, type Flat, flatten, type State } from './state.ts'

/** Klan opisany jednym językiem dla obu wersji gry, tak jak gracz w `state.ts`. */

export type GearType = 'weapon' | 'armor' | 'helmet' | 'shield' | 'legs'
export interface ArmyState {
  name: string
  password?: string
  mission: ArmyMission
  returning?: boolean
  mercenaries: number
  attack: number
  defence: number
  /** Minuty do celu; zero i mniej = armia już dotarła. */
  minutes: number
  target: Tribe
  gear?: Partial<Record<GearType, number[]>>
}
export interface TribeState
  extends Pick<State, 'resources' | 'items' | 'potions' | 'pieces' | 'astralPlans'> {
  gold: number
  /** Poziom gotowego budynku albo budowa w toku. */
  buildings: Partial<Record<TribeBuildingType, number | { level: number; energyNeeded: number }>>
  generals: number
  mercenaries: number
  /** Poziom sejfu na elementy astralne. */
  safe: number
  machine: { used: number; directed: number; ready: boolean }
  /** Moc sztuk uzbrojenia leżących w magazynie wojskowym. */
  gear: Partial<Record<GearType, number[]>>
  armies: ArmyState[]
}
export interface Member {
  pair: Pair
  /** Uprawnienia rangi; bez nich zwykły klanowicz bez rangi. */
  grants?: TribePermission[] | Partial<Record<TribePermission, TribeGrantLevel>>
  /** Podanie czeka na rozpatrzenie. */
  candidate?: boolean
  inBarracks?: boolean
}
const NOTHING: TribeState = {
  gold: 0,
  resources: {},
  buildings: { treasury: 1, warehouse: 1, herbarium: 1 },
  generals: 0,
  mercenaries: 0,
  safe: 0,
  machine: { used: 0, directed: 0, ready: false },
  gear: {},
  armies: [],
  items: [],
  potions: [],
  pieces: [],
  astralPlans: [],
}

export const LEGACY_PERMISSION: Record<TribePermission, string> = {
  profileEdit: 'profile_edit',
  membersDelete: 'members_delete',
  membersAdd: 'members_add',
  rankManage: 'rank_manage',
  rankSet: 'rank_set',
  goldWithdraw: 'gold_withdraw',
  resourceWithdraw: 'resource_withdraw',
  herbsWithdraw: 'herbs_withdraw',
  mailSend: 'mail_send',
  forumManage: 'forum_management',
  astral: 'astral',
  workshopManage: 'workshop_manage',
  armoryManage: 'armory_manage',
  drugstoreManage: 'drugstore_manage',
  headquartersManage: 'headquaters_manage',
  barracksManage: 'barracks_manage',
  chatManage: 'chat_manage',
}
/** Nazwa budynku w PHP. */
export const legacyBuilding = (type: TribeBuildingType): string =>
  ({ headquarters: 'headquaters', palisade: 'pallisade' })[type as string] ?? type
const GEAR_LETTER: Record<GearType, string> = {
  weapon: 'W',
  armor: 'A',
  helmet: 'H',
  shield: 'S',
  legs: 'L',
}
const GEAR_OF = Object.fromEntries(Object.entries(GEAR_LETTER).map(([type, letter]) => [letter, type]))

const clans = new WeakMap<Pair, Tribe[]>()
/** Klan pary ze scenariusza; kolejne `slot`-y to klany wrogów i sojuszników. */
export function tribeOf(pair: Pair, slot = 0): Tribe {
  const known = clans.get(pair) ?? []
  clans.set(pair, known)
  known[slot] ??= new Tribe(pair, slot)
  return known[slot]
}
/** Usuwa wszystkie klany w obu grach; dla akcji, które patrzą na cały świat. */
export async function clearTribes(): Promise<void> {
  await legacyRun(
    [
      ...CLAN_TABLES.map((table) => `DELETE FROM ${table}`),
      "DELETE FROM astral WHERE location='C'",
      "DELETE FROM astral_plans WHERE location='C'",
      "DELETE FROM astral_bank WHERE location='C'",
    ].join(';'),
  )
  await modernDb.delete(schema.tribes)
}
const CLAN_TABLES = [
  'tribes',
  'players_to_tribes',
  'tribe_petitions',
  'tribe_buildings',
  'tribe_ranks',
  'tribe_permissions',
  'tribe_resources',
  'tribe_armory',
  'tribe_drugstore',
  'clan_armies',
  'clan_mercs_equipment',
  'astral_machine',
]

export class Tribe {
  /** Numer w PHP mieści się w jednym bajcie, bo tyle ma kolumna z uzbrojeniem najemników. */
  legacyId: number
  modernId = 0
  name: string
  tag: string
  constructor(pair: Pair, slot: number) {
    this.legacyId = 20 + slot * 40 + (pair.legacy.id % 40)
    this.name = `Klan ${pair.modern.name} ${slot + 1}`
    this.tag = `K${this.legacyId}`
  }

  /** Stawia klan od nowa; pierwszy z członków jest przywódcą. */
  async put(state: Partial<TribeState>, members: Member[]): Promise<void> {
    const full = { ...NOTHING, ...state, buildings: { ...NOTHING.buildings, ...state.buildings } }
    await this.remove(members)
    await Promise.all([this.#putLegacy(full, members), this.#putModern(full, members)])
  }
  async remove(members: Member[] = []): Promise<void> {
    const id = this.legacyId
    const legacyIds = members.map(({ pair }) => pair.legacy.id).join(',') || '0'
    await legacyRun(
      [
        `DELETE FROM players_to_tribes WHERE tribe_id=${id} OR player_id IN (${legacyIds})`,
        `DELETE FROM tribe_petitions WHERE player_id IN (${legacyIds})`,
        `DELETE FROM tribes WHERE id=${id} OR owner IN (${legacyIds}) OR name=${JSON.stringify(this.name)}`,
        ...['tribe_buildings', 'tribe_ranks', 'tribe_permissions'].map(
          (table) => `DELETE FROM ${table} WHERE tribe_id=${id}`,
        ),
        ...['tribe_resources', 'clan_mercs_equipment'].map((table) => `DELETE FROM ${table} WHERE id=${id}`),
        `DELETE FROM tribe_armory WHERE klan=${id}`,
        `DELETE FROM tribe_drugstore WHERE owner=${id}`,
        `DELETE FROM clan_armies WHERE clan_id=${id} OR target_clan=${id}`,
        `DELETE FROM astral_machine WHERE owner=${id}`,
        ...['astral', 'astral_plans', 'astral_bank'].map(
          (table) => `DELETE FROM ${table} WHERE owner=${id} AND location='C'`,
        ),
      ].join(';'),
    )
    const modernIds = members.map(({ pair }) => pair.modern.id)
    await modernDb
      .delete(schema.tribes)
      .where(or(eq(schema.tribes.name, this.name), inArray(schema.tribes.ownerId, [0, ...modernIds])))
    await modernDb.delete(schema.tribeMembers).where(inArray(schema.tribeMembers.playerId, [0, ...modernIds]))
  }
  async #putLegacy(state: TribeState, members: Member[]): Promise<void> {
    const id = this.legacyId
    const resources = Object.fromEntries(
      Object.entries(RESOURCE_COLUMN).map(([key, column]) => [
        column,
        state.resources[key as keyof typeof RESOURCE_COLUMN] ?? 0,
      ]),
    )
    const sql = [
      insert('tribes', {
        id,
        owner: members[0]!.pair.legacy.id,
        name: this.name,
        tag: this.tag,
        generals: state.generals,
        mercenaries: state.mercenaries,
      }),
      insert('tribe_resources', { id, gold: state.gold, ...resources }),
      ...Object.entries(state.buildings).map(([type, value]) => {
        const site = typeof value === 'number' ? { level: value, energyNeeded: 0 } : value
        return insert('tribe_buildings', {
          tribe_id: id,
          type: legacyBuilding(type as TribeBuildingType),
          amount: site.level,
          energy_need: site.energyNeeded,
          finished: typeof value === 'number' ? 1 : 0,
        })
      }),
      ...members.flatMap(({ pair, grants, candidate, inBarracks }, i) => {
        const rank = grants ? id * 100 + i : 0
        const levels = Array.isArray(grants) ? Object.fromEntries(grants.map((key) => [key, 'use'])) : grants
        return [
          insert('players_to_tribes', {
            player_id: pair.legacy.id,
            tribe_id: id,
            rank_id: rank,
            active: candidate ? 0 : 1,
            in_barrack: inBarracks ? 1 : 0,
          }),
          ...(rank ? [insert('tribe_ranks', { id: rank, tribe_id: id, name: `Ranga ${i}` })] : []),
          ...Object.entries(levels ?? {}).map(([key, level]) =>
            insert('tribe_permissions', {
              tribe_id: id,
              rank_id: rank,
              type: LEGACY_PERMISSION[key as TribePermission],
              permission: level === 'notify' ? 2 : 1,
            }),
          ),
        ]
      }),
      ...(state.safe ? [insert('astral_bank', { owner: id, level: state.safe, location: 'C' })] : []),
      ...(state.machine.used || state.machine.directed || state.machine.ready
        ? [
            insert('astral_machine', {
              owner: id,
              used: state.machine.used,
              directed: state.machine.directed,
              aviable: state.machine.ready ? 'Y' : 'N',
            }),
          ]
        : []),
      ...state.pieces.map(({ kind, tier, piece, amount }) =>
        insert('astral', { owner: id, type: `${kind}${tier}`, number: piece, amount, location: 'C' }),
      ),
      ...state.astralPlans.map(({ kind, tier, amount }) =>
        insert('astral_plans', { owner: id, name: `${kind}${tier + 1}`, amount, location: 'C' }),
      ),
      ...state.items.map((item) => {
        const {
          owner: _,
          cost: __,
          status: ___,
          location: ____,
          lang: _____,
          ...row
        } = equipmentRow(id, item)
        return insert('tribe_armory', { klan: id, ...row })
      }),
      ...state.potions.map((potion) => {
        return insert('tribe_drugstore', {
          owner: id,
          name: potion.name,
          efect: potion.effect,
          power: potion.power,
          amount: potion.amount,
          type: POTION_TYPE[potion.type],
        })
      }),
      ...gearRows(state.gear).map((row) =>
        insert('clan_mercs_equipment', { id, type: GEAR_LETTER[row.type], power: row.power }),
      ),
    ]
    await legacyRun(sql.join(';'))
    for (const army of state.armies) {
      const armyId = await legacyRun(
        `INSERT INTO clan_armies (clan_id,name,mercs,attack,defense,mission,act_time,target_clan,password)
         VALUES (${id},${JSON.stringify(army.name)},${army.mercenaries},${army.attack},${army.defence},
         '${army.returning ? 'return' : army.mission === 'attack' ? 'attack' : 'defense'}',
         NOW() + INTERVAL ${army.minutes} MINUTE,${army.target.legacyId},${JSON.stringify(army.password ?? army.name)})`,
      )
      const rows = gearRows(army.gear ?? {}).map((row) =>
        insert('clan_mercs_equipment', {
          id,
          type: GEAR_LETTER[row.type],
          power: row.power,
          army: (armyId as { insertId: number }).insertId,
        }),
      )
      if (rows.length) await legacyRun(rows.join(';'))
    }
  }
  async #putModern(state: TribeState, members: Member[]): Promise<void> {
    await modernDb.transaction(async (tx) => {
      const [tribe] = await tx
        .insert(schema.tribes)
        .values({
          name: this.name,
          tag: this.tag,
          ownerId: members[0]!.pair.modern.id,
          gold: state.gold,
          generals: state.generals,
          mercenaries: state.mercenaries,
        })
        .returning()
      const tribeId = tribe!.id
      this.modernId = tribeId
      const add = async (table: never, rows: unknown[]) => {
        if (rows.length) await tx.insert(table).values(rows as never)
      }
      await add(
        schema.tribeResources as never,
        Object.entries(state.resources)
          .filter(([, amount]) => amount)
          .map(([resource, amount]) => ({ tribeId, resource, amount })),
      )
      await add(
        schema.tribeBuildings as never,
        Object.entries(state.buildings).map(([type, value]) =>
          typeof value === 'number'
            ? { tribeId, type, amount: value, finished: true }
            : { tribeId, type, amount: value.level, energyNeeded: value.energyNeeded, finished: false },
        ),
      )
      for (const [i, { pair, grants, candidate, inBarracks }] of members.entries()) {
        const permissions = Array.isArray(grants)
          ? Object.fromEntries(grants.map((key) => [key, 'use' as const]))
          : grants
        const [rank] = permissions
          ? await tx
              .insert(schema.tribeRanks)
              .values({ tribeId, name: `Ranga ${i}`, permissions })
              .returning()
          : []
        await tx.insert(schema.tribeMembers).values({
          playerId: pair.modern.id,
          tribeId,
          rankId: rank?.id ?? null,
          active: !candidate,
          inBarracks: !!inBarracks,
        })
      }
      const { used, directed, ready } = state.machine
      await add(schema.tribeAstral as never, [
        {
          tribeId,
          safeLevel: state.safe,
          machineUsed: used,
          machineDirected: directed,
          machineReady: ready,
        },
      ])
      await add(
        schema.astralPieces as never,
        state.pieces.map((piece) => ({ tribeId, ...piece })),
      )
      await add(
        schema.astralPlans as never,
        state.astralPlans.map((plan) => ({ tribeId, ...plan })),
      )
      await add(
        schema.items as never,
        state.items.map((item) => ({
          tribeId,
          durability: 1,
          maxDurability: item.durability ?? 1,
          ...item,
          value: 1,
          poisonKind: item.poisonKind ?? null,
        })),
      )
      await add(
        schema.potions as never,
        state.potions.map((potion) => ({ tribeId, ...potion })),
      )
      await add(
        schema.tribeGear as never,
        stacks(state.gear).map((row) => ({ tribeId, ...row })),
      )
      for (const army of state.armies) {
        const [row] = await tx
          .insert(schema.tribeArmies)
          .values({
            tribeId,
            targetTribeId: army.target.modernId,
            name: army.name,
            password: army.password ?? army.name,
            mission: army.mission,
            returning: army.returning ?? false,
            mercenaries: army.mercenaries,
            attack: army.attack,
            defence: army.defence,
            arrivesAt: new Date(Date.now() + army.minutes * 60_000),
          })
          .returning()
        await add(
          schema.tribeGear as never,
          stacks(army.gear ?? {}).map((gear) => ({ tribeId, armyId: row!.id, ...gear })),
        )
      }
    })
  }

  /** Porównywalne cechy klanu, z nazwą klanu w kluczu. */
  async take(prefix = 'klan'): Promise<Extra> {
    const [legacy, modern] = await Promise.all([this.#takeLegacy(), this.#takeModern()])
    const named = (flat: Flat) =>
      Object.fromEntries([...flat].map(([key, value]) => [`${prefix}: ${key}`, value]))
    return { legacy: named(legacy), modern: named(modern) }
  }
  async #takeLegacy(): Promise<Flat> {
    const id = this.legacyId
    const [tribe] = await legacyRows(`SELECT t.*, p.user FROM tribes t LEFT JOIN players p ON p.id=t.owner
      WHERE t.id=${id}`)
    if (!tribe) return new Map([['rozwiązany', 1]])
    const [stock] = await legacyRows(`SELECT * FROM tribe_resources WHERE id=${id}`)
    const [safe] = await legacyRows(`SELECT level FROM astral_bank WHERE owner=${id} AND location='C'`)
    const [machine] = await legacyRows(`SELECT * FROM astral_machine WHERE owner=${id}`)
    const buildings = await legacyRows(`SELECT * FROM tribe_buildings WHERE tribe_id=${id}`)
    const members = await legacyRows(`SELECT p.user, m.active, m.in_barrack, r.name FROM players_to_tribes m
      JOIN players p ON p.id=m.player_id LEFT JOIN tribe_ranks r ON r.id=m.rank_id WHERE m.tribe_id=${id}`)
    const ranks = await legacyRows(`SELECT r.name, r.tag_post, p.type, p.permission FROM tribe_ranks r
      LEFT JOIN tribe_permissions p ON p.rank_id=r.id AND p.tribe_id=r.tribe_id AND p.permission>0
      WHERE r.tribe_id=${id}`)
    const armies = await legacyRows(`SELECT *, ROUND(TIMESTAMPDIFF(SECOND,NOW(),act_time)/60) AS minutes
      FROM clan_armies WHERE clan_id=${id}`)
    const gear = await legacyRows(`SELECT * FROM clan_mercs_equipment WHERE id=${id}`)
    const belongings: Partial<State> = {
      resources: Object.fromEntries(
        Object.entries(RESOURCE_COLUMN).map(([key, column]) => [key, Number(stock?.[column] ?? 0)]),
      ),
      items: (await legacyRows(`SELECT * FROM tribe_armory WHERE klan=${id}`)).map(readTribeItem),
      potions: (await legacyRows(`SELECT * FROM tribe_drugstore WHERE owner=${id}`)).map(readTribePotion),
      pieces: (await legacyRows(`SELECT * FROM astral WHERE owner=${id} AND location='C'`)).map(
        readTribePiece,
      ),
      astralPlans: (await legacyRows(`SELECT * FROM astral_plans WHERE owner=${id} AND location='C'`)).map(
        readTribePlan,
      ),
    }
    return describe({
      name: tribe.name as string,
      tag: tribe.tag as string,
      leader: tribe.user as string,
      gold: Number(stock?.gold ?? 0),
      generals: tribe.generals as number,
      mercenaries: tribe.mercenaries as number,
      safe: (safe?.level as number) ?? 0,
      machine: {
        used: (machine?.used as number) ?? 0,
        directed: (machine?.directed as number) ?? 0,
        ready: machine?.aviable === 'Y',
      },
      buildings: buildings.map((row) => ({
        type: TRIBE_BUILDING_TYPES.find((type) => legacyBuilding(type) === row.type)!,
        amount: row.amount as number,
        energyNeeded: row.energy_need as number,
        finished: !!row.finished,
      })),
      members: members.map((row) => ({
        name: row.user as string,
        active: !!row.active,
        inBarracks: !!row.in_barrack,
        rank: row.name as string | null,
      })),
      grants: ranks.map((row) => ({
        rank: `${row.name}|${row.tag_post}`,
        permission: Object.entries(LEGACY_PERMISSION).find(([, type]) => type === row.type)?.[0],
        level: row.permission === 2 ? 'notify' : 'use',
      })),
      armies: armies.map((row) => ({
        id: String(row.id),
        name: row.name as string,
        mission: row.mission === 'return' ? 'powrót' : row.mission === 'attack' ? 'attack' : 'defence',
        mercenaries: row.mercs as number,
        attack: row.attack as number,
        defence: row.defense as number,
        minutes: Number(row.minutes),
      })),
      gear: gear.map((row) => ({
        type: GEAR_OF[row.type as string]!,
        power: row.power as number,
        amount: 1,
        armyId: (row.army as string | null) || null,
      })),
      belongings,
    })
  }
  async #takeModern(): Promise<Flat> {
    const db = modernDb
    const [tribe] = await db
      .select({ row: schema.tribes, leader: schema.players.name })
      .from(schema.tribes)
      .innerJoin(schema.players, eq(schema.players.id, schema.tribes.ownerId))
      .where(eq(schema.tribes.name, this.name))
    if (!tribe) return new Map([['rozwiązany', 1]])
    const tribeId = tribe.row.id
    const mine = <T extends { tribeId: unknown }>(table: T) => eq(table.tribeId as never, tribeId)
    const [astral] = await db.select().from(schema.tribeAstral).where(mine(schema.tribeAstral))
    const ranks = await db.select().from(schema.tribeRanks).where(mine(schema.tribeRanks))
    const armies = await db.select().from(schema.tribeArmies).where(mine(schema.tribeArmies))
    const gear = await db.select().from(schema.tribeGear).where(mine(schema.tribeGear))
    const members = await db
      .select({
        name: schema.players.name,
        active: schema.tribeMembers.active,
        inBarracks: schema.tribeMembers.inBarracks,
        rank: schema.tribeRanks.name,
      })
      .from(schema.tribeMembers)
      .innerJoin(schema.players, eq(schema.players.id, schema.tribeMembers.playerId))
      .leftJoin(schema.tribeRanks, eq(schema.tribeRanks.id, schema.tribeMembers.rankId))
      .where(mine(schema.tribeMembers))
    const resources = await db.select().from(schema.tribeResources).where(mine(schema.tribeResources))
    return describe({
      ...tribe.row,
      leader: tribe.leader,
      safe: astral?.safeLevel ?? 0,
      machine: {
        used: astral?.machineUsed ?? 0,
        directed: astral?.machineDirected ?? 0,
        ready: astral?.machineReady ?? false,
      },
      buildings: (await db.select().from(schema.tribeBuildings).where(mine(schema.tribeBuildings))) as never,
      members,
      grants: ranks.flatMap((rank) => {
        const levels: [string | undefined, string][] = Object.entries(rank.permissions)
        const name = `${rank.name}|${rank.tagSuffix}`
        return (levels.length ? levels : [[undefined, 'use'] as const]).map(([permission, level]) => ({
          rank: name,
          permission,
          level,
        }))
      }),
      armies: armies.map((army) => ({
        ...army,
        id: String(army.id),
        mission: army.returning ? 'powrót' : army.mission,
        minutes: Math.round((army.arrivesAt.getTime() - Date.now()) / 60_000),
      })),
      gear: gear.map((row) => ({ ...row, armyId: row.armyId ? String(row.armyId) : null })),
      belongings: {
        resources: Object.fromEntries(resources.map(({ resource, amount }) => [resource, amount])),
        items: (await db.select().from(schema.items).where(mine(schema.items))) as State['items'],
        potions: await db.select().from(schema.potions).where(mine(schema.potions)),
        pieces: await db.select().from(schema.astralPieces).where(mine(schema.astralPieces)),
        astralPlans: await db.select().from(schema.astralPlans).where(mine(schema.astralPlans)),
      },
    })
  }
}

const gearRows = (gear: Partial<Record<GearType, number[]>>) =>
  Object.entries(gear).flatMap(([type, powers]) => powers.map((power) => ({ type: type as GearType, power })))
/** To samo uzbrojenie policzone w stosy, bo tak trzyma je nowa gra. */
function stacks(gear: Partial<Record<GearType, number[]>>) {
  const counted = new Map<string, { type: GearType; power: number; amount: number }>()
  for (const row of gearRows(gear)) {
    const key = `${row.type}/${row.power}`
    const stack = counted.get(key) ?? { ...row, amount: 0 }
    stack.amount++
    counted.set(key, stack)
  }
  return [...counted.values()]
}

interface Description {
  name: string
  tag: string
  leader: string
  gold: number
  generals: number
  mercenaries: number
  safe: number
  machine: { used: number; directed: number; ready: boolean }
  buildings: { type: TribeBuildingType; amount: number; energyNeeded: number; finished: boolean }[]
  members: { name: string; active: boolean; inBarracks: boolean; rank: string | null }[]
  grants: { rank: string; permission: string | undefined; level: string }[]
  armies: {
    id: string
    name: string
    mission: string
    mercenaries: number
    attack: number
    defence: number
    minutes: number
  }[]
  gear: { type: string; power: number; amount: number; armyId: string | null }[]
  belongings: Partial<State>
}
function describe(tribe: Description): Flat {
  const flat: Flat = flatten({ ...EMPTY, ...tribe.belongings, player: {} })
  const set = (key: string, value: number | string | boolean) => {
    if (value) flat.set(key, value === true ? 1 : value)
  }
  const add = (key: string, value: number) => set(key, ((flat.get(key) as number) ?? 0) + value)
  for (const key of ['name', 'tag', 'leader', 'gold', 'generals', 'mercenaries', 'safe'] as const) {
    set(key, tribe[key])
  }
  for (const [key, value] of Object.entries(tribe.machine)) set(`machina ${key}`, value)
  for (const { type, amount, energyNeeded, finished } of tribe.buildings) {
    set(`budynek ${type}`, finished ? `poziom ${amount}` : `poziom ${amount}, w budowie`)
    set(`budynek ${type} brakuje energii`, energyNeeded)
  }
  for (const { name, active, inBarracks, rank } of tribe.members) {
    set(`klanowicz ${name}`, active ? (rank ?? 'bez rangi') : 'kandydat')
    set(`klanowicz ${name} w koszarach`, inBarracks)
  }
  for (const { rank, permission, level } of tribe.grants) {
    set(`ranga ${rank}`, true)
    if (permission) set(`ranga ${rank} ${permission}`, level)
  }
  for (const army of tribe.armies) {
    const key = `armia ${army.name} (${army.mission})`
    add(`${key} sztuk`, 1)
    for (const field of ['mercenaries', 'attack', 'defence', 'minutes'] as const) {
      add(`${key} ${field}`, Math.max(0, army[field]))
    }
  }
  for (const { type, power, amount, armyId } of tribe.gear) {
    const army = armyId && tribe.armies.find(({ id }) => id === armyId)
    add(`uzbrojenie ${type} ${power}${armyId ? ` armii ${army ? army.name : '?'}` : ''}`, amount)
  }
  return flat
}
