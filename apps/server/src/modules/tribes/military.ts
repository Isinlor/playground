import {
  type ArmyStatus,
  type CharacterClass,
  TRIBE_BUILDINGS,
  type TribeBuildingType,
} from '@orodlin/shared'
import { and, asc, desc, eq, gt, isNull, lte, or, sql } from 'drizzle-orm'
import { players, tribeBuildings, tribeMembers, tribes } from '../../core/schema.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { GEAR_TYPES, type GearType, type TribeArmy, tribeArmies, tribeGear } from './schema.ts'

export interface Strength {
  attack: number
  defence: number
}
export const addUp = (parts: readonly Strength[]): Strength =>
  parts.reduce((sum, part) => ({ attack: sum.attack + part.attack, defence: sum.defence + part.defence }), {
    attack: 0,
    defence: 0,
  })

/** Wkład klanowicza w walkę klanów; magowie walczą umysłem, reszta siłą mięśni. */
export function memberStrength(player: {
  class: CharacterClass | null
  level: number
  strength: number
  endurance: number
  intelligence: number
  willpower: number
  agility: number
}): Strength {
  const mage = player.class === 'mage'
  const worth = (stat: number) => Math.round(player.level * (stat + player.agility / 2))
  return {
    attack: worth(mage ? player.intelligence : player.strength),
    defence: worth(mage ? player.willpower : player.endurance),
  }
}

export async function fighters(tx: Executor, tribeId: number, onlyBarracks: boolean) {
  const rows = await tx
    .select({
      id: players.id,
      class: players.class,
      level: players.level,
      strength: players.strength,
      endurance: players.endurance,
      intelligence: players.intelligence,
      willpower: players.willpower,
      agility: players.agility,
      inBarracks: tribeMembers.inBarracks,
    })
    .from(tribeMembers)
    .innerJoin(players, eq(players.id, tribeMembers.playerId))
    .where(
      and(
        eq(tribeMembers.tribeId, tribeId),
        eq(tribeMembers.active, true),
        onlyBarracks ? eq(tribeMembers.inBarracks, true) : undefined,
      ),
    )
    .orderBy(asc(tribeMembers.joinedAt), asc(players.id))
  return rows.map(({ id, class: playerClass, level, inBarracks, ...stats }) => ({
    id,
    class: playerClass,
    level,
    inBarracks,
    ...memberStrength({ class: playerClass, level, ...stats }),
  }))
}
export type Fighters = Awaited<ReturnType<typeof fighters>>

export const armyStatus = (army: TribeArmy, now = new Date()): ArmyStatus =>
  army.returning
    ? 'returning'
    : army.arrivesAt > now
      ? 'travelling'
      : army.mission === 'attack'
        ? 'ready'
        : 'stationed'

/** Armia, która już wróciła do domu, przestaje istnieć: jej ludzie i sprzęt są znów wolni. */
const stillAway = () => or(eq(tribeArmies.returning, false), gt(tribeArmies.arrivesAt, new Date()))
export const armiesOf = (tx: Executor, tribeId: number): Promise<TribeArmy[]> =>
  tx
    .select()
    .from(tribeArmies)
    .where(and(eq(tribeArmies.tribeId, tribeId), stillAway()))
    .orderBy(asc(tribeArmies.id))

/** Odkłada do magazynu sprzęt armii, które wróciły, i usuwa te armie. */
export async function settleReturned(tx: Tx, tribeId: number): Promise<void> {
  const home = await tx
    .select({ id: tribeArmies.id })
    .from(tribeArmies)
    .where(
      and(
        eq(tribeArmies.tribeId, tribeId),
        eq(tribeArmies.returning, true),
        lte(tribeArmies.arrivesAt, new Date()),
      ),
    )
    .for('update')
  for (const { id } of home) {
    const gear = await tx.delete(tribeGear).where(eq(tribeGear.armyId, id)).returning()
    for (const { type, power, amount } of gear) await storeGear(tx, tribeId, type, power, amount)
    await tx.delete(tribeArmies).where(eq(tribeArmies.id, id))
  }
}

export async function storeGear(
  tx: Executor,
  tribeId: number,
  type: GearType,
  power: number,
  amount: number,
) {
  await tx
    .insert(tribeGear)
    .values({ tribeId, type, power, amount })
    .onConflictDoUpdate({
      target: [tribeGear.tribeId, tribeGear.type, tribeGear.power],
      targetWhere: sql`${tribeGear.armyId} is null`,
      set: { amount: sql`${tribeGear.amount} + excluded.amount` },
    })
}

interface GearPile {
  type: GearType
  power: number
  amount: number
}
/** Wolny sprzęt klanu, od najlepszego; razem z tym, który właśnie wrócił z wyprawy. */
export async function freeGear(tx: Executor, tribeId: number): Promise<GearPile[]> {
  return tx
    .select({
      type: tribeGear.type,
      power: tribeGear.power,
      amount: sql<number>`sum(${tribeGear.amount})::int`,
    })
    .from(tribeGear)
    .leftJoin(tribeArmies, eq(tribeArmies.id, tribeGear.armyId))
    .where(
      and(
        eq(tribeGear.tribeId, tribeId),
        or(
          isNull(tribeGear.armyId),
          and(eq(tribeArmies.returning, true), lte(tribeArmies.arrivesAt, new Date())),
        ),
      ),
    )
    .groupBy(tribeGear.type, tribeGear.power)
    .orderBy(desc(tribeGear.power))
}

/** Najlepsze sztuki dla `count` najemników: ile ich jest i jaką mają łączną siłę. */
export function bestGear(piles: readonly GearPile[], type: GearType, count: number) {
  const taken: GearPile[] = []
  let left = count
  for (const pile of piles) {
    if (pile.type !== type || left === 0) continue
    const amount = Math.min(pile.amount, left)
    taken.push({ ...pile, amount })
    left -= amount
  }
  return {
    taken,
    count: count - left,
    power: taken.reduce((sum, pile) => sum + pile.power * pile.amount, 0),
  }
}
export const gearCount = (piles: readonly GearPile[], type: GearType): number =>
  piles.reduce((sum, pile) => sum + (pile.type === type ? pile.amount : 0), 0)

/** Zdejmuje sprzęt ze stosów w magazynie. */
export async function takeGear(tx: Tx, tribeId: number, piles: readonly GearPile[]): Promise<void> {
  for (const { type, power, amount } of piles) {
    const stack = and(
      eq(tribeGear.tribeId, tribeId),
      isNull(tribeGear.armyId),
      eq(tribeGear.type, type),
      eq(tribeGear.power, power),
    )
    const [row] = await tx.select().from(tribeGear).where(stack).for('update')
    if (!row || row.amount < amount) throw new Error('takeGear: brak sprzętu w magazynie')
    if (row.amount === amount) await tx.delete(tribeGear).where(eq(tribeGear.id, row.id))
    else
      await tx
        .update(tribeGear)
        .set({ amount: row.amount - amount })
        .where(eq(tribeGear.id, row.id))
  }
}

export type BuildingLevels = Partial<Record<TribeBuildingType, number>>
export interface FortificationBonus {
  fort: number
  walls: number
  moat: number
  towers: number
}
/** Premie obronne w procentach. Z każdego rodzaju budowli liczy się tylko najlepsza. */
export function fortificationBonus(levels: BuildingLevels): FortificationBonus {
  const level = (type: TribeBuildingType) => levels[type] ?? 0
  const best = (...types: TribeBuildingType[]) =>
    Math.max(0, ...types.filter(level).map((type) => TRIBE_BUILDINGS[type].defence))
  // Nowocześniejsze wieże zastępują starsze, zamiast stać obok nich.
  const guard = Math.max(level('guardtower') - level('bastille'), 0)
  const watch = Math.max(level('watchtower') - level('guardtower') - level('bastille'), 0)
  return {
    fort: best('fort', 'citadel', 'castle'),
    walls: best('fortifications', 'walls', 'palisade'),
    moat: best('moat', 'drawbridge', 'barbican'),
    towers:
      level('bastille') * TRIBE_BUILDINGS.bastille.defence +
      guard * TRIBE_BUILDINGS.guardtower.defence +
      watch * TRIBE_BUILDINGS.watchtower.defence,
  }
}

async function buildingLevels(tx: Executor, tribeId: number): Promise<BuildingLevels> {
  const rows = await tx.select().from(tribeBuildings).where(eq(tribeBuildings.tribeId, tribeId))
  return Object.fromEntries(rows.map((row) => [row.type, row.amount]))
}

/** Ilu najemników zostało w domu. */
export async function freeMercenaries(tx: Executor, tribeId: number): Promise<number> {
  const [tribe] = await tx.select({ total: tribes.mercenaries }).from(tribes).where(eq(tribes.id, tribeId))
  const away = (await armiesOf(tx, tribeId)).reduce((sum, army) => sum + army.mercenaries, 0)
  return Math.max(0, (tribe?.total ?? 0) - away)
}

/** Sojusznicze armie, które dotarły bronić klanu. */
export const defendingArmies = (tx: Executor, tribeId: number): Promise<TribeArmy[]> =>
  tx
    .select()
    .from(tribeArmies)
    .where(
      and(
        eq(tribeArmies.targetTribeId, tribeId),
        eq(tribeArmies.mission, 'defence'),
        eq(tribeArmies.returning, false),
        lte(tribeArmies.arrivesAt, new Date()),
      ),
    )
    .orderBy(asc(tribeArmies.id))

/** Wszystkie siły, które liczyłyby się, gdyby klan właśnie został zaatakowany. */
export async function defenceOverview(tx: Executor, tribeId: number) {
  const members = await fighters(tx, tribeId, true)
  const gear = await freeGear(tx, tribeId)
  // Najemnik bez broni nie walczy.
  const mercenaries = Math.min(await freeMercenaries(tx, tribeId), gearCount(gear, 'weapon'))
  const equipment = Object.fromEntries(
    GEAR_TYPES.map((type) => {
      const { count, power } = bestGear(gear, type, mercenaries)
      return [type, { count, power: type === 'weapon' ? power * 2 : power }]
    }),
  ) as Record<GearType, { count: number; power: number }>
  const allies = []
  for (const army of await defendingArmies(tx, tribeId)) {
    allies.push({ army, support: addUp(await fighters(tx, army.tribeId, true)) })
  }
  const bonus = fortificationBonus(await buildingLevels(tx, tribeId))
  const own = addUp(members)
  const allied = addUp(allies.flatMap(({ army, support }) => [army, support]))
  const { weapon, armor, helmet, shield, legs } = equipment
  const base = {
    attack: own.attack + weapon.power + allied.attack,
    defence: own.defence + armor.power + helmet.power + shield.power + legs.power + allied.defence,
  }
  const percent = bonus.fort + bonus.walls + bonus.moat + bonus.towers
  return {
    members: { count: members.length, ...own },
    mercenaries: { count: mercenaries, equipment },
    allies,
    bonus,
    total: { attack: base.attack, defence: Math.round((base.defence * (100 + percent)) / 100) },
  }
}
