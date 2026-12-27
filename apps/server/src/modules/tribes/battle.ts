import {
  ARMY_TRAVEL_SECONDS,
  ASTRAL_COMPONENT_KINDS,
  ASTRAL_PLAN_KINDS,
  type AstralKind,
  playerTag,
  plural,
  tribeLink,
} from '@orodlin/shared'
import { and, asc, eq, inArray, ne, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { addAstral, takeAstral } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { astralPieces, tribes } from '../../core/schema.ts'
import type { Executor, Tx } from '../../db/client.ts'
import {
  addUp,
  armyStatus,
  bestGear,
  defenceOverview,
  fighters,
  freeGear,
  settleReturned,
  takeGear,
} from './military.ts'
import { GEAR_TYPES, type TribeArmy, tribeArmies, tribeAstral } from './schema.ts'
import { notifyTribe } from './service.ts'
import {
  describeGoods,
  giveToTribe,
  TRIBE_GOODS,
  type TribeCost,
  takeFromTribe,
  tribeStock,
} from './stock.ts'

/** Poniżej tej ilości nie opłaca się rabować. */
const MIN_LOOTABLE = 15

/** Armie innych klanów z tym samym celem, misją i hasłem. */
export const alliesOf = (tx: Executor, army: TribeArmy): Promise<TribeArmy[]> =>
  tx
    .select()
    .from(tribeArmies)
    .where(
      and(
        eq(tribeArmies.targetTribeId, army.targetTribeId),
        eq(tribeArmies.password, army.password),
        eq(tribeArmies.mission, army.mission),
        eq(tribeArmies.returning, false),
        ne(tribeArmies.id, army.id),
      ),
    )
    .orderBy(asc(tribeArmies.id))

/** Rozkaz do wspólnego ataku wydaje ten, kto pierwszy dotarł pod mury. */
export const isLeadingArmy = (army: TribeArmy, allies: readonly TribeArmy[]): boolean =>
  allies
    .filter((ally) => armyStatus(ally) === 'ready')
    .every(
      (ally) => army.arrivesAt < ally.arrivesAt || (+army.arrivesAt === +ally.arrivesAt && army.id < ally.id),
    )

interface Side {
  army: TribeArmy
  attack: number
}

async function lockTribes(tx: Tx, ids: number[]): Promise<Map<number, { id: number; name: string }>> {
  const rows = await tx
    .select({ id: tribes.id, name: tribes.name })
    .from(tribes)
    .where(inArray(tribes.id, ids))
    .orderBy(asc(tribes.id))
    .for('update')
  return new Map(rows.map((row) => [row.id, row]))
}

async function sendHome(tx: Tx, armies: readonly TribeArmy[]): Promise<void> {
  await tx
    .update(tribeArmies)
    .set({ returning: true, arrivesAt: new Date(Date.now() + ARMY_TRAVEL_SECONDS * 1000) })
    .where(
      inArray(
        tribeArmies.id,
        armies.map((army) => army.id),
      ),
    )
}

const loseMercenaries = (tx: Tx, tribeId: number, count: number) =>
  tx
    .update(tribes)
    .set({ mercenaries: sql`greatest(${tribes.mercenaries} - ${count}, 0)` })
    .where(eq(tribes.id, tribeId))

/** Rozbita armia przepada razem ze sprzętem i najemnikami. */
async function destroyArmies(tx: Tx, armies: readonly TribeArmy[]): Promise<void> {
  for (const army of armies) {
    await tx.delete(tribeArmies).where(eq(tribeArmies.id, army.id))
    await loseMercenaries(tx, army.tribeId, army.mercenaries)
  }
}

/** Giną najemnicy, którzy bronili siedziby, a z nimi ich uzbrojenie. */
async function killGarrison(tx: Tx, tribeId: number, mercenaries: number): Promise<void> {
  if (!mercenaries) return
  const gear = await freeGear(tx, tribeId)
  for (const type of GEAR_TYPES) await takeGear(tx, tribeId, bestGear(gear, type, mercenaries).taken)
  await loseMercenaries(tx, tribeId, mercenaries)
}

/** Rabuje 5-15% każdego dobra i dzieli łup według udziału w sile ataku. */
async function plunder(tx: Tx, victimId: number, [leader, ...allies]: readonly [Side, ...Side[]]) {
  const stock = await tribeStock(tx, victimId)
  const total = leader.attack + allies.reduce((sum, ally) => sum + ally.attack, 0)
  const lost: TribeCost = {}
  const shares = new Map<number, TribeCost>([leader, ...allies].map(({ army }) => [army.tribeId, {}]))
  for (const goods of TRIBE_GOODS) {
    if (stock[goods] < MIN_LOOTABLE) continue
    const loot = Math.floor((stock[goods] * rng.int(5, 15)) / 100)
    if (!loot || !(await takeFromTribe(tx, victimId, goods, loot))) continue
    lost[goods] = loot
    let rest = loot
    for (const ally of allies) {
      const share = Math.floor((loot * ally.attack) / total)
      shares.get(ally.army.tribeId)![goods] = share
      await giveToTribe(tx, ally.army.tribeId, goods, share)
      rest -= share
    }
    shares.get(leader.army.tribeId)![goods] = rest
    await giveToTribe(tx, leader.army.tribeId, goods, rest)
  }
  return { lost, shares }
}

/** Szczęśliwy zwycięzca zabiera też coś z magazynu astralnego. */
async function plunderAstral(tx: Tx, victimId: number, winnerId: number) {
  const stored = (kinds: readonly AstralKind[]) =>
    tx
      .select()
      .from(astralPieces)
      .where(and(eq(astralPieces.tribeId, victimId), inArray(astralPieces.kind, [...kinds])))
      .orderBy(asc(astralPieces.kind), asc(astralPieces.tier), asc(astralPieces.piece))
  const steal = async ({ kind, tier, piece }: { kind: AstralKind; tier: number; piece: number }) => {
    const taken = await takeAstral(tx, { tribeId: victimId }, { kind, tier, piece })
    if (taken) await addAstral(tx, { tribeId: winnerId }, { kind, tier, piece })
    return taken ? 1 : 0
  }
  let pieces = 0
  let components = 0
  const [pieceRoll, componentRoll, luckyRoll] = [rng.int(1, 100), rng.int(1, 100), rng.int(1, 100)]
  const ownedPieces = await stored(ASTRAL_PLAN_KINDS)
  if (pieceRoll > 50 && ownedPieces.length) pieces += await steal(rng.pick(ownedPieces))
  const ownedComponents = await stored(ASTRAL_COMPONENT_KINDS)
  if (componentRoll <= 15 && ownedComponents.length) components += await steal(rng.pick(ownedComponents))
  if (luckyRoll <= 3) {
    for (const piece of await stored(ASTRAL_PLAN_KINDS)) {
      if (rng.int(1, 100) <= 5) pieces += await steal(piece)
    }
  }
  return [
    pieces &&
      `${pieces} ${plural(pieces, 'fragment astralny', 'fragmenty astralne', 'fragmentów astralnych')}`,
    components && `${components} komponent astralny`,
  ].filter(Boolean) as string[]
}

/** Najeźdźcy niszczą też część energii przeznaczonej dziś na astralną machinę. */
async function drainMachine(tx: Tx, victimId: number): Promise<number> {
  const [machine] = await tx.select().from(tribeAstral).where(eq(tribeAstral.tribeId, victimId)).for('update')
  if (!machine?.machineDirected) return 0
  const lost = Math.min(rng.int(1, 150), machine.machineDirected)
  await tx
    .update(tribeAstral)
    .set({ machineDirected: machine.machineDirected - lost })
    .where(eq(tribeAstral.tribeId, victimId))
  return lost
}

const countResult = (tx: Tx, tribeId: number, column: 'wins' | 'losses') =>
  tx
    .update(tribes)
    .set({ [column]: sql`${tribes[column]} + 1` })
    .where(eq(tribes.id, tribeId))

const spoils = (heading: string, parts: string[]): string => {
  const list = parts.filter(Boolean)
  return list.length ? ` ${heading}: ${list.join(', ')}.` : ''
}

/** Szturm na siedzibę klanu: armia dowódcy, armie sojuszników i skoszarowani klanowicze razem. */
export async function storm(
  tx: Tx,
  actor: Actor,
  army: TribeArmy,
): Promise<{ message: string; tone: 'success' | 'info' | 'danger' }> {
  const allied = (await alliesOf(tx, army)).filter((ally) => armyStatus(ally) === 'ready')
  const armies = [army, ...allied]
  const names = await lockTribes(tx, [army.targetTribeId, ...armies.map((one) => one.tribeId)])
  const victimId = army.targetTribeId
  await settleReturned(tx, victimId)

  const sideOf = async (one: TribeArmy): Promise<Side> => ({
    army: one,
    attack: one.attack + addUp(await fighters(tx, one.tribeId, true)).attack,
  })
  const sides: [Side, ...Side[]] = [await sideOf(army)]
  for (const ally of allied) sides.push(await sideOf(ally))
  const garrison = await defenceOverview(tx, victimId)
  const attack = (sides.reduce((sum, side) => sum + side.attack, 0) * rng.int(90, 110)) / 100
  const defence = (garrison.total.defence * rng.int(90, 110)) / 100

  const attackerLink = tribeLink(names.get(army.tribeId)!)
  const opening = `Twój klan zaatakował klan ${tribeLink(names.get(victimId)!)} z rozkazu ${playerTag(actor)}`
  const defenderOpening = `Twój klan został zaatakowany przez ${attackerLink}`
  const tell = (tribeId: number, body: string) =>
    notifyTribe(tx, tribeId, 'headquartersManage', body, { category: 'fight' })

  if (attack === defence) {
    await sendHome(tx, armies)
    const draw = 'Walka nie została rozstrzygnięta, a obydwie armie rozeszły się bez strat.'
    for (const { tribeId } of armies) await tell(tribeId, `${opening}. ${draw}`)
    await tell(victimId, `${defenderOpening}. ${draw}`)
    return { message: `${opening}. ${draw}`, tone: 'info' }
  }

  if (attack < defence) {
    await destroyArmies(tx, armies)
    for (const { tribeId } of armies) await countResult(tx, tribeId, 'losses')
    await countResult(tx, victimId, 'wins')
    const message = `${opening} i przegrał. Wasze wojska rozpierzchły się, a uczestnicy wyprawy padli martwi.`
    for (const { tribeId } of armies) await tell(tribeId, message)
    await tell(victimId, `${defenderOpening} i wygrał.`)
    return { message, tone: 'danger' }
  }

  await killGarrison(tx, victimId, garrison.mercenaries.count)
  const fallen = garrison.allies.map((ally) => ally.army)
  await destroyArmies(tx, fallen)
  const { lost, shares } = await plunder(tx, victimId, sides)
  const astral = await plunderAstral(tx, victimId, army.tribeId)
  const energy = await drainMachine(tx, victimId)
  await sendHome(tx, armies)
  for (const { tribeId } of armies) await countResult(tx, tribeId, 'wins')
  await countResult(tx, victimId, 'losses')

  const lootOf = (tribeId: number) =>
    spoils('Zebrane łupy', [describeGoods(shares.get(tribeId)!), ...(tribeId === army.tribeId ? astral : [])])
  for (const { tribeId } of armies) await tell(tribeId, `${opening} i wygrał.${lootOf(tribeId)}`)
  await tell(
    victimId,
    `${defenderOpening} i przegrał.${spoils('Tracicie', [
      describeGoods(lost),
      ...astral,
      energy ? `${energy} energii przeznaczonej na budowę astralnej machiny` : '',
    ])}`,
  )
  for (const ally of fallen) {
    await tell(
      ally.tribeId,
      `Wasza armia broniąca klanu ${tribeLink(names.get(victimId)!)} została rozbita przez ${attackerLink}.`,
    )
  }
  return { message: `${opening} i wygrał.${lootOf(army.tribeId)}`, tone: 'success' }
}
