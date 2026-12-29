import {
  ARMY_TRAVEL_SECONDS,
  ASTRAL_COMPONENT_KINDS,
  ASTRAL_PLAN_KINDS,
  type AstralKind,
  playerTag,
  plural,
  tribeLink,
} from '@orodlin/shared'
import { and, asc, eq, gte, inArray, lte, ne, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { rng } from '../../core/rng.ts'
import { astralPieces, tribes } from '../../core/schema.ts'
import type { Executor, Tx } from '../../db/client.ts'
import {
  addUp,
  armyStatus,
  defenceOverview,
  fighters,
  freeGear,
  pickGear,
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

/** Rozbita armia przepada razem ze sprzętem; najęci ludzie nadal liczą się klanowi. */
const destroyArmies = (tx: Tx, armies: readonly TribeArmy[]) =>
  tx.delete(tribeArmies).where(
    inArray(
      tribeArmies.id,
      armies.map((army) => army.id),
    ),
  )

/**
 * Klęska rozbija wszystkie armie, które dotarły pod ten sam klan z tym samym hasłem. Hasło jest jedynym
 * znakiem rozpoznawczym, więc ginie także zwycięska armia obrońców, jeśli przypadkiem je dzieliła.
 */
const scatter = (tx: Tx, army: TribeArmy) =>
  tx
    .delete(tribeArmies)
    .where(
      and(
        eq(tribeArmies.targetTribeId, army.targetTribeId),
        eq(tribeArmies.password, army.password),
        lte(tribeArmies.arrivesAt, new Date()),
      ),
    )

/** Giną najemnicy, którzy bronili siedziby, a z nimi ich uzbrojenie. */
async function killGarrison(tx: Tx, tribeId: number, mercenaries: number): Promise<void> {
  if (!mercenaries) return
  const gear = await freeGear(tx, tribeId)
  for (const type of GEAR_TYPES) await takeGear(tx, tribeId, pickGear(gear, type, mercenaries, 'worst').taken)
  await tx
    .update(tribes)
    .set({ mercenaries: sql`${tribes.mercenaries} - ${mercenaries}` })
    .where(eq(tribes.id, tribeId))
}

/**
 * Rabuje 5-15% każdego dobra. Sojusznik dostaje tyle, ile jego armia i klanowicze znaczą wobec siły
 * wszystkich armii i klanowiczów dowódcy, a dowódca resztę.
 */
async function plunder(tx: Tx, victimId: number, leader: Side, allies: readonly Side[]) {
  const stock = await tribeStock(tx, victimId)
  const total = leader.attack + allies.reduce((sum, { army }) => sum + army.attack, 0)
  const ratios = allies.map(({ attack }) => attack / total)
  const allied = ratios.reduce((sum, ratio) => sum + ratio, 0)
  // Silni klanowicze sojuszników mogliby dostać razem więcej, niż zrabowano.
  const scale = Math.max(1, allied)
  const lost: TribeCost = {}
  const won: TribeCost = {}
  for (const goods of TRIBE_GOODS) {
    if (stock[goods] < MIN_LOOTABLE) continue
    const percent = rng.int(5, 15)
    lost[goods] = Math.trunc((stock[goods] * percent) / 100)
    won[goods] = Math.trunc(((stock[goods] * percent) / 100) * (1 - allied / scale))
    await takeFromTribe(tx, victimId, goods, lost[goods])
    await giveToTribe(tx, leader.army.tribeId, goods, won[goods])
    for (const [i, { army }] of allies.entries()) {
      const share = Math.trunc((stock[goods] * percent * (ratios[i]! / scale)) / 100)
      await giveToTribe(tx, army.tribeId, goods, share)
    }
  }
  return { lost, won }
}

/** Szczęśliwy zwycięzca zabiera też cały stos elementów astralnych, o ile sam takich nie ma. */
async function plunderAstral(tx: Tx, victimId: number, winnerId: number) {
  const stored = (tribeId: number, kinds: readonly AstralKind[]) =>
    tx
      .select()
      .from(astralPieces)
      .where(and(eq(astralPieces.tribeId, tribeId), inArray(astralPieces.kind, [...kinds])))
      .orderBy(asc(astralPieces.id))
  const steal = async (row: typeof astralPieces.$inferSelect) => {
    const same = (await stored(winnerId, [row.kind])).some(
      ({ tier, piece }) => tier === row.tier && piece === row.piece,
    )
    if (same) return 0
    await tx.update(astralPieces).set({ tribeId: winnerId }).where(eq(astralPieces.id, row.id))
    return row.amount
  }
  let pieces = 0
  let components = 0
  const [pieceRoll, componentRoll, luckyRoll] = [rng.int(1, 100), rng.int(1, 100), rng.int(1, 100)]
  const ownedPieces = await stored(victimId, ASTRAL_PLAN_KINDS)
  if (pieceRoll > 50 && ownedPieces.length) pieces += await steal(rng.pick(ownedPieces))
  const ownedComponents = await stored(victimId, ASTRAL_COMPONENT_KINDS)
  if (componentRoll <= 15 && ownedComponents.length) components += await steal(rng.pick(ownedComponents))
  if (luckyRoll <= 3) {
    for (const stack of await stored(victimId, ASTRAL_PLAN_KINDS)) {
      if (rng.int(1, 100) <= 5) pieces += await steal(stack)
    }
  }
  return [
    pieces &&
      `${pieces} ${plural(pieces, 'fragment astralny', 'fragmenty astralne', 'fragmentów astralnych')}`,
    components &&
      `${components} ${plural(components, 'komponent astralny', 'komponenty astralne', 'komponentów astralnych')}`,
  ].filter(Boolean) as string[]
}

/**
 * Najeźdźcy niszczą też 1-150 energii przeznaczonej dziś na astralną machinę. Gdy jest jej mniej, niż
 * chcieli zniszczyć, cała ocaleje.
 */
async function drainMachine(tx: Tx, victimId: number): Promise<number> {
  const lost = rng.int(1, 150)
  const drained = await tx
    .update(tribeAstral)
    .set({ machineDirected: sql`${tribeAstral.machineDirected} - ${lost}` })
    .where(and(eq(tribeAstral.tribeId, victimId), gte(tribeAstral.machineDirected, lost)))
    .returning()
  return drained.length ? lost : 0
}

const spoils = (heading: string, parts: string[]): string => {
  const list = parts.filter(Boolean)
  return list.length ? ` ${heading}: ${list.join(', ')}.` : ''
}

/** Szturm na siedzibę klanu: armia dowódcy ze wszystkimi klanowiczami i armie sojuszników. */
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
    attack: one.attack + addUp(await fighters(tx, one.tribeId)).attack,
  })
  const leader = await sideOf(army)
  const garrison = await defenceOverview(tx, victimId)
  const force = leader.attack + allied.reduce((sum, ally) => sum + ally.attack, 0)
  const attack = (force * rng.int(90, 110)) / 100
  const defence = (garrison.total.defence * rng.int(90, 110)) / 100

  const opening = `Twój klan zaatakował klan ${tribeLink(names.get(victimId)!)} z rozkazu ${playerTag(actor)}`
  const defenderOpening = `Twój klan został zaatakowany przez ${tribeLink(names.get(army.tribeId)!)}`
  const tell = async (mine: string, theirs: string) => {
    await notifyTribe(tx, victimId, 'headquartersManage', theirs, { category: 'fight' })
    await notifyTribe(tx, army.tribeId, 'headquartersManage', mine, { category: 'fight' })
  }

  if (attack === defence) {
    await sendHome(tx, armies)
    const draw = 'Walka nie została rozstrzygnięta, a obydwie armie rozeszły się bez strat.'
    const message = `${opening}. ${draw}`
    await tell(message, `${defenderOpening}. ${draw}`)
    return { message, tone: 'info' }
  }

  if (attack < defence) {
    await scatter(tx, army)
    const message = `${opening} i przegrał. Wasze wojska rozpierzchły się, a uczestnicy wyprawy padli martwi.`
    await tell(message, `${defenderOpening} i wygrał.`)
    return { message, tone: 'danger' }
  }

  await killGarrison(tx, victimId, garrison.mercenaries.count)
  if (garrison.allies.length) {
    await destroyArmies(
      tx,
      garrison.allies.map((ally) => ally.army),
    )
  }
  const { lost, won } = await plunder(tx, victimId, leader, await Promise.all(allied.map(sideOf)))
  const astral = await plunderAstral(tx, victimId, army.tribeId)
  const energy = await drainMachine(tx, victimId)
  await sendHome(tx, armies)

  const message = `${opening} i wygrał.${spoils('Zebrane łupy', [describeGoods(won), ...astral])}`
  await tell(
    message,
    `${defenderOpening} i przegrał.${spoils('Tracicie', [
      describeGoods(lost),
      ...astral,
      energy ? `${energy} energii przeznaczonej na budowę astralnej machiny` : '',
    ])}`,
  )
  return { message, tone: 'success' }
}
