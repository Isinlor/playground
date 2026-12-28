import { formatNumber } from '@orodlin/shared'
import { lockPlayer } from '../../core/actor.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { players } from '../../core/schema.ts'
import type { Tx } from '../../db/client.ts'
import { coreOwners, giveWildCore, weakenCore } from '../cores/service.ts'
import {
  flood,
  harvestDay,
  playersWithDeposits,
  playersWithFields,
  richVein,
  shaftCollapse,
} from '../gathering/service.ts'
import { goblinRaid, playersWithOutposts, royalGrant } from '../outposts/service.ts'

/** Zdarzenia, które raz dotykają wylosowanych graczy. */

/** Gatunki, które mogą się urodzić podczas godów: od Łasicy po Czarnego Smoka. */
const NEWBORN_SPECIES = 30
const MAX_BANK_PERCENT = 5
const MAX_ILLNESS_PERCENT = 5

/** Losuje bez powtórzeń co najwyżej `limit` numerów (początek tasowania Fishera-Yatesa). */
function draw(ids: Iterable<number>, limit: number): number[] {
  const deck = [...ids].sort((a, b) => a - b)
  const drawn = Math.min(limit, deck.length)
  for (let index = 0; index < drawn; index++) {
    const other = rng.int(index, deck.length - 1)
    const chosen = deck[other]!
    deck[other] = deck[index]!
    deck[index] = chosen
  }
  return deck.slice(0, drawn)
}

const everyone = async (tx: Tx): Promise<number[]> =>
  (await tx.select({ id: players.id }).from(players)).map(({ id }) => id)

/**
 * Losuje ofiary spośród `eligible` i wywołuje na nich `affect`. Górną granicę liczby ofiar wyznacza
 * liczba wszystkich graczy: dobre zdarzenia mogą objąć każdego, złe najwyżej połowę krainy.
 */
async function strike(
  tx: Tx,
  eligible: (tx: Tx) => Promise<number[]>,
  affect: (tx: Tx, playerId: number) => Promise<boolean>,
  reach: 'all' | 'half',
): Promise<number> {
  const population = (await everyone(tx)).length
  const most = Math.max(1, reach === 'all' ? population : Math.floor(population / 2))
  let affected = 0
  for (const playerId of draw(await eligible(tx), rng.int(1, most))) {
    if (await affect(tx, playerId)) affected++
  }
  return affected
}

async function newborn(tx: Tx, playerId: number): Promise<boolean> {
  const species = await giveWildCore(tx, playerId, rng.int(1, NEWBORN_SPECIES))
  await addLog(
    tx,
    playerId,
    `Na wycieraczce przed domem znajdujesz małe zwierzątko, to ${species}! ` +
      'Nowy pupilek został umieszczony w zagrodzie chowańców.',
    'event',
  )
  return true
}

/** Zmienia stan konta w banku o kilka procent. */
const bankShare =
  (sign: 1 | -1, describe: (percent: number, gold: string) => string) =>
  async (tx: Tx, playerId: number): Promise<boolean> => {
    const player = await lockPlayer(tx, playerId)
    const percent = rng.int(1, MAX_BANK_PERCENT)
    const gold = Math.floor((player.row.bank * percent) / 100)
    await player.update({ bank: player.row.bank + sign * gold })
    await player.log(describe(percent, formatNumber(gold)), 'event')
    return true
  }
const taxRefund = bankShare(
  1,
  (percent, gold) => `Otrzymałeś zwrot podatku w wysokości ${percent}% (${gold}) kwoty posiadanej w banku.`,
)
const bankRobbery = bankShare(
  -1,
  (percent, gold) => `Zdefraudowano ${percent}% (${gold}) kwoty posiadanej w banku.`,
)

/** Zaraza dotyka chowańców, a nie graczy: jeden właściciel może mieć kilka chorych. */
async function familiarIllness(tx: Tx): Promise<number> {
  const owners = await coreOwners(tx)
  const most = Math.max(1, Math.floor((owners.size - 1) / 2))
  const sick = draw(owners.keys(), rng.int(1, most))
  for (const coreId of sick) await weakenCore(tx, coreId, rng.int(1, MAX_ILLNESS_PERCENT) / 100)
  const worried = new Set(sick.map((coreId) => owners.get(coreId)!))
  for (const playerId of worried) {
    await addLog(
      tx,
      playerId,
      `Z powodu panującej choroby część Twoich chowańców straciła do ${MAX_ILLNESS_PERCENT}% statystyk.`,
      'event',
    )
  }
  return worried.size
}

/** Każde zdarzenie zwraca liczbę graczy, których objęło. */
export const PLAYER_EVENTS = {
  harvest_day: (tx) => strike(tx, playersWithFields, harvestDay, 'all'),
  familiar_mating: (tx) => strike(tx, everyone, newborn, 'all'),
  tax_ref: (tx) => strike(tx, everyone, taxRefund, 'all'),
  rich_minerals: (tx) => strike(tx, playersWithDeposits, richVein, 'all'),
  king_grand: (tx) => strike(tx, playersWithOutposts, royalGrant, 'all'),
  flood: (tx) => strike(tx, playersWithFields, flood, 'half'),
  cave_in_player: (tx) => strike(tx, playersWithDeposits, shaftCollapse, 'half'),
  goblin_attack: (tx) => strike(tx, playersWithOutposts, goblinRaid, 'half'),
  familiar_illness: familiarIllness,
  stole_deposit: (tx) => strike(tx, everyone, bankRobbery, 'half'),
} satisfies Record<string, (tx: Tx) => Promise<number>>
export type PlayerEvent = keyof typeof PLAYER_EVENTS
