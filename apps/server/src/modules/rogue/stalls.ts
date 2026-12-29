import { phpRound } from '@orodlin/shared'
import { inArray } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { type Player, players } from '../../core/schema.ts'
import type { ActionResult } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { sleepingPlayers } from '../houses/service.ts'
import { arrestRogue } from './arrest.ts'
import {
  type CrimeStats,
  type CrimeWeather,
  crimeStats,
  crimeWeather,
  offencesAgainst,
  rogueRefusal,
} from './common.ts'
import type { OffenceKind } from './schema.ts'
import { commitTheft, fading, type Theft } from './theft.ts'

/** Kradzieże z kramów na targowisku. */

const STALL_CHANCE = { min: 5, max: 50 }
const STALL_SENTENCE = { levelsPerReset: 5, max: 20 }
const STALL_FAILURE_LESSON = 0.1

export const stallTheftEnergy = (level: number): number => level / 5
export const stallTheftBail = (level: number): number => 2 * (100 * level ** 2 + 5000)

export interface StallKeeper {
  level: number
  hp: number
  immune: boolean
  asleep: boolean
}
/** Szansa (w procentach) na okradzenie kramu; `times` to liczba prób u tego sprzedawcy od resetu. */
export function stallTheftChance(
  rogue: { stats: CrimeStats; level: number; robbery: number },
  keeper: StallKeeper,
  times = 0,
  weather: CrimeWeather = { patrols: 1, eclipse: 1 },
): number {
  const { stats, level, robbery } = rogue
  const talent = 10 + 3 * (stats.intelligence * stats.speed * stats.agility) ** (1 / 4) + robbery
  let chance = ((keeper.asleep ? 2 : 1) * talent) / (3 * level) / 2 ** times
  if (keeper.immune) chance -= 25 * keeper.level
  if (keeper.hp <= 0) chance *= 1.25
  const best = fading(Math.min(chance * weather.patrols, STALL_CHANCE.max), times)
  return Math.max(0, phpRound(phpRound(Math.max(STALL_CHANCE.min - times, best)) * weather.eclipse))
}

/** Szanse łotrzyka na okradzenie kramów podanych sprzedawców. */
export async function stallTheftOdds(
  tx: Executor,
  player: Player,
  keeperIds: readonly number[],
): Promise<Map<number, number>> {
  const ids = [...new Set(keeperIds)]
  if (!ids.length) return new Map()
  const rogue = { stats: await crimeStats(tx, player), level: player.level, robbery: player.robbery }
  const weather = await crimeWeather(tx, player.location)
  const times = await offencesAgainst(tx, player.id, 'stall_theft', ids)
  const asleep = await sleepingPlayers(tx, ids)
  const keepers = await tx
    .select({ id: players.id, level: players.level, hp: players.hp, immune: players.immune })
    .from(players)
    .where(inArray(players.id, ids))
  return new Map(
    keepers.map((keeper) => [
      keeper.id,
      stallTheftChance(rogue, { ...keeper, asleep: asleep.has(keeper.id) }, times.get(keeper.id), weather),
    ]),
  )
}

/** Tyle energii musi mieć każdy złodziej, choć doświadczony zużyje jej więcej i może skończyć na minusie. */
const ENERGY_NEEDED = 5

/**
 * Okrada kram gracza na dowolnym rynku; `loot` przenosi łup i opisuje go, a `offence` to przestępstwo,
 * które po udanej kradzieży zapamięta sprzedawca. Złodzieja nie powstrzymuje tu nawet jego własny immunitet.
 */
export async function stealFromStall(
  actor: Actor,
  keeperId: number,
  loot: Theft['loot'],
  offence: OffenceKind = 'stall_theft',
): Promise<ActionResult> {
  const refusal = rogueRefusal(actor.row, ENERGY_NEEDED)
  if (refusal) fail(refusal)
  const { level } = actor.row
  const odds = await stallTheftOdds(actor.tx, actor.row, [keeperId])
  return commitTheft(actor, {
    energy: stallTheftEnergy(level),
    chance: odds.get(keeperId)!,
    victimId: keeperId,
    offence: { kind: offence, targetId: keeperId },
    loot,
    failure: {
      kind: 'stall_theft',
      robbery: STALL_FAILURE_LESSON,
      caught: () =>
        arrestRogue(actor, {
          verdict: 'Próba kradzieży przedmiotu z rynku',
          charge: 'próbę kradzieży przedmiotu z rynku',
          duration: Math.min(Math.ceil(level / STALL_SENTENCE.levelsPerReset), STALL_SENTENCE.max),
          bail: stallTheftBail(level),
          victimId: keeperId,
          message:
            `Kiedy ${actor.gendered('próbowałeś', 'próbowałaś')} ukraść przedmiot z rynku, sprzedawca zauważył Cię ` +
            'i zaalarmował strażników. Błyskawicznie Cię otoczyli i zmusili do poddania. ' +
            `I tak oto ${actor.gendered('znalazłeś', 'znalazłaś')} się w lochach.`,
          notice: (rogue) =>
            `${actor.gendered('Mieszkaniec', 'Mieszkanka')} ${rogue} ${actor.gendered('próbował', 'próbowała')} ` +
            'okraść Twój kram. Na szczęście zauważyłeś to w porę i zaalarmowałeś strażników, ' +
            `którzy natychmiast ${actor.gendered('go', 'ją')} pojmali.`,
        }),
    },
  })
}
