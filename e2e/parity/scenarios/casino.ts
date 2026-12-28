import { and, eq, isNull } from 'drizzle-orm'
import { legacyRows, legacyRun } from '../legacy.ts'
import { type ModernPlayer, modernDb, schema } from '../modern.ts'
import { partnerOf, partnerState, withPartner } from '../partner.ts'
import { legacyReset, modernReset } from '../resets.ts'
import { type Pair, type Scenario, scenario } from '../scenario.ts'
import type { FullPlayer } from '../state.ts'

const { getSetting, setSetting } = await import('@orodlin/server/core/settings')

/** Hazard: oczko z Rekinowym Drewutem, automaty i Wielka Loteria. Kasy są wspólne, więc wszystko idzie po kolei. */

const { blackjackGames, blackjackStats, casinoRecords, lotteries, lotteryCoupons, lotteryPrizes } = schema

// --- oczko ---------------------------------------------------------------------------------------------
const openBank =
  (gold: number): NonNullable<Scenario['before']> =>
  async ({ legacy, modern }) => {
    await legacyRun(
      `UPDATE blackjack_cash SET npc_gold=${gold}; TRUNCATE blackjack_top;
       UPDATE blackjack_stats SET games_played=0, games_won=0, games_lost=0, gold_won=0, gold_lost=0 WHERE id=${legacy.id}`,
    )
    await setSetting(modernDb, 'blackjackBank', gold)
    await modernDb.delete(casinoRecords)
    for (const table of [blackjackGames, blackjackStats]) {
      await modernDb.delete(table).where(eq(table.playerId, modern.id))
    }
  }
const tableState: NonNullable<Scenario['extra']> = async ({ legacy, modern }) => {
  const [old] = await legacyRows<Record<string, number>>(
    `SELECT s.*, c.npc_gold AS bank, (SELECT COALESCE(SUM(gold_winner), 0) FROM blackjack_top) AS records
     FROM blackjack_stats s, blackjack_cash c WHERE s.id=${legacy.id}`,
  )
  const [now] = await modernDb.select().from(blackjackStats).where(eq(blackjackStats.playerId, modern.id))
  const records = await modernDb.select().from(casinoRecords)
  return {
    legacy: {
      'kasa krupiera': old!.bank!,
      rozdania: old!.games_played!,
      wygrane: old!.games_won!,
      przegrane: old!.games_lost!,
      'złoto wygrane': old!.gold_won!,
      'złoto przegrane': old!.gold_lost!,
      'tablica wygranych': Number(old!.records),
    },
    modern: {
      'kasa krupiera': await getSetting(modernDb, 'blackjackBank'),
      rozdania: now?.played ?? 0,
      wygrane: now?.won ?? 0,
      przegrane: now?.lost ?? 0,
      'złoto wygrane': now?.goldWon ?? 0,
      'złoto przegrane': now?.goldLost ?? 0,
      'tablica wygranych': records.reduce((sum, { gold }) => sum + gold, 0),
    },
  }
}
type Move = 'draw' | 'double' | 'stand'
const BUTTON: Record<Move, string> = { draw: 'DrawCard', double: 'DoubleBet', stand: 'TableStand' }
/** Gracz trzyma się planu ruchów, dopóki rozdanie trwa. Ruchy po jego końcu w starej grze nic już nie robią. */
const playHand = (stake: number, moves: readonly Move[]): Pick<Scenario, 'legacy' | 'modern'> => ({
  legacy: async (hero) => {
    let page = await hero.open('casino.php?game=blackjack&step=play', { MoneyBet: stake })
    for (const move of moves) {
      page = await hero.open('casino.php?game=blackjack&step=play&step2=draw', { [BUTTON[move]]: 'tak' })
    }
    return page
  },
  modern: async (hero: ModernPlayer) => {
    let answer = await hero.act('casino.blackjack.start', { stake })
    for (const move of moves) if (answer.ok) answer = await hero.act(`casino.blackjack.${move}`)
    return answer
  },
})
const pirate: Partial<FullPlayer> = { location: 'town3', gold: 50_000, level: 2 }
const hands: [string, readonly Move[], number, number][] = [
  ['jedna karta i pas', ['draw', 'stand'], 1_000_000, 200],
  ['dwie karty i pas', ['draw', 'draw', 'stand'], 1_000_000, 250],
  ['trzy karty i pas', ['draw', 'draw', 'draw', 'stand'], 1_000_000, 250],
  ['podbicie po dwóch kartach', ['draw', 'draw', 'double'], 1_000_000, 250],
  ['podbicie, na które krupiera nie stać', ['draw', 'draw', 'double'], 2000, 250],
  ['karty do skutku', ['draw', 'draw', 'draw', 'draw', 'draw', 'draw', 'draw', 'draw'], 1_000_000, 250],
  ['oczko bez premii, gdy kasa pusta', ['draw', 'draw', 'draw', 'draw', 'stand'], 2000, 250],
]
for (const [label, moves, bank, trials] of hands) {
  scenario({
    name: `oczko: ${label}`,
    state: { player: pirate },
    trials,
    serial: true,
    before: openBank(bank),
    ...playHand(2000, moves),
    extra: tableState,
  })
}
scenario({
  name: 'oczko: nowe rozdanie w trakcie gry przegrywa stawkę',
  state: { player: pirate },
  serial: true,
  before: openBank(1_000_000),
  legacy: async (hero) => {
    await playHand(2000, []).legacy(hero)
    return hero.open('casino.php?game=blackjack')
  },
  modern: async (hero) => {
    await playHand(2000, []).modern(hero)
    return hero.act('casino.blackjack.abandon')
  },
  extra: tableState,
})
for (const [label, stake, bank, player] of [
  ['stawka za niska', 1999, 1_000_000, {}],
  ['stawka ponad sakiewkę', 50_001, 1_000_000, {}],
  ['stawka ponad kasę krupiera', 5001, 5000, {}],
  ['pusta kasa krupiera', 2000, 0, {}],
  ['martwy gracz', 2000, 1_000_000, { hp: 0 }],
  ['inne miasto', 2000, 1_000_000, { location: 'altara' }],
] as const) {
  scenario({
    name: `oczko: ${label}`,
    state: { player: { ...pirate, ...player } },
    serial: true,
    before: openBank(bank),
    ...playHand(stake, []),
    extra: tableState,
    refused: true,
  })
}

// --- automaty --------------------------------------------------------------------------------------------
const TICKET = 500
const fillJackpot = async (jackpot: number) => {
  await legacyRun(
    `UPDATE games_settings SET slot_reward=${jackpot}; TRUNCATE slots_best_rewards; UPDATE lottery_settings SET ticket_price=${TICKET}`,
  )
  await setSetting(modernDb, 'slotJackpot', jackpot)
  await modernDb.delete(casinoRecords)
  await modernDb.update(lotteries).set({ ticketPrice: TICKET }).where(isNull(lotteries.drawnAt))
}
const jackpotState = async () => {
  const [old] = await legacyRows<{ jackpot: number; records: number }>(
    'SELECT slot_reward AS jackpot, (SELECT COALESCE(SUM(reward_value), 0) FROM slots_best_rewards) AS records FROM games_settings',
  )
  const records = await modernDb.select().from(casinoRecords)
  return {
    legacy: { pula: old!.jackpot, 'tablica wygranych': Number(old!.records) },
    modern: {
      pula: await getSetting(modernDb, 'slotJackpot'),
      'tablica wygranych': records.reduce((sum, { gold }) => sum + gold, 0),
    },
  }
}
const TICKETS = ['cheap', 'regular', 'expensive'] as const
const spin = (ticket: number): Pick<Scenario, 'legacy' | 'modern'> => ({
  legacy: (hero) => hero.open('games.php?game=slots&step=play', { slotCaution: ticket }),
  modern: (hero) => hero.act('casino.slots.spin', { ticket: TICKETS[ticket] }),
})
for (const [ticket, label] of ['tania', 'zwykła', 'droga'].entries()) {
  scenario({
    name: `automaty: kaucja ${label}`,
    state: { player: { level: 30 } },
    trials: 400,
    serial: true,
    before: () => fillJackpot(123_456),
    ...spin(ticket),
    extra: jackpotState,
  })
}
for (const [label, player] of [
  ['bez energii', { energy: 0.34 }],
  ['bez złota', { gold: 249 }],
  ['martwy gracz', { hp: 0 }],
] as const) {
  scenario({
    name: `automaty: ${label}`,
    state: { player: { level: 30, ...player } },
    serial: true,
    before: () => fillJackpot(5000),
    ...spin(2),
    extra: jackpotState,
    refused: true,
  })
}

// --- loteria -----------------------------------------------------------------------------------------------
interface Round {
  resetsLeft?: number
  carriedOver?: number
  /** Losy gracza i partnera, sprzedane w tej kolejności. */
  mine?: number
  theirs?: number
}
const openRound = async (pair: Pair, { resetsLeft = 50, carriedOver = 0, mine = 0, theirs = 0 }: Round) => {
  const owners = { legacy: pair.legacy.id, modern: pair.modern.id }
  const others = theirs && { legacy: partnerOf(pair.legacy).id, modern: partnerOf(pair.modern).id }
  const coupons = [...Array(mine).fill(owners), ...Array(theirs).fill(others)] as (typeof owners)[]
  await legacyRun(
    `TRUNCATE lottery; UPDATE lottery_settings SET ticket_price=${TICKET}, duration=${resetsLeft}, accumulation=${carriedOver}, lastsum=0, highestsum=0`,
  )
  for (const { legacy } of coupons) await legacyRun(`INSERT INTO lottery (owner) VALUES (${legacy})`)
  await modernDb.delete(lotteries)
  const [round] = await modernDb
    .insert(lotteries)
    .values({ ticketPrice: TICKET, resetsLeft, carriedOver })
    .returning()
  if (!coupons.length) return
  await modernDb
    .insert(lotteryCoupons)
    .values(
      coupons.map(({ modern }, index) => ({ lotteryId: round!.id, number: index + 1, playerId: modern })),
    )
}
const roundState: NonNullable<Scenario['extra']> = async ({ legacy, modern }) => {
  const [old] = await legacyRows<Record<string, number>>(
    `SELECT *, (SELECT COUNT(*) FROM lottery WHERE owner=${legacy.id}) AS mine FROM lottery_settings`,
  )
  const [now] = await modernDb.select().from(lotteries).where(isNull(lotteries.drawnAt))
  const mine = await modernDb
    .select()
    .from(lotteryCoupons)
    .where(and(eq(lotteryCoupons.lotteryId, now!.id), eq(lotteryCoupons.playerId, modern.id)))
  const prizes = await modernDb.select().from(lotteryPrizes)
  const [last] = await modernDb.select().from(lotteries).orderBy(lotteries.id).limit(1)
  return {
    legacy: {
      losy: old!.mine!,
      'cena losu': old!.ticket_price!,
      'do losowania': old!.duration!,
      kumulacja: old!.accumulation!,
      'ostatnia pula': old!.lastsum!,
      'najwyższa wygrana': old!.highestsum!,
    },
    modern: {
      losy: mine.length,
      'cena losu': now!.ticketPrice,
      'do losowania': now!.resetsLeft,
      kumulacja: now!.carriedOver,
      'ostatnia pula': last!.pool ?? 0,
      'najwyższa wygrana': Math.max(0, ...prizes.filter(({ claimed }) => claimed).map(({ gold }) => gold)),
    },
  }
}
for (const [label, amount, mine, player, refused] of [
  ['trzy losy', 3, 0, { gold: 1500 }, false],
  ['losy do limitu', 2, 3, { gold: 1500 }, false],
  ['ponad limit', 3, 3, { gold: 1500 }, true],
  ['bez złota', 3, 0, { gold: 1499 }, true],
  ['martwy gracz', 1, 0, { hp: 0 }, true],
] as const) {
  scenario({
    name: `loteria: ${label}`,
    state: { player },
    serial: true,
    before: (pair) => openRound(pair, { mine }),
    legacy: (hero) => hero.open('games.php?game=lottery&step=buy', { coupons: amount }),
    modern: (hero) => hero.act('casino.lottery.buy', { amount }),
    extra: roundState,
    refused,
  })
}
for (const [label, round, trials] of [
  ['losowanie', { resetsLeft: 1, carriedOver: 1000, mine: 4, theirs: 6 }, 150],
  ['losowanie z czterema losami', { resetsLeft: 1, mine: 4 }, 60],
  ['za mało losów odsuwa losowanie', { resetsLeft: 1, mine: 3 }, 1],
  ['zwykły reset przybliża losowanie', { resetsLeft: 20, mine: 3 }, 1],
] as const satisfies readonly (readonly [string, Round, number])[]) {
  scenario({
    name: `loteria: ${label}`,
    state: {},
    trials,
    serial: true,
    before: async (pair) => {
      await withPartner({})(pair)
      await openRound(pair, round)
    },
    legacy: () => legacyReset('small'),
    modern: () => modernReset('small'),
    extra: async (pair) => {
      const partner = await partnerState(pair)
      const lottery = await roundState(pair)
      return {
        legacy: { ...partner.legacy, ...lottery.legacy },
        modern: { ...partner.modern, ...lottery.modern },
      }
    },
  })
}
