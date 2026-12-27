import { formatNumber, rules } from '@orodlin/shared'
import { eq, sql, sum } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { bumpSetting, getSetting } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { dealCard, instantOutcome, playDealer, pointsOf, type Table } from './cards.ts'
import { type BlackjackGame, blackjackGames, blackjackStats } from './schema.ts'
import { bestWins, lockBank, recordWin } from './service.ts'

const MIN_STAKE_PER_LEVEL = 1000
/** Premia za 21 punktów: połowa stawki, o ile krupier ma z czego dopłacić. */
const TWENTY_ONE_BONUS = 0.5

const table = page.meta({ at: 'town3', alive: true })
const play = action.meta({ at: 'town3', alive: true })

const COUNTERS = {
  played: blackjackStats.played,
  won: blackjackStats.won,
  lost: blackjackStats.lost,
  goldWon: blackjackStats.goldWon,
  goldLost: blackjackStats.goldLost,
}
type Counters = Record<keyof typeof COUNTERS, number>
const NO_GAMES: Counters = { played: 0, won: 0, lost: 0, goldWon: 0, goldLost: 0 }

async function landStats(tx: Executor): Promise<Counters> {
  const total = (column: (typeof COUNTERS)[keyof Counters]) => sum(column).mapWith(Number)
  const [row] = await tx
    .select({
      played: total(COUNTERS.played),
      won: total(COUNTERS.won),
      lost: total(COUNTERS.lost),
      goldWon: total(COUNTERS.goldWon),
      goldLost: total(COUNTERS.goldLost),
    })
    .from(blackjackStats)
  const counters = Object.entries(row!).map(([key, value]) => [key, value ?? 0])
  return Object.fromEntries(counters) as Counters
}

async function count(actor: Actor, by: Partial<Counters>): Promise<void> {
  const increments = Object.entries(by).map(([key, value]) => [
    key,
    sql`${COUNTERS[key as keyof Counters]} + ${value}`,
  ])
  await actor.tx
    .insert(blackjackStats)
    .values({ playerId: actor.id, ...by })
    .onConflictDoUpdate({ target: blackjackStats.playerId, set: Object.fromEntries(increments) })
}

/**
 * Rozdanie takie, jakie widzi gracz. Dopóki gra trwa, pierwsza karta krupiera jest
 * zakryta (null), a jego punkty liczą się bez niej.
 */
function visibleGame(game: BlackjackGame) {
  const { stake, outcome, playerCards, dealerCards } = game
  const hidden = outcome === 'playing' ? dealerCards.slice(0, 1) : []
  const shown = dealerCards.slice(hidden.length)
  return {
    stake,
    outcome,
    playerCards,
    playerPoints: pointsOf(playerCards),
    dealerCards: [...hidden.map(() => null), ...shown],
    dealerPoints: pointsOf(shown),
  }
}

async function currentGame(actor: Actor): Promise<BlackjackGame> {
  const [game] = await actor.tx.select().from(blackjackGames).where(eq(blackjackGames.playerId, actor.id))
  if (game?.outcome !== 'playing') fail('Nie grasz teraz z Drewutem. Najpierw postaw złoto.')
  return game
}
const updateGame = (actor: Actor, patch: Partial<BlackjackGame>) =>
  actor.tx.update(blackjackGames).set(patch).where(eq(blackjackGames.playerId, actor.id))

async function win(actor: Actor, stake: number, bonus: number) {
  const payout = stake * 2 + bonus
  await updateGame(actor, { outcome: 'won' })
  await actor.earn(payout)
  await count(actor, { won: 1, goldWon: stake + bonus })
  await recordWin(actor.tx, 'blackjack', actor.id, stake + bonus)
  return done(`Wygrałeś ${formatNumber(payout)} sztuk złota! Pirat przeklął pod nosem i przekazał Ci złoto.`)
}
async function lose(actor: Actor, stake: number) {
  await updateGame(actor, { outcome: 'lost' })
  // Do kasy krupiera wraca jego własna stawka i stawka gracza.
  await bumpSetting(actor.tx, 'blackjackBank', stake * 2)
  await count(actor, { lost: 1, goldLost: stake })
  return done(
    `Przegrałeś ${formatNumber(stake)} sztuk złota. Na twarzy Drewuta pojawia się szeroki uśmiech.`,
    { tone: 'danger' as const },
  )
}

/** Kładzie karty na stole i sprawdza, czy to już koniec rozdania. */
async function settleDraw(actor: Actor, stake: number, cards: Table) {
  await updateGame(actor, cards)
  const outcome = instantOutcome(cards)
  if (outcome === 'lost') return lose(actor, stake)
  if (outcome === null) return null
  const bonus = Math.floor(stake * TWENTY_ONE_BONUS)
  const affordable = (await getSetting(actor.tx, 'blackjackBank')) >= bonus
  if (affordable) await bumpSetting(actor.tx, 'blackjackBank', -bonus)
  return win(actor, stake, affordable ? bonus : 0)
}
async function settleStand(actor: Actor, stake: number, cards: Table) {
  const { won, ...final } = playDealer(cards)
  await updateGame(actor, final)
  return won ? win(actor, stake, 0) : lose(actor, stake)
}

export const blackjackRouter = router({
  overview: table.query(async ({ ctx }) => {
    const { me, db } = ctx
    const [game] = await db.select().from(blackjackGames).where(eq(blackjackGames.playerId, me.id))
    const [stats] = await db.select(COUNTERS).from(blackjackStats).where(eq(blackjackStats.playerId, me.id))
    return {
      game: game ? visibleGame(game) : null,
      minStake: me.level * MIN_STAKE_PER_LEVEL,
      maxStake: await getSetting(db, 'blackjackBank'),
      gold: me.gold,
      stats: stats ?? NO_GAMES,
      landStats: await landStats(db),
      best: await bestWins(db, 'blackjack'),
    }
  }),

  start: play.input(z.object({ stake: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const { stake } = input
    const [last] = await tx.select().from(blackjackGames).where(eq(blackjackGames.playerId, actor.id))
    if (last?.outcome === 'playing') fail('Najpierw dokończ trwające rozdanie.')
    await lockBank(tx, 'blackjackBank')
    const bank = await getSetting(tx, 'blackjackBank')
    if (bank <= 0) fail('Rekinowy Drewut nie ma obecnie pieniędzy. Przyjdź później.')
    if (actor.row.gold < stake) fail('Nie masz przy sobie wystarczającej ilości pieniędzy.')
    if (stake < actor.row.level * MIN_STAKE_PER_LEVEL) fail('Musisz postawić więcej pieniędzy!')
    if (stake > bank) fail('Postawiłeś za dużo złota. Rekinowy Drewut nie ma tyle pieniędzy.')
    await actor.pay(stake)
    await bumpSetting(tx, 'blackjackBank', -stake)
    const fresh = {
      stake,
      playerCards: [],
      dealerCards: [],
      outcome: 'playing' as const,
      startedAt: new Date(),
    }
    await tx
      .insert(blackjackGames)
      .values({ playerId: actor.id, ...fresh })
      .onConflictDoUpdate({ target: blackjackGames.playerId, set: fresh })
    await count(actor, { played: 1 })
    return done(`Postawiłeś ${formatNumber(stake)} sztuk złota.`, { tone: 'info' })
  }),

  draw: play.mutation(async ({ ctx }) => {
    const { actor } = ctx
    const game = await currentGame(actor)
    await lockBank(ctx.tx, 'blackjackBank')
    return (await settleDraw(actor, game.stake, dealCard(game))) ?? done('Dobrałeś kartę.', { tone: 'info' })
  }),

  /** Podbicie: druga taka sama stawka od obu stron, jedna karta i koniec dobierania. */
  double: play.mutation(async ({ ctx }) => {
    const { actor, tx } = ctx
    const game = await currentGame(actor)
    if (!game.playerCards.length) fail('Najpierw dobierz kartę.')
    await lockBank(tx, 'blackjackBank')
    await actor.pay(game.stake, 'Nie masz tyle złota przy sobie!')
    if ((await getSetting(tx, 'blackjackBank')) < game.stake) {
      fail('Rekinowy Drewut nie ma tyle pieniędzy, by podbić razem z Tobą.')
    }
    await bumpSetting(tx, 'blackjackBank', -game.stake)
    const stake = game.stake * 2
    await updateGame(actor, { stake })
    const cards = dealCard(game)
    return (await settleDraw(actor, stake, cards)) ?? settleStand(actor, stake, cards)
  }),

  stand: play.mutation(async ({ ctx }) => {
    const game = await currentGame(ctx.actor)
    if (!game.playerCards.length) fail('Najpierw dobierz kartę.')
    await lockBank(ctx.tx, 'blackjackBank')
    return settleStand(ctx.actor, game.stake, game)
  }),

  /** Odejście od stołu w trakcie rozdania to przegrana stawka. */
  abandon: play.mutation(async ({ ctx }) => {
    const game = await currentGame(ctx.actor)
    await lockBank(ctx.tx, 'blackjackBank')
    return lose(ctx.actor, game.stake)
  }),
})
