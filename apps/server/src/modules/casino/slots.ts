import { formatDecimal, formatNumber } from '@orodlin/shared'
import { z } from 'zod'
import { rng } from '../../core/rng.ts'
import { bumpSetting, getSetting } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { bestWins, lockBank, openLottery, recordWin } from './service.ts'

/** Kaucja: cena rzutu jako część ceny losu na loterię i dostępna część puli nagród. */
const TICKETS = {
  cheap: { price: 0.1, share: 0.25 },
  regular: { price: 0.3, share: 0.6 },
  expensive: { price: 0.5, share: 1 },
}
const TICKET_KINDS = ['cheap', 'regular', 'expensive'] as const
type TicketKind = (typeof TICKET_KINDS)[number]

/** Symbole na kulkach: najwyższy wynik rzutu 1-40, który daje symbol, i jego część puli za trzy takie same. */
const SYMBOLS = [
  { symbol: 'king', upTo: 1, prize: 0.8 },
  { symbol: 'judge', upTo: 3, prize: 0.5 },
  { symbol: 'marshal', upTo: 6, prize: 0.3 },
  { symbol: 'prince', upTo: 12, prize: 0.15 },
  { symbol: 'technician', upTo: 20, prize: 0.08 },
  { symbol: 'deputy', upTo: 27, prize: 0.04 },
  { symbol: 'lawyer', upTo: 40, prize: 0.01 },
] as const
const ROLL_MAX = 40
const REELS = 3

const spinReel = () => {
  const roll = rng.int(1, ROLL_MAX)
  return SYMBOLS.find((entry) => roll <= entry.upTo)!
}
const energyFor = (level: number): number => level / 100 + 0.05

async function ticketPrices(tx: Executor): Promise<Record<TicketKind, number>> {
  const [lottery] = await openLottery(tx)
  const price = (kind: TicketKind) => Math.ceil(lottery!.ticketPrice * TICKETS[kind].price)
  return { cheap: price('cheap'), regular: price('regular'), expensive: price('expensive') }
}

const GAME_HOUSES = ['altara', 'ardulith'] as const

export const slotsRouter = router({
  overview: page.meta({ at: GAME_HOUSES, alive: true }).query(async ({ ctx }) => ({
    jackpot: await getSetting(ctx.db, 'slotJackpot'),
    prices: await ticketPrices(ctx.db),
    energy: energyFor(ctx.me.level),
    best: await bestWins(ctx.db, 'slots'),
  })),

  spin: action
    .meta({ at: GAME_HOUSES, alive: true })
    .input(z.object({ ticket: z.enum(TICKET_KINDS, 'Nie wybrałeś kaucji!') }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const energy = energyFor(actor.row.level)
      await actor.spendEnergy(energy, 'Nie masz wystarczającej ilości energii!')
      const price = (await ticketPrices(tx))[input.ticket]
      await actor.pay(price, 'Nie masz wystarczającej ilości złota!')
      await lockBank(tx, 'slotJackpot')
      const jackpot = await getSetting(tx, 'slotJackpot')
      const reels = Array.from({ length: REELS }, spinReel)
      const [first] = reels
      const matched = reels.every((reel) => reel === first)
      const reward = matched ? Math.ceil(jackpot * first!.prize * TICKETS[input.ticket].share) : 0
      await bumpSetting(tx, 'slotJackpot', price - reward)
      if (reward) await actor.earn(reward)
      const record = reward > 0 && (await recordWin(tx, 'slots', actor.id, reward))
      const summary = [
        reward ? `Wygrałeś ${formatNumber(reward)} sztuk złota!` : 'Tym razem nic nie wygrałeś.',
        record ? 'Gratulacje! Twoja wygrana należy do najwyższych w tej erze!' : '',
        `Zużyłeś ${formatDecimal(energy)} energii.`,
      ]
      return done(summary.filter(Boolean).join(' '), {
        tone: reward ? 'success' : 'info',
        reels: reels.map((reel) => reel.symbol),
        reward,
      })
    }),
})
