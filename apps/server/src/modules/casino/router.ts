import { router } from '../../core/trpc.ts'
import { blackjackRouter } from './blackjack.ts'
import { lotteryRouter } from './lottery.ts'
import { slotsRouter } from './slots.ts'

/** Hazard: oczko w kasynie Pirackiej Przystani oraz automaty i loteria w szulerniach obu miast. */
export const casinoRouter = router({
  blackjack: blackjackRouter,
  slots: slotsRouter,
  lottery: lotteryRouter,
})
