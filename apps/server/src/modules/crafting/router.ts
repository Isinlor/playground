import { router } from '../../core/trpc.ts'
import { alchemyRouter } from './alchemy.ts'
import { jewellerRouter } from './jeweller.ts'
import { premiumRouter } from './premium.ts'
import { sawmillRouter } from './sawmill.ts'
import { smelterRouter } from './smelter.ts'
import { smithyRouter } from './smithy.ts'

export const craftingRouter = router({
  smithy: smithyRouter,
  sawmill: sawmillRouter,
  jeweller: jewellerRouter,
  alchemy: alchemyRouter,
  smelter: smelterRouter,
  premium: premiumRouter,
})
