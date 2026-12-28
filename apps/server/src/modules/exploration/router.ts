import { router } from '../../core/trpc.ts'
import { bridgeRouter, expeditionRouter, meetingRouter } from './routers/expedition.ts'
import { placeRouter } from './routers/place.ts'
import { stableRouter } from './routers/stable.ts'
import { sewersRouter, shaftRouter } from './routers/underground.ts'

export const explorationRouter = router({
  place: placeRouter,
  expedition: expeditionRouter,
  meeting: meetingRouter,
  bridge: bridgeRouter,
  sewers: sewersRouter,
  shaft: shaftRouter,
  stable: stableRouter,
})
