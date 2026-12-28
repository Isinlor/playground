import { mergeRouters } from '../../core/trpc.ts'
import { censusRouter } from './census.ts'
import { fameRouter } from './fame.ts'
import { profileRouter } from './profile.ts'
import { statsRouter } from './stats.ts'

export const playersRouter = mergeRouters(profileRouter, statsRouter, censusRouter, fameRouter)
