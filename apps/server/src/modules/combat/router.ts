import { router } from '../../core/trpc.ts'
import { arenaRouter } from './routers/arena.ts'
import { astralPointsRouter } from './routers/astral-points.ts'
import { bestiaryRouter } from './routers/bestiary.ts'
import { fightRouter } from './routers/fight.ts'
import { fightLogsRouter } from './routers/fight-logs.ts'
import { hospitalRouter } from './routers/hospital.ts'
import { trainingRouter } from './routers/training.ts'

export const combatRouter = router({
  arena: arenaRouter,
  fight: fightRouter,
  hospital: hospitalRouter,
  training: trainingRouter,
  astralPoints: astralPointsRouter,
  bestiary: bestiaryRouter,
  fightLogs: fightLogsRouter,
})
