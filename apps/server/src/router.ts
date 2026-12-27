import { router } from './core/trpc.ts'
import { accountRouter } from './modules/account/router.ts'
import { adminRouter } from './modules/admin/router.ts'
import { authRouter } from './modules/auth/router.ts'
import { bankRouter } from './modules/bank/router.ts'
import { casinoRouter } from './modules/casino/router.ts'
import { changesRouter } from './modules/changes/router.ts'
import { chapelRouter } from './modules/chapel/router.ts'
import { characterRouter } from './modules/character/router.ts'
import { chatRouter } from './modules/chat/router.ts'
import { chroniclesRouter } from './modules/chronicles/router.ts'
import { cityRouter } from './modules/city/router.ts'
import { combatRouter } from './modules/combat/router.ts'
import { coresRouter } from './modules/cores/router.ts'
import { courtRouter } from './modules/court/router.ts'
import { craftingRouter } from './modules/crafting/router.ts'
import { equipmentRouter } from './modules/equipment/router.ts'
import { eventsRouter } from './modules/events/router.ts'
import { explorationRouter } from './modules/exploration/router.ts'
import { gatheringRouter } from './modules/gathering/router.ts'
import { housesRouter } from './modules/houses/router.ts'
import { jailRouter } from './modules/jail/router.ts'
import { libraryRouter } from './modules/library/router.ts'
import { logRouter } from './modules/log/router.ts'
import { magicRouter } from './modules/magic/router.ts'
import { mailRouter } from './modules/mail/router.ts'
import { marketRouter } from './modules/market/router.ts'
import { newsRouter } from './modules/news/router.ts'
import { newspaperRouter } from './modules/newspaper/router.ts'
import { notesRouter } from './modules/notes/router.ts'
import { outpostsRouter } from './modules/outposts/router.ts'
import { pagesRouter } from './modules/pages/router.ts'
import { playersRouter } from './modules/players/router.ts'
import { pollsRouter } from './modules/polls/router.ts'
import { portalRouter } from './modules/portal/router.ts'
import { questsRouter } from './modules/quests/router.ts'
import { rogueRouter } from './modules/rogue/router.ts'
import { shellRouter } from './modules/shell/router.ts'
import { templeRouter } from './modules/temple/router.ts'
import { tribesRouter } from './modules/tribes/router.ts'
import { warehouseRouter } from './modules/warehouse/router.ts'

export const appRouter = router({
  shell: shellRouter,
  city: cityRouter,
  auth: authRouter,
  character: characterRouter,
  account: accountRouter,
  players: playersRouter,
  bank: bankRouter,
  combat: combatRouter,
  magic: magicRouter,
  equipment: equipmentRouter,
  crafting: craftingRouter,
  gathering: gatheringRouter,
  houses: housesRouter,
  warehouse: warehouseRouter,
  market: marketRouter,
  exploration: explorationRouter,
  portal: portalRouter,
  quests: questsRouter,
  events: eventsRouter,
  tribes: tribesRouter,
  outposts: outpostsRouter,
  cores: coresRouter,
  casino: casinoRouter,
  rogue: rogueRouter,
  jail: jailRouter,
  mail: mailRouter,
  log: logRouter,
  chat: chatRouter,
  notes: notesRouter,
  news: newsRouter,
  newspaper: newspaperRouter,
  library: libraryRouter,
  polls: pollsRouter,
  court: courtRouter,
  chronicles: chroniclesRouter,
  changes: changesRouter,
  chapel: chapelRouter,
  temple: templeRouter,
  pages: pagesRouter,
  admin: adminRouter,
})
export type AppRouter = typeof appRouter
