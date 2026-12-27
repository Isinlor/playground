import type { ModuleHooks } from '../core/hooks.ts'
import { hooks as account } from './account/hooks.ts'
import { hooks as admin } from './admin/hooks.ts'
import { hooks as auth } from './auth/hooks.ts'
import { hooks as bank } from './bank/hooks.ts'
import { hooks as casino } from './casino/hooks.ts'
import { hooks as changes } from './changes/hooks.ts'
import { hooks as chapel } from './chapel/hooks.ts'
import { hooks as character } from './character/hooks.ts'
import { hooks as chat } from './chat/hooks.ts'
import { hooks as chronicles } from './chronicles/hooks.ts'
import { hooks as city } from './city/hooks.ts'
import { hooks as combat } from './combat/hooks.ts'
import { hooks as cores } from './cores/hooks.ts'
import { hooks as court } from './court/hooks.ts'
import { hooks as crafting } from './crafting/hooks.ts'
import { hooks as equipment } from './equipment/hooks.ts'
import { hooks as events } from './events/hooks.ts'
import { hooks as exploration } from './exploration/hooks.ts'
import { hooks as gathering } from './gathering/hooks.ts'
import { hooks as houses } from './houses/hooks.ts'
import { hooks as jail } from './jail/hooks.ts'
import { hooks as library } from './library/hooks.ts'
import { hooks as log } from './log/hooks.ts'
import { hooks as magic } from './magic/hooks.ts'
import { hooks as mail } from './mail/hooks.ts'
import { hooks as market } from './market/hooks.ts'
import { hooks as news } from './news/hooks.ts'
import { hooks as newspaper } from './newspaper/hooks.ts'
import { hooks as notes } from './notes/hooks.ts'
import { hooks as outposts } from './outposts/hooks.ts'
import { hooks as pages } from './pages/hooks.ts'
import { hooks as players } from './players/hooks.ts'
import { hooks as polls } from './polls/hooks.ts'
import { hooks as portal } from './portal/hooks.ts'
import { hooks as quests } from './quests/hooks.ts'
import { hooks as rogue } from './rogue/hooks.ts'
import { hooks as shell } from './shell/hooks.ts'
import { hooks as temple } from './temple/hooks.ts'
import { hooks as tribes } from './tribes/hooks.ts'
import { hooks as warehouse } from './warehouse/hooks.ts'

/** Kolejność ma znaczenie tylko dla `events`: losowanie zdarzeń zamyka każdy reset. */
export const moduleHooks: ModuleHooks[] = [
  shell,
  city,
  auth,
  character,
  account,
  players,
  bank,
  combat,
  magic,
  equipment,
  crafting,
  gathering,
  houses,
  warehouse,
  market,
  exploration,
  portal,
  quests,
  tribes,
  outposts,
  cores,
  casino,
  rogue,
  jail,
  mail,
  log,
  chat,
  notes,
  news,
  newspaper,
  library,
  polls,
  court,
  chronicles,
  changes,
  chapel,
  temple,
  pages,
  admin,
  events,
]
