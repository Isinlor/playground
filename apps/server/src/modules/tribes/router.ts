import { mergeRouters, router } from '../../core/trpc.ts'
import { armoryRouter, drugstoreRouter } from './armory.ts'
import { astralRouter } from './astral.ts'
import { barracksRouter, storageRouter } from './barracks.ts'
import { directoryRouter } from './directory.ts'
import { forumRouter } from './forum.ts'
import { headquartersRouter } from './headquarters.ts'
import { mailingRouter, profileRouter, ranksRouter } from './management.ts'
import { homeRouter, membersRouter } from './members.ts'
import { herbariumRouter, treasuryRouter, warehouseRouter } from './stores.ts'
import { tavernRouter } from './tavern.ts'
import { tribeTempleRouter } from './temple.ts'
import { workshopRouter } from './workshop.ts'

export const tribesRouter = mergeRouters(
  directoryRouter,
  homeRouter,
  router({
    members: membersRouter,
    ranks: ranksRouter,
    profile: profileRouter,
    mailing: mailingRouter,
    workshop: workshopRouter,
    treasury: treasuryRouter,
    warehouse: warehouseRouter,
    herbarium: herbariumRouter,
    armory: armoryRouter,
    drugstore: drugstoreRouter,
    astral: astralRouter,
    temple: tribeTempleRouter,
    storage: storageRouter,
    barracks: barracksRouter,
    headquarters: headquartersRouter,
    tavern: tavernRouter,
    forum: forumRouter,
  }),
)
