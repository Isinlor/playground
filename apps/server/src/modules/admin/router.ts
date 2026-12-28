import { mergeRouters, router } from '../../core/trpc.ts'
import { accountsRouter } from './accounts.ts'
import { catalogueRouter } from './catalogue.ts'
import { disciplineRouter } from './discipline.ts'
import { investigationRouter } from './investigation.ts'
import { officesRouter } from './offices.ts'
import { profilesRouter } from './profiles.ts'
import { rolesRouter } from './roles.ts'
import { worldRouter } from './world.ts'

/** Narzędzia władz, pogrupowane według spraw. Z jednego narzędzia może korzystać kilka paneli. */
export const adminRouter = mergeRouters(
  officesRouter,
  router({
    accounts: accountsRouter,
    catalogue: catalogueRouter,
    discipline: disciplineRouter,
    investigation: investigationRouter,
    profiles: profilesRouter,
    roles: rolesRouter,
    world: worldRouter,
  }),
)
