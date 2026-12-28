import type { FastifyInstance } from 'fastify'
import { avatarRoutes } from './account/avatar.ts'
import { signatureRoutes } from './account/signature.ts'
import { roleIconRoutes } from './admin/role-icons.ts'
import { oauthRoutes } from './auth/oauth.ts'
import { rssRoutes } from './pages/rss.ts'
import { tribeLogoRoute } from './tribes/http.ts'

/** Zwykłe trasy HTTP (przekierowania OAuth, RSS, wgrywanie plików), które nie pasują do tRPC. */
export async function httpRoutes(app: FastifyInstance): Promise<void> {
  await app.register(oauthRoutes)
  await app.register(avatarRoutes)
  await app.register(signatureRoutes)
  await app.register(roleIconRoutes)
  await app.register(rssRoutes)
  await app.register(tribeLogoRoute)
}
