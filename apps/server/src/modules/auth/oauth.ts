import { createHash, randomBytes } from 'node:crypto'
import { eq } from 'drizzle-orm'
import type { FastifyInstance, FastifyRequest } from 'fastify'
import { GameError } from '../../core/errors.ts'
import { players } from '../../core/schema.ts'
import { playerFromRequest } from '../../core/session.ts'
import { db } from '../../db/client.ts'
import { env } from '../../env.ts'
import { enterGame } from './service.ts'
import { issueToken } from './tokens.ts'

export const PROVIDERS = ['google', 'facebook'] as const
export type Provider = (typeof PROVIDERS)[number]
export const PROVIDER_COLUMN = { google: 'googleId', facebook: 'facebookId' } as const
export const PROVIDER_LABEL: Record<Provider, string> = { google: 'Google', facebook: 'Facebook' }

interface ProviderConfig {
  clientId: string
  clientSecret: string
  authorize: string
  token: string
  userInfo: string
  scope: string
}

const ENDPOINTS = {
  google: {
    authorize: 'https://accounts.google.com/o/oauth2/v2/auth',
    token: 'https://oauth2.googleapis.com/token',
    userInfo: 'https://openidconnect.googleapis.com/v1/userinfo',
    scope: 'openid email',
  },
  facebook: {
    authorize: 'https://www.facebook.com/v23.0/dialog/oauth',
    token: 'https://graph.facebook.com/v23.0/oauth/access_token',
    userInfo: 'https://graph.facebook.com/me?fields=id,email',
    scope: 'email',
  },
}

function configOf(provider: Provider): ProviderConfig | null {
  const [clientId, clientSecret] =
    provider === 'google'
      ? [env.GOOGLE_CLIENT_ID, env.GOOGLE_CLIENT_SECRET]
      : [env.FACEBOOK_CLIENT_ID, env.FACEBOOK_CLIENT_SECRET]
  if (!clientId || !clientSecret) return null
  const base = env.OAUTH_BASE_URL
  const endpoints = base
    ? {
        authorize: `${base}/${provider}/authorize`,
        token: `${base}/${provider}/token`,
        userInfo: `${base}/${provider}/userinfo`,
        scope: ENDPOINTS[provider].scope,
      }
    : ENDPOINTS[provider]
  return { clientId, clientSecret, ...endpoints }
}
export const configuredProviders = (): Provider[] => PROVIDERS.filter((p) => configOf(p) !== null)

const STATE_COOKIE = 'orodlin_oauth'
const redirectUri = (provider: Provider) => `${env.PUBLIC_URL}/api/oauth/${provider}/callback`
const isProvider = (value: string): value is Provider => (PROVIDERS as readonly string[]).includes(value)

/** Wymienia kod autoryzacji na tożsamość gracza u dostawcy. */
async function fetchIdentity(provider: Provider, config: ProviderConfig, code: string, verifier: string) {
  const tokenResponse = await fetch(config.token, {
    method: 'POST',
    headers: { accept: 'application/json' },
    body: new URLSearchParams({
      grant_type: 'authorization_code',
      code,
      client_id: config.clientId,
      client_secret: config.clientSecret,
      redirect_uri: redirectUri(provider),
      code_verifier: verifier,
    }),
  })
  if (!tokenResponse.ok) throw new Error(`OAuth ${provider}: token ${tokenResponse.status}`)
  const { access_token } = (await tokenResponse.json()) as { access_token: string }
  const infoResponse = await fetch(config.userInfo, { headers: { authorization: `Bearer ${access_token}` } })
  if (!infoResponse.ok) throw new Error(`OAuth ${provider}: userinfo ${infoResponse.status}`)
  const info = (await infoResponse.json()) as {
    sub?: string
    id?: string
    email?: string
    email_verified?: boolean
  }
  const id = info.sub ?? info.id
  if (!id) throw new Error(`OAuth ${provider}: brak identyfikatora`)
  return { id, email: info.email_verified === false ? undefined : info.email }
}

/** Dokąd skierować przeglądarkę po powrocie od dostawcy. */
async function finish(
  request: FastifyRequest,
  reply: Parameters<typeof enterGame>[3],
  provider: Provider,
  identity: { id: string; email?: string | undefined },
): Promise<string> {
  const column = PROVIDER_COLUMN[provider]
  const [owner] = await db.select().from(players).where(eq(players[column], identity.id))
  const current = await playerFromRequest(request)
  if (current) {
    if (owner && owner.id !== current.id) return '/konto/polaczone?blad=zajete'
    await db
      .update(players)
      .set({ [column]: identity.id })
      .where(eq(players.id, current.id))
    return `/konto/polaczone?polaczono=${provider}`
  }
  if (owner) {
    await db.transaction((tx) => enterGame(tx, owner, request, reply))
    return '/miasto'
  }
  if (!identity.email) return '/logowanie?blad=brak-emaila'
  const token = await issueToken(db, 'oauth', {
    data: { provider, providerId: identity.id, email: identity.email },
    hours: 1,
  })
  return `/rejestracja/spolecznosciowa?token=${token}`
}

export async function oauthRoutes(app: FastifyInstance): Promise<void> {
  app.get<{ Params: { provider: string } }>('/api/oauth/:provider/start', async (request, reply) => {
    const { provider } = request.params
    const config = isProvider(provider) ? configOf(provider) : null
    if (!isProvider(provider) || !config) return reply.redirect('/logowanie?blad=dostawca')
    const state = randomBytes(16).toString('base64url')
    const verifier = randomBytes(32).toString('base64url')
    reply.setCookie(STATE_COOKIE, `${state}.${verifier}`, {
      path: '/api/oauth',
      httpOnly: true,
      sameSite: 'lax',
      secure: env.PUBLIC_URL.startsWith('https:'),
      maxAge: 600,
    })
    const url = new URL(config.authorize)
    url.search = new URLSearchParams({
      response_type: 'code',
      client_id: config.clientId,
      redirect_uri: redirectUri(provider),
      scope: config.scope,
      state,
      code_challenge: createHash('sha256').update(verifier).digest('base64url'),
      code_challenge_method: 'S256',
    }).toString()
    return reply.redirect(url.toString())
  })

  app.get<{ Params: { provider: string }; Querystring: { code?: string; state?: string } }>(
    '/api/oauth/:provider/callback',
    async (request, reply) => {
      const { provider } = request.params
      const { code, state } = request.query
      const [expected, verifier] = (request.cookies[STATE_COOKIE] ?? '').split('.')
      reply.clearCookie(STATE_COOKIE, { path: '/api/oauth' })
      const config = isProvider(provider) ? configOf(provider) : null
      if (!isProvider(provider) || !config || !code || !verifier || !state || state !== expected) {
        return reply.redirect('/logowanie?blad=anulowano')
      }
      try {
        const identity = await fetchIdentity(provider, config, code, verifier)
        return reply.redirect(await finish(request, reply, provider, identity))
      } catch (error) {
        if (error instanceof GameError) {
          return reply.redirect(`/logowanie?komunikat=${encodeURIComponent(error.message)}`)
        }
        request.log.error(error)
        return reply.redirect('/logowanie?blad=dostawca')
      }
    },
  )
}
