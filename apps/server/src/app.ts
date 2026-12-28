import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import cookie from '@fastify/cookie'
import helmet from '@fastify/helmet'
import multipart from '@fastify/multipart'
import staticFiles from '@fastify/static'
import { type FastifyTRPCPluginOptions, fastifyTRPCPlugin } from '@trpc/server/adapters/fastify'
import Fastify, { type FastifyReply } from 'fastify'
import { createContext } from './core/trpc.ts'
import { env } from './env.ts'
import { indexPage } from './modules/admin/meta-tags.ts'
import { httpRoutes } from './modules/http.ts'
import { type AppRouter, appRouter } from './router.ts'
import { testSupport } from './test-support.ts'

export async function buildApp() {
  const app = Fastify({
    logger: env.NODE_ENV === 'test' ? { level: 'error' } : true,
    trustProxy: env.TRUST_PROXY,
    routerOptions: { maxParamLength: 5000 },
  })
  await app.register(helmet, {
    contentSecurityPolicy: {
      directives: {
        'default-src': ["'self'"],
        // Awatary i obrazki w BBCode mogą pochodzić z dowolnego adresu https.
        'img-src': ["'self'", 'data:', 'https:'],
        'style-src': ["'self'", "'unsafe-inline'"],
        'script-src': [
          "'self'",
          ...(env.RECAPTCHA_SITE_KEY ? ['https://www.google.com', 'https://www.gstatic.com'] : []),
        ],
        'frame-src': env.RECAPTCHA_SITE_KEY ? ['https://www.google.com'] : ["'none'"],
        'upgrade-insecure-requests': env.PUBLIC_URL.startsWith('https:') ? [] : null,
      },
    },
    strictTransportSecurity: env.PUBLIC_URL.startsWith('https:'),
  })
  await app.register(cookie)
  await app.register(multipart, { limits: { fileSize: 512 * 1024, files: 1 } })

  // Żądania zmieniające stan muszą pochodzić z naszej strony (obrona przed CSRF obok SameSite=Lax).
  app.addHook('onRequest', async (request, reply) => {
    const { origin } = request.headers
    if (request.method === 'GET' || request.method === 'HEAD' || !origin) return
    const allowed = [new URL(env.PUBLIC_URL).host, request.headers.host]
    if (!URL.canParse(origin) || !allowed.includes(new URL(origin).host)) {
      await reply.code(403).send({ error: 'Niedozwolone źródło żądania' })
    }
  })

  await app.register(fastifyTRPCPlugin, {
    prefix: '/api/trpc',
    trpcOptions: {
      router: appRouter,
      createContext,
      onError({ error, path }) {
        if (error.code === 'INTERNAL_SERVER_ERROR') app.log.error({ err: error, path }, 'Błąd API')
        if (error.code === 'INTERNAL_SERVER_ERROR' && env.NODE_ENV === 'test') console.error(path, error)
      },
    } satisfies FastifyTRPCPluginOptions<AppRouter>['trpcOptions'],
  })
  app.get('/api/health', async () => ({ ok: true }))
  await app.register(httpRoutes)
  if (env.TEST_SUPPORT) await app.register(testSupport, { prefix: '/__test' })

  const uploads = resolve(env.UPLOAD_DIR)
  await app.register(staticFiles, {
    root: uploads,
    prefix: '/uploads/',
    decorateReply: false,
    setHeaders: (reply) => {
      reply.header(
        'content-security-policy',
        "default-src 'none'; img-src 'self'; style-src 'unsafe-inline'; sandbox",
      )
    },
  })

  const web = resolve(env.WEB_DIST ?? '../web/dist')
  if (existsSync(web)) {
    const sendIndex = async (reply: FastifyReply) => reply.type('text/html').send(await indexPage(web))
    app.get('/', (_request, reply) => sendIndex(reply))
    await app.register(staticFiles, { root: web, wildcard: false, index: false })
    app.setNotFoundHandler((request, reply) => {
      if (
        request.method === 'GET' &&
        !request.url.startsWith('/api/') &&
        !/\.\w+$/.test(request.url.split('?')[0]!)
      ) {
        return sendIndex(reply)
      }
      return reply.code(404).send({ error: 'Nie znaleziono' })
    })
  }
  return app
}
