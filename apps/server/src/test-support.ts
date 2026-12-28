import type { FastifyInstance } from 'fastify'
import { recordedCalls } from './core/coverage.ts'
import { testOutbox } from './core/mailer.ts'
import { forceRolls, pendingRolls } from './core/rng.ts'
import { defineQuest } from './modules/quests/dsl.ts'
import { QUESTS } from './modules/quests/registry.ts'
import { appRouter } from './router.ts'

/** Punkty wejścia dla testów E2E; rejestrowane tylko przy TEST_SUPPORT=true. */
export async function testSupport(app: FastifyInstance): Promise<void> {
  QUESTS.trial = trialQuest
  app.post<{ Body: { playerId: number; values: number[] } }>('/rolls', async ({ body }) => {
    forceRolls(`player:${body.playerId}`, body.values)
    return { ok: true }
  })
  app.get<{ Params: { id: string } }>('/rolls/:id', async ({ params }) => pendingRolls(`player:${params.id}`))
  app.get<{ Querystring: { to: string } }>('/outbox', async ({ query }) =>
    testOutbox.filter((mail) => mail.to === query.to),
  )
  app.get('/coverage', async () => ({
    procedures: Object.entries(appRouter._def.procedures).map(
      ([path, procedure]) => `${(procedure as { _def: { type: string } })._def.type}:${path}`,
    ),
    calls: recordedCalls(),
  }))
  await app.register(fakeOAuth, { prefix: '/oauth' })
}

/** Udawany dostawca OAuth: strona zgody pozwala testowi wpisać dowolną tożsamość. */
async function fakeOAuth(app: FastifyInstance): Promise<void> {
  app.addContentTypeParser(
    'application/x-www-form-urlencoded',
    { parseAs: 'string' },
    (_request, body, done) => done(null, Object.fromEntries(new URLSearchParams(body as string))),
  )
  app.get<{ Querystring: { redirect_uri: string; state: string } }>(
    '/:provider/authorize',
    async ({ query }, reply) => {
      reply.header('content-security-policy', '')
      return reply.type('text/html; charset=utf-8').send(`<!doctype html><title>Zgoda</title>
        <form action="approve">
          <input type="hidden" name="redirect_uri" value="${encodeURI(query.redirect_uri)}">
          <input type="hidden" name="state" value="${encodeURI(query.state)}">
          <label>Identyfikator <input name="id"></label>
          <label>E-mail <input name="email"></label>
          <button>Zezwól</button>
        </form>`)
    },
  )
  app.get<{ Querystring: { redirect_uri: string; state: string; id: string; email: string } }>(
    '/:provider/approve',
    async ({ query }, reply) => {
      const code = Buffer.from(JSON.stringify({ id: query.id, email: query.email || undefined })).toString(
        'base64url',
      )
      return reply.redirect(`${query.redirect_uri}?code=${code}&state=${query.state}`)
    },
  )
  app.post<{ Body: { code: string } }>('/:provider/token', async ({ body }) => ({ access_token: body.code }))
  app.get('/:provider/userinfo', async ({ headers }) =>
    JSON.parse(Buffer.from((headers.authorization ?? '').replace('Bearer ', ''), 'base64url').toString()),
  )
}

/** Żadna przygoda nie używa dziś zagadek ani walk, więc sprawdza je ta: otwiera się tylko w testach. */
const trialQuest = defineQuest({
  title: 'Dziadek z Mostu',
  defaults: { enabled: false, place: 'anywhere', chance: 0, day: null },
  start: 'riddle',
  nodes: {
    riddle: {
      type: 'riddle',
      text: 'Cegła waży dwa kilo i pół cegły. Ile kilo waży cegła?',
      answer: 'cztery',
      pass: 'weasel',
      fail: 'thrownOff',
    },
    thrownOff: { type: 'end', text: 'Dziadek spycha Cię z mostu.', goto: 'city' },
    weasel: {
      type: 'fight',
      text: 'Za mostem czeka łasica.',
      monsters: [1, 1],
      victory: 'won',
      defeat: 'lost',
      draw: 'lost',
      escape: 'fled',
    },
    won: { type: 'end', text: 'Droga wolna.', effects: { exp: 1000, mana: 1 }, goto: 'city' },
    lost: { type: 'end', text: 'Łasica była silniejsza.', goto: 'hospital' },
    fled: { type: 'end', text: 'Uciekasz przed łasicą.', goto: 'city' },
  },
})
