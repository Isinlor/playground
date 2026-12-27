import { isTown, type Location, type Permission } from '@orodlin/shared'
import { initTRPC, TRPCError } from '@trpc/server'
import type { CreateFastifyContextOptions } from '@trpc/server/adapters/fastify'
import { eq } from 'drizzle-orm'
import { z } from 'zod'
import { db, type Executor, type Tx } from '../db/client.ts'
import { env } from '../env.ts'
import { Actor, lockPlayer, lockPlayers } from './actor.ts'
import { recordCall } from './coverage.ts'
import { GameError } from './errors.ts'
import { permissionsOf } from './permissions.ts'
import { withRngScope } from './rng.ts'
import { type Player, players } from './schema.ts'
import { playerFromRequest } from './session.ts'
import { getSettings } from './settings.ts'
import { getEncounter } from './world.ts'

/** Deklaratywne warunki, które muszą być spełnione, by wykonać akcję lub otworzyć stronę. */
export interface ProcedureMeta {
  /** Gdzie trzeba być: w dowolnym mieście albo w konkretnym miejscu. */
  at?: 'town' | Location | readonly Location[]
  /** Wymagane uprawnienie (wystarczy jedno z listy). */
  can?: Permission | readonly Permission[]
  /** Władze z tym uprawnieniem omijają warunek `at`. */
  staffAnywhere?: Permission
  /** Gracz musi być żywy. */
  alive?: boolean
  /** Akcja dostępna także podczas trwającego przebiegu tego rodzaju (`encounters.kind`); „*” = każdego. */
  during?: string | readonly string[]
  /** Dostępne zanim gracz dokończy tworzenie postaci. */
  incomplete?: boolean
  /**
   * Akcja wymierzona w innego gracza: nazwa pola wejścia z jego numerem. Obaj są wtedy blokowani
   * od razu i w stałej kolejności, więc dwie takie akcje naraz nie mogą się zakleszczyć.
   */
  locks?: string
}

export async function createContext({ req, res }: CreateFastifyContextOptions) {
  return { req, res, player: await playerFromRequest(req) }
}
export type Context = Awaited<ReturnType<typeof createContext>>

const t = initTRPC
  .context<Context>()
  .meta<ProcedureMeta>()
  .create({
    defaultMeta: {},
    sse: { ping: { enabled: true, intervalMs: 15_000 }, client: { reconnectAfterInactivityMs: 30_000 } },
    errorFormatter({ shape, error }) {
      const zod = error.cause instanceof z.ZodError ? error.cause : null
      const friendly = error instanceof GameError || zod !== null
      const message = zod
        ? (zod.issues[0]?.message ?? 'Nieprawidłowe dane.')
        : friendly || error.code === 'UNAUTHORIZED'
          ? shape.message
          : 'Coś poszło nie tak. Spróbuj ponownie za chwilę.'
      return {
        ...shape,
        message,
        data: {
          code: shape.data.code,
          path: shape.data.path,
          fields: zod ? z.flattenError(zod).fieldErrors : null,
        },
      }
    },
  })

export const router = t.router
export const mergeRouters = t.mergeRouters
export const createCallerFactory = t.createCallerFactory

const asList = <T>(value: T | readonly T[]): readonly T[] => (Array.isArray(value) ? value : [value as T])

async function checkGates(
  tx: Executor,
  player: Player,
  meta: ProcedureMeta,
  type: string,
): Promise<Set<Permission>> {
  const permissions = await permissionsOf(tx, player.id)
  const closed = await getSettings(tx, 'closedByTech', 'closedByAdmin')
  if (closed.closedByTech !== null && !permissions.has('techStuff')) {
    throw new GameError(`Gra jest zamknięta: ${closed.closedByTech}`, 'FORBIDDEN')
  }
  if (closed.closedByAdmin !== null && !permissions.has('adminStuff')) {
    throw new GameError(`Gra jest zamknięta: ${closed.closedByAdmin}`, 'FORBIDDEN')
  }
  if (player.frozenDays > 0) {
    throw new GameError(`Konto jest zamrożone jeszcze przez ${player.frozenDays} dni.`, 'FORBIDDEN')
  }
  if (meta.can && !asList(meta.can).some((p) => permissions.has(p))) {
    throw new GameError('Nie masz uprawnień, by tu wejść.', 'FORBIDDEN')
  }
  const complete = player.race && player.class && player.gender && player.homeland
  if (!meta.incomplete && !complete && !permissions.has('omitCharacterFinishing')) {
    throw new GameError('Najpierw dokończ tworzenie swojej postaci.', 'PRECONDITION_FAILED')
  }
  if (meta.at && !(meta.staffAnywhere && permissions.has(meta.staffAnywhere))) {
    if (meta.at === 'town') {
      if (!isTown(player.location))
        throw new GameError('Nie znajdujesz się w mieście.', 'PRECONDITION_FAILED')
    } else if (!asList(meta.at as Location | readonly Location[]).includes(player.location)) {
      throw new GameError('Nie możesz tego zrobić w tym miejscu.', 'PRECONDITION_FAILED')
    }
  }
  if (meta.alive && player.hp <= 0) {
    throw new GameError('Nie możesz tego zrobić, ponieważ jesteś martwy!')
  }
  if (type === 'mutation') {
    const encounter = await getEncounter(tx, player.id)
    const during = asList(meta.during ?? [])
    if (encounter && !during.includes('*') && !during.includes(encounter.kind)) {
      throw new GameError('Najpierw dokończ to, co zacząłeś.', 'CONFLICT')
    }
  }
  return permissions
}

const tracked = t.procedure.use(async ({ path, type, ctx, next }) => {
  const result = await next()
  if (env.TEST_SUPPORT && result.ok) recordCall(type, path, ctx.req.headers)
  return result
})

class Rollback extends Error {}
const isRetryable = (error: unknown): boolean => {
  const code =
    (error as { cause?: { code?: string }; code?: string })?.cause?.code ?? (error as { code?: string })?.code
  return code === '40P01' || code === '40001'
}

/** Uruchamia resztę łańcucha w transakcji; błąd akcji wycofuje wszystkie zmiany. */
async function inTransaction<R extends { ok: boolean }>(run: (tx: Tx) => Promise<R>): Promise<R> {
  for (let attempt = 1; ; attempt++) {
    let result: R | undefined
    try {
      return await db.transaction(async (tx) => {
        result = await run(tx)
        if (!result.ok) throw new Rollback()
        return result
      })
    } catch (error) {
      const failure = error instanceof Rollback && result ? (result as { error?: unknown }).error : error
      if (attempt < 4 && isRetryable(failure ? ((failure as Error).cause ?? failure) : error)) continue
      if (error instanceof Rollback) return result!
      throw error
    }
  }
}

/** Strona dostępna bez logowania. */
export const publicPage = tracked.use(({ next }) => next({ ctx: { db: db as Executor } }))
/** Akcja dostępna bez logowania (rejestracja, logowanie). */
export const publicAction = tracked.use(({ next }) =>
  inTransaction((tx) => next({ ctx: { tx, db: tx as Executor } })),
)

const requirePlayer = (ctx: Context): Player => {
  if (!ctx.player) throw new TRPCError({ code: 'UNAUTHORIZED', message: 'Musisz się zalogować.' })
  return ctx.player
}

/** Strona (query) zalogowanego gracza. `ctx.me` to jego aktualny wiersz, bez blokady. */
export const page = tracked.use(async ({ ctx, meta, type, next }) => {
  const me = requirePlayer(ctx)
  const permissions = await checkGates(db, me, meta ?? {}, type)
  return next({ ctx: { me, permissions, db: db as Executor } })
})

/**
 * Akcja (mutation) zalogowanego gracza: jedna transakcja, wiersz gracza zablokowany.
 * Każda akcja zwraca `ActionResult`, a jej `message` klient pokazuje jako komunikat.
 */
export const action = tracked.use(async ({ ctx, meta, type, next, getRawInput }) => {
  const { id } = requirePlayer(ctx)
  const target = meta?.locks ? ((await getRawInput()) as Record<string, unknown> | null)?.[meta.locks] : null
  return withRngScope(`player:${id}`, () =>
    inTransaction(async (tx) => {
      if (typeof target === 'number' && Number.isSafeInteger(target)) await lockPlayers(tx, [id, target])
      const [row] = await tx.select().from(players).where(eq(players.id, id)).for('update')
      if (!row) throw new TRPCError({ code: 'UNAUTHORIZED', message: 'Musisz się zalogować.' })
      const actor = new Actor(tx, row)
      const permissions = await checkGates(tx, row, meta ?? {}, type)
      return next({ ctx: { actor, permissions, tx, db: tx as Executor } })
    }),
  )
})

/**
 * Akcja gracza poza tRPC (wgrywanie plików): te same warunki z `meta`, ta sama
 * blokada wiersza i transakcja, co w `action`.
 */
export function performAction<T>(
  playerId: number,
  meta: ProcedureMeta,
  run: (ctx: { actor: Actor; permissions: Set<Permission>; tx: Tx }) => Promise<T>,
): Promise<T> {
  return withRngScope(`player:${playerId}`, () =>
    db.transaction(async (tx) => {
      const actor = await lockPlayer(tx, playerId)
      const permissions = await checkGates(tx, actor.row, meta, 'mutation')
      return run({ actor, permissions, tx })
    }),
  )
}

export type Tone = 'success' | 'info' | 'danger'
export interface ActionResult {
  message: string
  tone?: Tone
  /** Strona, na którą klient przenosi gracza po akcji (np. rozpoczęta walka). */
  goto?: string
}
/** Wynik akcji. `danger` to niepowodzenie w świecie gry (np. przegrana walka), nie błąd. */
export const done = <T extends object = object>(
  message: string,
  extra?: T & Omit<ActionResult, 'message'>,
): ActionResult & T => ({ message, ...extra }) as ActionResult & T
