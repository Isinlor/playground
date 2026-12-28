import {
  escapeBBCode,
  formatNumber,
  plural,
  RESOURCE_LABELS,
  RESOURCES,
  type Resource,
  rules,
} from '@orodlin/shared'
import { asc, eq, inArray, type SQL, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { createPlayer } from '../../core/new-player.ts'
import { players, sessions } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Tx } from '../../db/client.ts'
import { deleteCharacter, resetCharacter } from '../account/service.ts'
import { type BanKind, bans } from '../auth/schema.ts'
import { assertEmailFree, assertNameFree } from '../auth/service.ts'
import { addReputation } from '../players/service.ts'
import {
  assertAdministratorRemains,
  type Official,
  recipient,
  record,
  staffAction,
  staffPage,
  subordinate,
} from './access.ts'
import { inactivePlayers } from './inactivity.ts'

const byPlayer = z.object({ playerId: rules.id })
const ruler = staffAction('adminStuff', 'playerId')

// --- blokady -----------------------------------------------------------------------
const BAN_LABELS: Record<BanKind, string> = { ip: 'IP', email: 'e-mail', name: 'imię', id: 'ID' }
const ban = z.discriminatedUnion('kind', [
  z.object({
    kind: z.literal('ip'),
    value: z
      .string()
      .trim()
      .pipe(z.union([z.ipv4(), z.ipv6()], { error: 'To nie jest adres IP' })),
  }),
  z.object({ kind: z.literal('email'), value: rules.email }),
  z.object({ kind: z.literal('name'), value: rules.text(25, 'Imię') }),
  z.object({
    kind: z.literal('id'),
    value: z
      .string()
      .trim()
      .regex(/^[1-9]\d{0,8}$/, 'To nie jest numer ID'),
  }),
])
const matching = (kind: BanKind, value: string): SQL =>
  ({
    ip: eq(players.lastIp, value),
    email: sql`lower(${players.email}) = ${value}`,
    name: sql`lower(${players.name}) = ${value}`,
    id: sql`${players.id}::text = ${value}`,
  })[kind]

/** Blokada działa od razu: wyrzuca z gry wszystkich, których dotyczy. */
async function expel(official: Official, kind: BanKind, value: string): Promise<void> {
  const { actor, tx } = official
  const affected = await tx.select({ id: players.id }).from(players).where(matching(kind, value))
  for (const { id } of affected) {
    if (id === actor.id) fail('Ta blokada objęłaby Ciebie.')
    await subordinate(official, id)
  }
  if (!affected.length) return
  await tx.delete(sessions).where(
    inArray(
      sessions.playerId,
      affected.map(({ id }) => id),
    ),
  )
}

// --- dary --------------------------------------------------------------------------
const WEALTH = {
  bank: 'Złoto w skarbcu',
  gold: 'Złoto w sakiewce',
  mapPieces: 'Fragmenty mapy skarbu',
} as const
const MAX_MAP_PIECES = 1000
type Gift = Resource | keyof typeof WEALTH
const GIFTS = [...(Object.keys(WEALTH) as (keyof typeof WEALTH)[]), ...RESOURCES] as [Gift, ...Gift[]]
const isWealth = (gift: Gift): gift is keyof typeof WEALTH => gift in WEALTH
const giftLabel = (gift: Gift) => (isWealth(gift) ? WEALTH[gift] : RESOURCE_LABELS[gift])

async function erase(tx: Tx, playerId: number): Promise<void> {
  await deleteCharacter(tx, playerId)
  await assertAdministratorRemains(tx)
}

export const accountsRouter = router({
  bans: staffPage('adminStuff').query(({ ctx }) =>
    ctx.db.select().from(bans).orderBy(asc(bans.kind), asc(bans.id)),
  ),

  ban: staffAction('adminStuff')
    .input(ban)
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const value = input.value.toLowerCase()
      if (input.kind === 'ip' && value === ctx.req.ip) fail('Ta blokada objęłaby Ciebie.')
      await expel(ctx, input.kind, value)
      const added = await tx
        .insert(bans)
        .values({ kind: input.kind, value })
        .onConflictDoNothing()
        .returning()
      if (!added.length) fail('Taka blokada już istnieje.')
      await assertAdministratorRemains(tx)
      const subject = `${BAN_LABELS[input.kind]} ${value}`
      await record(ctx, `Blokada: ${subject}.`)
      return done(`${actor.gendered('Zbanowałeś', 'Zbanowałaś')} ${subject}.`)
    }),

  unban: staffAction('adminStuff')
    .input(z.object({ id: rules.id }))
    .mutation(async ({ ctx, input }) => {
      const [row] = await ctx.tx.delete(bans).where(eq(bans.id, input.id)).returning()
      const { kind, value } = must(row, 'Nie ma takiej blokady.')
      const subject = `${BAN_LABELS[kind]} ${value}`
      await record(ctx, `Zdjęcie blokady: ${subject}.`)
      return done(`${ctx.actor.gendered('Odbanowałeś', 'Odbanowałaś')} ${subject}.`)
    }),

  // --- konta ---------------------------------------------------------------------------
  create: staffAction('createPlayers')
    .input(z.object({ name: rules.characterName, email: rules.email, password: rules.password }))
    .mutation(async ({ ctx, input }) => {
      await assertNameFree(ctx.tx, input.name)
      await assertEmailFree(ctx.tx, input.email)
      const { id } = await createPlayer(ctx.tx, input)
      await record(ctx, 'Utworzenie konta.', id)
      return done(`Gracz utworzony pomyślnie. Jego ID: ${id}.`)
    }),

  reset: staffAction('resetPlayers', 'playerId')
    .input(byPlayer.extend({ hard: z.boolean() }))
    .mutation(async ({ ctx, input }) => {
      const player = await subordinate(ctx, input.playerId)
      await resetCharacter(ctx.tx, player.id, { hard: input.hard })
      await record(ctx, input.hard ? 'Karny reset postaci.' : 'Zwykły reset postaci.', player.id)
      return done('Reset postaci został wykonany.')
    }),

  remove: ruler.input(byPlayer).mutation(async ({ ctx, input }) => {
    const player = await subordinate(ctx, input.playerId)
    if (player === ctx.actor) fail('Własne konto usuniesz w opcjach konta.')
    await erase(ctx.tx, player.id)
    await record(ctx, `Skasowanie konta: ${escapeBBCode(player.name)}, ID ${player.id}.`)
    return done(`${ctx.actor.gendered('Skasowałeś', 'Skasowałaś')} ID ${player.id}.`)
  }),

  inactive: staffPage('adminStuff').query(({ ctx }) => inactivePlayers(ctx.db)),

  removeInactive: staffAction('adminStuff').mutation(async ({ ctx }) => {
    const { actor, tx } = ctx
    const inactive = await inactivePlayers(tx)
    if (!inactive.length) fail('Obecnie nie ma nieaktywnych graczy do usunięcia.')
    for (const { id } of inactive) await deleteCharacter(tx, id)
    const unused = inactive.filter((player) => player.neverLogged).length
    const summary = `${inactive.length - unused} nieaktywnych użytkowników, ${unused} nigdy nie zalogowanych`
    await record(ctx, `Kasowanie kont: ${summary}.`)
    return done(`${actor.gendered('Skasowałeś', 'Skasowałaś')} ${summary}.`)
  }),

  // --- nagrody -------------------------------------------------------------------------
  addReputation: ruler
    .input(
      byPlayer.extend({
        points: z
          .number({ error: 'Podaj liczbę' })
          .int('Podaj liczbę całkowitą')
          .min(-1_000_000, 'Podana liczba jest za mała')
          .max(1_000_000, 'Podana liczba jest za duża')
          .refine((points) => points !== 0, 'Podaj liczbę różną od zera'),
        reason: rules.text(250, 'Rodzaj zasługi'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const player = await recipient(ctx, input.playerId)
      const merit = escapeBBCode(input.reason)
      await addReputation(ctx.tx, player.id, input.points, input.reason)
      const points = `${formatNumber(input.points)} ${plural(input.points, 'punkt', 'punkty', 'punktów')} reputacji za: ${merit}`
      await player.log(`${player.gendered('Otrzymałeś', 'Otrzymałaś')} ${points}.`, 'staff')
      await record(ctx, `Przyznanie ${points}.`, player.id)
      return done('Reputacja została przyznana.')
    }),

  donate: ruler
    .input(byPlayer.extend({ gift: z.enum(GIFTS, { error: 'Wybierz, co przekazać' }), amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { gift, amount } = input
      const player = await recipient(ctx, input.playerId)
      if (gift === 'mapPieces') {
        if (amount > MAX_MAP_PIECES) fail(`Najwyżej ${MAX_MAP_PIECES} fragmentów mapy naraz.`)
        await player.update({ mapPieces: player.row.mapPieces + amount })
      } else if (gift === 'gold' || gift === 'bank') {
        await player.update({ [gift]: player.row[gift] + amount })
      } else {
        await player.give(gift, amount)
      }
      await record(ctx, `Dotacja: ${giftLabel(gift)}, ${formatNumber(amount)}.`, player.id)
      return done(`${ctx.actor.gendered('Przekazałeś', 'Przekazałaś')} zasoby!`)
    }),
})
