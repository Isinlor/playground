import { RACE_LABELS, RACES, rules } from '@orodlin/shared'
import { and, asc, count, eq, type SQL, sql } from 'drizzle-orm'
import { z } from 'zod'
import { forbid } from '../../core/errors.ts'
import { marketInput, marketPage } from '../../core/market.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { playerRoles, players, roles } from '../../core/schema.ts'
import { page, router } from '../../core/trpc.ts'
import { isOnline, onlinePlayers } from './service.ts'

const PER_PAGE = 30
const ALL_LIMIT = 1000

/** Wzorzec gracza, w którym `*` zastępuje dowolny ciąg znaków. */
const like = (column: typeof players.name | typeof players.lastIp, pattern: string): SQL =>
  sql`${column} ilike ${pattern.replace(/[\\%_]/g, '\\$&').replaceAll('*', '%')}`

/** Rasy porządkujemy według polskich nazw, a w bazie są klucze. */
const racesByLabel = [...RACES].sort((a, b) => RACE_LABELS[a].localeCompare(RACE_LABELS[b], 'pl'))
const raceOrder = sql`array_position(array[${sql.join(
  racesByLabel.map((race) => sql`${race}`),
  sql`, `,
)}]::text[], ${players.race})`

const filters = {
  name: z.string().trim().max(25).default(''),
  playerId: rules.id.nullish(),
  ip: z.string().trim().max(45).default(''),
}

/** Spisy mieszkańców: wszystkich, obecnych i pełniących funkcje. */
export const censusRouter = router({
  residents: page
    .meta({ incomplete: true })
    .input(marketInput(['id', 'name', 'race', 'level', 'ip'], filters))
    .query(async ({ ctx, input }) => {
      const canViewIp = ctx.permissions.has('viewIP')
      if ((input.ip || input.sort === 'ip') && !canViewIp) forbid('Nie masz uprawnień do tego!')
      const residents = ctx.db
        .select({
          id: players.id,
          name: players.name,
          race: players.race,
          level: players.level,
          ip: canViewIp ? players.lastIp : sql<null>`null`.as('ip'),
        })
        .from(players)
        .where(
          and(
            input.name ? like(players.name, input.name) : undefined,
            input.playerId ? eq(players.id, input.playerId) : undefined,
            input.ip ? like(players.lastIp, input.ip) : undefined,
          ),
        )
        .$dynamic()
      const sorts = {
        id: players.id,
        name: players.name,
        race: raceOrder,
        level: players.level,
        ip: players.lastIp,
      }
      const { offers, ...paging } = await marketPage(ctx.db, residents, input, sorts, players.id)
      return { ...paging, canViewIp, residents: offers }
    }),

  online: page
    .meta({ incomplete: true })
    .input(z.object({ page: z.number().int().positive(), all: z.boolean() }))
    .query(async ({ ctx, input }) => {
      const [found] = await ctx.db.select({ total: count() }).from(players).where(isOnline())
      const total = found!.total
      const pages = input.all ? 1 : Math.max(1, Math.ceil(total / PER_PAGE))
      const current = Math.min(input.page, pages)
      const range = input.all ? { limit: ALL_LIMIT } : { limit: PER_PAGE, offset: (current - 1) * PER_PAGE }
      return { total, pages, page: current, players: await onlinePlayers(ctx.db, { order: 'id', ...range }) }
    }),

  /** Grupy pełniące funkcje publiczne i honorowe wraz z członkami. */
  staff: page.meta({ incomplete: true }).query(async ({ ctx }) => {
    const groups = await ctx.db
      .select()
      .from(roles)
      .where(eq(roles.showInStaffList, true))
      .orderBy(asc(roles.sort), asc(roles.id))
    const members = await ctx.db
      .select({ roleId: playerRoles.roleId, id: players.id, gender: players.gender })
      .from(playerRoles)
      .innerJoin(players, eq(players.id, playerRoles.playerId))
      .innerJoin(roles, eq(roles.id, playerRoles.roleId))
      .where(eq(roles.showInStaffList, true))
      .orderBy(asc(players.id))
    const refs = await playerRefs(
      ctx.db,
      members.map((member) => member.id),
    )
    return groups.map((group) => ({
      id: group.id,
      name: group.pluralName,
      description: group.description,
      functional: group.isFunctional,
      icons: [...new Set([group.maleIcon, group.femaleIcon])],
      members: members
        .filter((member) => member.roleId === group.id)
        .map(({ id, gender }) => ({
          ...refs.get(id)!,
          icon: gender === 'female' ? group.femaleIcon : group.maleIcon,
        })),
    }))
  }),
})
