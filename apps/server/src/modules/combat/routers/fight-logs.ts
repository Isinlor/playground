import { rules } from '@orodlin/shared'
import { and, count, desc, eq, sql } from 'drizzle-orm'
import { z } from 'zod'
import { must } from '../../../core/errors.ts'
import { DEAD_SOUL, playerRefs } from '../../../core/player-ref.ts'
import { players } from '../../../core/schema.ts'
import { page, router } from '../../../core/trpc.ts'
import { fightLogs } from '../schema.ts'

const PAGE_SIZE = 50

export const fightLogsRouter = router({
  /** Historia walk dowolnego gracza (domyślnie własna). */
  list: page
    .input(z.object({ playerId: rules.id.nullable(), page: z.number().int().min(1) }))
    .query(async ({ ctx, input }) => {
      const { me, db } = ctx
      const ownerId = input.playerId ?? me.id
      const [owner] = await db.select({ id: players.id }).from(players).where(eq(players.id, ownerId))
      must(owner, 'Nie ma takiego gracza.')
      const mine = eq(fightLogs.ownerId, ownerId)
      const won = sql<boolean>`(${fightLogs.winner} = 'attacker') = (${fightLogs.attackerId} is not distinct from ${ownerId})`
      const [totals] = await db
        .select({
          all: count(),
          draws: sql<number>`count(*) filter (where ${fightLogs.winner} = 'none')`.mapWith(Number),
          wins: sql<number>`count(*) filter (where ${fightLogs.winner} <> 'none' and ${won})`.mapWith(Number),
        })
        .from(fightLogs)
        .where(mine)
      const rows = await db
        .select({
          id: fightLogs.id,
          attackerId: fightLogs.attackerId,
          defenderId: fightLogs.defenderId,
          winner: fightLogs.winner,
          createdAt: fightLogs.createdAt,
          hasReport: sql<boolean>`${fightLogs.report} is not null`,
        })
        .from(fightLogs)
        .where(mine)
        .orderBy(desc(fightLogs.id))
        .limit(PAGE_SIZE)
        .offset((input.page - 1) * PAGE_SIZE)
      const refs = await playerRefs(db, [ownerId, ...rows.flatMap((row) => [row.attackerId, row.defenderId])])
      const refOf = (id: number | null) => (id === null ? DEAD_SOUL : (refs.get(id) ?? DEAD_SOUL))
      const { all, draws, wins } = totals!
      return {
        player: refOf(ownerId),
        wins,
        draws,
        losses: all - wins - draws,
        pages: Math.max(1, Math.ceil(all / PAGE_SIZE)),
        fights: rows.map(({ attackerId, defenderId, hasReport, ...row }) => ({
          ...row,
          attacker: refOf(attackerId),
          defender: refOf(defenderId),
          opponent: refOf(attackerId === ownerId ? defenderId : attackerId),
          // Szczegóły walki zna tylko ten, kto ją stoczył.
          hasReport: hasReport && ownerId === me.id,
        })),
      }
    }),

  /** Zapis walki cios po ciosie; widzi go tylko właściciel wpisu. */
  report: page.input(z.object({ id: rules.id })).query(async ({ ctx, input }) => {
    const { me, db } = ctx
    const [row] = await db
      .select()
      .from(fightLogs)
      .where(and(eq(fightLogs.id, input.id), eq(fightLogs.ownerId, me.id)))
    const { attackerId, defenderId, winner, report, createdAt } = must(row, 'Nie masz takiego zapisu walki.')
    const refs = await playerRefs(db, [attackerId, defenderId])
    return {
      winner,
      createdAt,
      attacker: refs.get(attackerId ?? 0) ?? DEAD_SOUL,
      defender: refs.get(defenderId ?? 0) ?? DEAD_SOUL,
      lines: must(report, 'Zapis tej walki już wyblakł.'),
    }
  }),
})
