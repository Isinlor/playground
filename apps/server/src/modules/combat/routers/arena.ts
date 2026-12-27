import { formatNumber, rules } from '@orodlin/shared'
import { and, asc, eq, gte, isNotNull, lte, ne } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../../core/errors.ts'
import { playerRefs } from '../../../core/player-ref.ts'
import { monsters, players, tribeMembers, tribes } from '../../../core/schema.ts'
import { type ActionResult, action, done, page, router } from '../../../core/trpc.ts'
import type { Executor } from '../../../db/client.ts'
import { sleepingPlayers } from '../../houses/service.ts'
import { DUEL_MIN_AGE, duel, duelEnergy } from '../duel.ts'
import type { MonsterSpec } from '../engine.ts'
import { findMonster } from '../monsters.ts'
import { MAX_REPEATS, type Outcome, quickFight } from '../quick-fight.ts'
import { startTurnFight } from '../turn-fight.ts'

/** Tylu graczy naraz pokazuje lista przeciwników. */
const MAX_RIVALS = 50
/** Z tyloma potworami można walczyć jednocześnie. */
const MAX_MONSTERS = 20
/** Miasta, których arena trzyma potwory. W Pirackiej Przystani walczą tylko ludzie. */
const MONSTER_ARENAS = ['altara', 'ardulith'] as const

const inTown = page.meta({ at: 'town' })
const atMonsters = page.meta({ at: MONSTER_ARENAS })
const fightMonsters = action.meta({ at: MONSTER_ARENAS })

const monsterEnergy = (level: number): number => 1 + level / 5
const level = z
  .number({ error: 'Podaj poziom' })
  .int('Podaj liczbę całkowitą')
  .min(1, 'Poziom zaczyna się od 1')
const herd = {
  monsterId: rules.id,
  count: rules.amount.max(MAX_MONSTERS, 'Nie możesz walczyć z tak dużą ilością potworów!'),
}

/** Potwór trzymany na arenie w mieście gracza. */
async function arenaMonster(tx: Executor, id: number, location: string) {
  const [monster] = await tx.select().from(monsters).where(eq(monsters.id, id))
  if (monster?.location !== location) fail('Tu nie ma potwora.')
  return must(monster)
}
const repeated = (spec: MonsterSpec, count: number): MonsterSpec[] =>
  Array.from({ length: count }, () => spec)

/** Wynik walki dla strony: komunikat mówi, kto wygrał, a reszta trafia do opisu. */
export const fightResult = ({
  outcome,
  report,
  summary,
}: {
  outcome: Outcome
  report: string[]
  summary: string[]
}): ActionResult & { report: string[]; summary: string[] } =>
  done(summary[0]!, {
    tone: outcome === 'victory' ? 'success' : outcome === 'defeat' ? 'danger' : 'info',
    report,
    summary,
  })

export const arenaRouter = router({
  overview: inTown.query(({ ctx }) => ({
    town: ctx.me.location,
    hasMonsters: (MONSTER_ARENAS as readonly string[]).includes(ctx.me.location),
  })),

  /** Gracze, których można zaatakować; domyślnie na tym samym poziomie. */
  rivals: inTown
    .input(z.object({ minLevel: level, maxLevel: level }).nullable())
    .query(async ({ ctx, input }) => {
      const { me, db } = ctx
      const rows = await db
        .select({ id: players.id, level: players.level, tribeName: tribes.name })
        .from(players)
        .leftJoin(tribeMembers, and(eq(tribeMembers.playerId, players.id), eq(tribeMembers.active, true)))
        .leftJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
        .where(
          and(
            gte(players.level, input?.minLevel ?? me.level),
            lte(players.level, input?.maxLevel ?? me.level),
            gte(players.hp, 1),
            eq(players.location, me.location),
            ne(players.id, me.id),
            eq(players.immune, false),
            isNotNull(players.race),
            isNotNull(players.class),
            eq(players.frozenDays, 0),
            gte(players.age, DUEL_MIN_AGE),
          ),
        )
        .orderBy(asc(players.level), asc(players.id))
        .limit(MAX_RIVALS)
      const ids = rows.map(({ id }) => id)
      const [refs, asleep] = [await playerRefs(db, ids), await sleepingPlayers(db, ids)]
      return rows
        .filter(({ id }) => !asleep.has(id))
        .map((row) => ({ ...row, player: refs.get(row.id)!, energy: duelEnergy(row.level) }))
    }),

  attack: action
    .meta({ at: 'town', locks: 'playerId' })
    .input(z.object({ playerId: rules.id }))
    .mutation(async ({ ctx, input }) => fightResult(await duel(ctx.actor, input.playerId))),

  monsters: atMonsters.query(async ({ ctx }) => {
    const rows = await ctx.db
      .select({ id: monsters.id, name: monsters.name, level: monsters.level, hp: monsters.hp })
      .from(monsters)
      .where(eq(monsters.location, ctx.me.location))
      .orderBy(asc(monsters.level), asc(monsters.id))
    return rows.map((row) => ({ ...row, energy: monsterEnergy(row.level) }))
  }),

  monster: atMonsters.input(z.object({ id: rules.id })).query(async ({ ctx, input }) => {
    const monster = await arenaMonster(ctx.db, input.id, ctx.me.location)
    const { id, name, level, hp, description, avatar } = monster
    return { id, name, level, hp, description, avatar, energy: monsterEnergy(level) }
  }),

  quickFight: fightMonsters
    .input(z.object({ ...herd, repeat: rules.amount.max(MAX_REPEATS, `Najwyżej ${MAX_REPEATS} walk naraz`) }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const { level } = await arenaMonster(tx, input.monsterId, actor.row.location)
      const energy = monsterEnergy(level) * input.count
      if (actor.row.energy < energy * input.repeat) fail('Nie masz wystarczająco dużo energii.')
      const spec = await findMonster(tx, input.monsterId, actor.row)
      const result = await quickFight(actor, repeated(spec, input.count), {
        repeat: input.repeat,
        statLoss: false,
      })
      // Płaci się tylko za walki, które naprawdę się odbyły.
      await actor.spendEnergy(energy * result.fights)
      return fightResult(result)
    }),

  startTurnFight: fightMonsters.input(z.object(herd)).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const { level } = await arenaMonster(tx, input.monsterId, actor.row.location)
    await actor.spendEnergy(monsterEnergy(level) * input.count, 'Nie masz wystarczająco dużo energii.')
    const spec = await findMonster(tx, input.monsterId, actor.row)
    const goto = await startTurnFight(actor, repeated(spec, input.count), {
      returnTo: `/arena/potwory/${input.monsterId}`,
      rules: { statLoss: false },
    })
    return done(`Wchodzisz na arenę. Przeciwnicy: ${formatNumber(input.count)}.`, { tone: 'info', goto })
  }),
})
