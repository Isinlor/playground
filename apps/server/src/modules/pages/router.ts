import { rules } from '@orodlin/shared'
import { and, asc, desc, eq, gt, lt } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { playersWith } from '../../core/permissions.ts'
import { playerRef, playerRefs } from '../../core/player-ref.ts'
import { playerRoles, players, roles, tribeMembers, tribes } from '../../core/schema.ts'
import { action, done, page, publicPage, router } from '../../core/trpc.ts'
import { markVisited, unvisitedKinds } from '../../core/visits.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { env } from '../../env.ts'
import { publicClass } from '../character/service.ts'
import { orodlinCode } from '../court/service.ts'
import { donators, famousHeroes, famousTribes, TEAM_ROLES, teamMembers, valars } from './schema.ts'
import { addDonator, addValars, valarsOf } from './service.ts'
import { landStats, monuments, ranking } from './statistics.ts'
import { TOPLISTS } from './toplists.ts'

const byId = z.object({ id: rules.id })
const VALARS_PER_VOTE = 1
const VALAR_RANKING = 10

const teamMember = z.object({
  name: rules.text(50, 'Nick'),
  role: z.enum(TEAM_ROLES, { error: 'Wybierz, czym się zajmuje' }),
  duties: rules.text(500, 'Odpowiedzialny za'),
  contact: z.string().trim().max(100, 'Kontakt: najwyżej 100 znaków'),
  playerId: rules.id.nullable(),
})
const recruiter = action.meta({ can: 'princeStuff' })

async function requirePlayerExists(tx: Tx, playerId: number | null): Promise<void> {
  if (playerId === null) return
  const [player] = await tx.select({ id: players.id }).from(players).where(eq(players.id, playerId))
  must(player, 'Nie ma takiego gracza.')
}

async function valarRanking(tx: Executor, column: 'era' | 'ever') {
  const rows = await tx
    .select({ id: valars.playerId, points: valars[column] })
    .from(valars)
    .where(gt(valars[column], 0))
    .orderBy(desc(valars[column]), valars.playerId)
    .limit(VALAR_RANKING)
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.id),
  )
  return rows.map((row) => ({ player: refs.get(row.id)!, points: row.points }))
}

export const pagesRouter = router({
  /** Gasi znacznik „nowe” przy miejscu, które gracz właśnie odwiedził. */
  visited: action
    .meta({ during: '*' })
    .input(z.object({ kind: z.enum(['news', 'updates', 'changes', 'chronicles']) }))
    .mutation(async ({ ctx, input }) => {
      await markVisited(ctx.tx, ctx.actor.id, input.kind)
      return done('Przeczytane.')
    }),

  // --- strony publiczne ------------------------------------------------------------
  rules: publicPage.query(({ ctx }) => orodlinCode(ctx.db)),

  /** Do kogo pisać: adres opiekunów gry i postacie władców. */
  contact: publicPage.query(async ({ ctx }) => ({
    email: env.CONTACT_EMAIL ?? null,
    rulers: [...(await playerRefs(ctx.db, await playersWith(ctx.db, 'adminStuff'))).values()],
  })),

  /** Wizytówka gracza widoczna bez logowania. */
  profile: publicPage.input(byId).query(async ({ ctx, input }) => {
    const { db } = ctx
    const [player] = await db.select().from(players).where(eq(players.id, input.id))
    must(player, 'Przykro nam, nie ma takiego gracza.')
    const ranks = await db
      .select({ role: roles, isMain: playerRoles.isMain })
      .from(playerRoles)
      .innerJoin(roles, eq(roles.id, playerRoles.roleId))
      .where(eq(playerRoles.playerId, input.id))
      .orderBy(desc(playerRoles.isMain), asc(roles.sort))
    const [tribe] = await db
      .select({ id: tribes.id, name: tribes.name })
      .from(tribeMembers)
      .innerJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
      .where(and(eq(tribeMembers.playerId, input.id), eq(tribeMembers.active, true)))
    const nameOf = { id: players.id, name: players.name }
    const [previous] = await db
      .select(nameOf)
      .from(players)
      .where(lt(players.id, input.id))
      .orderBy(desc(players.id))
      .limit(1)
    const [next] = await db
      .select(nameOf)
      .from(players)
      .where(gt(players.id, input.id))
      .orderBy(asc(players.id))
      .limit(1)
    const female = player!.gender === 'female'
    return {
      ...(await playerRef(db, input.id)),
      race: player!.race,
      class: await publicClass(db, player!),
      gender: player!.gender,
      deity: player!.deity,
      level: player!.level,
      age: player!.age,
      avatar: player!.avatar,
      description: player!.description,
      tribe: tribe ?? null,
      ranks: ranks.map(({ role, isMain }) => ({
        name: female ? role.femaleName : role.maleName,
        icon: female ? role.femaleIcon : role.maleIcon,
        isMain,
      })),
      previous: previous ?? null,
      next: next ?? null,
    }
  }),

  ranking: publicPage.query(({ ctx }) => ranking(ctx.db, ctx.player)),

  // --- zespół ------------------------------------------------------------------------
  team: publicPage.query(async ({ ctx }) => {
    const members = await ctx.db
      .select({ member: teamMembers, avatar: players.avatar })
      .from(teamMembers)
      .leftJoin(players, eq(players.id, teamMembers.playerId))
      .orderBy(asc(teamMembers.id))
    return members.map(({ member, avatar }) => ({ ...member, avatar }))
  }),
  addTeamMember: recruiter.input(teamMember).mutation(async ({ ctx, input }) => {
    await requirePlayerExists(ctx.tx, input.playerId)
    await ctx.tx.insert(teamMembers).values(input)
    return done('Członek zespołu dodany pomyślnie!')
  }),
  editTeamMember: recruiter.input(teamMember.extend({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id, ...fields } = input
    await requirePlayerExists(ctx.tx, input.playerId)
    const [row] = await ctx.tx.update(teamMembers).set(fields).where(eq(teamMembers.id, id)).returning()
    must(row, 'Nieprawidłowe dane członka zespołu.')
    return done('Modyfikacja przeprowadzona pomyślnie!')
  }),
  removeTeamMember: recruiter.input(byId).mutation(async ({ ctx, input }) => {
    const [row] = await ctx.tx.delete(teamMembers).where(eq(teamMembers.id, input.id)).returning()
    must(row, 'Nieprawidłowe dane członka zespołu.')
    return done('Usunięcie przebiegło pomyślnie!')
  }),

  // --- sława ---------------------------------------------------------------------------
  hallOfFame: page.query(async ({ ctx }) => ({
    heroes: await ctx.db.select().from(famousHeroes).orderBy(asc(famousHeroes.id)),
    tribes: await ctx.db.select().from(famousTribes).orderBy(asc(famousTribes.id)),
  })),

  alley: page.meta({ at: 'town', staffAnywhere: 'adminStuff' }).query(async ({ ctx }) => ({
    donators: await ctx.db
      .select({ id: donators.id, name: donators.name, playerId: donators.playerId })
      .from(donators)
      .orderBy(asc(donators.name)),
    canAdd: ctx.permissions.has('adminStuff'),
  })),
  addDonator: action
    .meta({ can: 'adminStuff' })
    .input(z.object({ name: rules.text(50, 'Imię'), playerId: rules.id.nullable() }))
    .mutation(async ({ ctx, input }) => {
      await requirePlayerExists(ctx.tx, input.playerId)
      await addDonator(ctx.tx, input)
      const added = ctx.actor.gendered('Dodałeś', 'Dodałaś')
      return done(`${added} gracza o imieniu ${input.name} do Alei zasłużonych.`)
    }),

  monuments: page.query(({ ctx }) => monuments(ctx.db)),
  landStats: page.meta({ at: 'town' }).query(({ ctx }) => landStats(ctx.db)),

  // --- głosowanie w toplistach -----------------------------------------------------------
  toplists: page.query(async ({ ctx }) => {
    const unseen = await unvisitedKinds(ctx.db, ctx.me.id)
    return {
      toplists: TOPLISTS.map((list) => ({ ...list, open: unseen.includes(list.kind) })),
      valars: await valarsOf(ctx.db, ctx.me.id),
      thisEra: await valarRanking(ctx.db, 'era'),
      ever: await valarRanking(ctx.db, 'ever'),
    }
  }),
  vote: action
    .meta({ during: '*' })
    .input(z.object({ kind: z.enum(TOPLISTS.map((list) => list.kind)) }))
    .mutation(async ({ ctx, input }) => {
      const unseen = await unvisitedKinds(ctx.tx, ctx.actor.id)
      if (!unseen.includes(input.kind)) fail('Na tej topliście dziś już był oddany Twój głos.')
      await markVisited(ctx.tx, ctx.actor.id, input.kind)
      await addValars(ctx.tx, ctx.actor.id, VALARS_PER_VOTE)
      return done('Dziękujemy za głos! Otrzymujesz 1 Valara.')
    }),
})
