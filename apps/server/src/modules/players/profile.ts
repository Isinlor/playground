import { isTown, rules } from '@orodlin/shared'
import { and, asc, desc, eq, sql } from 'drizzle-orm'
import { z } from 'zod'
import { equippedItems } from '../../core/bonuses.ts'
import { must } from '../../core/errors.ts'
import { playerRef } from '../../core/player-ref.ts'
import {
  DEFAULT_PREFERENCES,
  type Player,
  playerRoles,
  players,
  roles,
  tribeMembers,
  tribeRanks,
  tribes,
} from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { profileSections } from '../account/schema.ts'
import { maritalStatus } from '../chapel/service.ts'
import { publicClass } from '../character/service.ts'
import { valarsOf } from '../pages/service.ts'
import { achievementCount } from './achievements.ts'
import { describeOutfit } from './outfit.ts'
import { rankPoints } from './rank-points.ts'
import { profileVisits } from './schema.ts'
import { reputationOf } from './service.ts'
import { decideVerification, isAdventurer, pendingVerification, requestVerification } from './verification.ts'

const MAX_COMMENT = 1000
const byId = z.object({ id: rules.id })
const NO_PLAYER = 'Nie ma takiego gracza.'

const wantsDescriptions = (player: Player) =>
  player.preferences.showDescription ?? DEFAULT_PREFERENCES.showDescription

async function rolesOf(tx: Executor, player: Player) {
  const rows = await tx
    .select({ role: roles, isMain: playerRoles.isMain })
    .from(playerRoles)
    .innerJoin(roles, eq(roles.id, playerRoles.roleId))
    .where(eq(playerRoles.playerId, player.id))
    .orderBy(desc(playerRoles.isMain), asc(roles.sort), asc(roles.id))
  const female = player.gender === 'female'
  return rows.map(({ role, isMain }) => ({
    id: role.id,
    name: female ? role.femaleName : role.maleName,
    icon: female ? role.femaleIcon : role.maleIcon,
    isMain,
  }))
}

/** Klan i ranga gracza w klanie; null, gdy do żadnego nie należy. */
export async function membershipOf(tx: Executor, playerId: number) {
  const [row] = await tx
    .select({ id: tribes.id, name: tribes.name, rank: tribeRanks.name })
    .from(tribeMembers)
    .innerJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
    .leftJoin(tribeRanks, eq(tribeRanks.id, tribeMembers.rankId))
    .where(and(eq(tribeMembers.playerId, playerId), eq(tribeMembers.active, true)))
  return row ?? null
}

/** Ostatnia ofiara i ostatni zabójca; samo imię, gdy konto już nie istnieje. */
export const deathsOf = (player: Player) => ({
  lastKilled: player.lastKilledName ? { id: player.lastKilledId ?? 0, name: player.lastKilledName } : null,
  lastKilledBy: player.lastKilledByName
    ? { id: player.lastKilledById ?? 0, name: player.lastKilledByName }
    : null,
})

/** Atakować można kogoś w tym samym mieście, gdy żadnej ze stron nie chroni immunitet. */
const canAttack = (me: Player, player: Player) =>
  me.id !== player.id &&
  isTown(me.location) &&
  me.location === player.location &&
  !me.immune &&
  !player.immune &&
  player.frozenDays === 0

export const profileRouter = router({
  profile: page
    .meta({ incomplete: true })
    .input(byId)
    .query(async ({ ctx: { me, db, permissions }, input }) => {
      const [player] = await db.select().from(players).where(eq(players.id, input.id))
      must(player, NO_PLAYER)
      const { id, gender } = player!
      const adventurer = await isAdventurer(db, id)
      const request = await pendingVerification(db, id)
      const valars = await valarsOf(db, id)
      const [visits] = await db.select().from(profileVisits).where(eq(profileVisits.playerId, id))
      return {
        ref: await playerRef(db, id),
        avatar: player!.avatar,
        outfit:
          wantsDescriptions(me) && wantsDescriptions(player!)
            ? describeOutfit(player!, me, await equippedItems(db, id))
            : null,
        lastSeenAt: player!.lastSeenAt,
        lastPage: player!.lastPage,
        ip: permissions.has('viewIP') ? player!.lastIp : null,
        roles: await rolesOf(db, player!),
        verification: {
          adventurer,
          requested: request !== null,
          canRequest: me.id === id && !adventurer && !request,
          canDecide: me.id !== id && permissions.has('characterAccept'),
        },
        contacts: player!.contacts,
        frozen: player!.frozenDays > 0,
        homeland: player!.homeland,
        location: player!.location,
        immune: player!.immune,
        age: player!.age,
        race: player!.race,
        class: await publicClass(db, player!),
        gender,
        marital: await maritalStatus(db, id),
        deity: player!.deity,
        level: player!.level,
        alive: player!.hp > 0,
        maxHp: player!.maxHp,
        tribe: await membershipOf(db, id),
        rankPoints: rankPoints(player!),
        achievements: await achievementCount(db, id),
        wins: player!.wins,
        losses: player!.losses,
        ...deathsOf(player!),
        reputation: await reputationOf(db, id),
        valars: { era: valars.era, ever: valars.ever },
        isMe: me.id === id,
        canAttack: canAttack(me, player!),
        sections: await db
          .select({
            id: profileSections.id,
            title: profileSections.title,
            content: profileSections.content,
          })
          .from(profileSections)
          .where(eq(profileSections.playerId, id))
          .orderBy(asc(profileSections.position), asc(profileSections.id)),
        visits: visits?.visits ?? 0,
      }
    }),

  /** Licznik odwiedzin rośnie tylko od cudzych wizyt. */
  visit: action
    .meta({ incomplete: true, during: '*' })
    .input(byId)
    .mutation(async ({ ctx, input }) => {
      const [player] = await ctx.tx.select({ id: players.id }).from(players).where(eq(players.id, input.id))
      must(player, NO_PLAYER)
      if (input.id !== ctx.actor.id) {
        await ctx.tx
          .insert(profileVisits)
          .values({ playerId: input.id, visits: 1 })
          .onConflictDoUpdate({
            target: profileVisits.playerId,
            set: { visits: sql`${profileVisits.visits} + 1` },
          })
      }
      return done('')
    }),

  requestVerification: action.meta({ during: '*' }).mutation(async ({ ctx }) => {
    await requestVerification(ctx.actor)
    return done(
      'Zgłoszenie zostało wysłane. Mistrzowie Gry otrzymali powiadomienie i zajmą się Twoją sprawą. Czekaj na wpis do dziennika o rozstrzygnięciu.',
    )
  }),

  /** Mistrz Gry uznaje postać za fabularną albo cofa jej ten tytuł. */
  decideVerification: action
    .meta({ can: 'characterAccept', during: '*', locks: 'id' })
    .input(z.object({ id: rules.id, accept: z.boolean(), comment: z.string().trim().max(MAX_COMMENT) }))
    .mutation(async ({ ctx, input: { id, ...decision } }) => {
      await decideVerification(ctx.actor, id, decision)
      return done(
        'Aktualizacja postaci przeprowadzona została z powodzeniem. Gracz otrzymał odpowiednie powiadomienie do dziennika.',
      )
    }),
})
