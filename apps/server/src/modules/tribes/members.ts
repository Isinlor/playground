import {
  escapeBBCode,
  playerTag,
  rules,
  TRIBE_PERMISSION_KEYS,
  type TribeBuildingType,
  tribeLink,
} from '@orodlin/shared'
import { and, asc, count, eq, gt } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { playerTopic, publish } from '../../core/bus.ts'
import { fail, forbid, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { playerRef, playerRefs } from '../../core/player-ref.ts'
import { players, tribeBuildings, tribeMembers, tribeRanks, tribes } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { publicClass } from '../character/service.ts'
import { type Membership, memberAction, memberPage, permittedAction } from './access.ts'
import { activeMemberIds, notifyTribe, removeMember } from './service.ts'

const NOT_A_MEMBER = 'Ten gracz nie należy do twojego klanu.'
const NO_PETITION = 'Ten gracz nie złożył podania do twojego klanu.'

/** Członkowie albo kandydaci klanu w postaci do wyświetlenia w tabeli. */
async function roster(tx: Executor, tribeId: number, active: boolean) {
  const rows = await tx
    .select({
      id: players.id,
      race: players.race,
      class: players.class,
      level: players.level,
      rankId: tribeMembers.rankId,
      rank: tribeRanks.name,
      petition: tribeMembers.petition,
    })
    .from(tribeMembers)
    .innerJoin(players, eq(players.id, tribeMembers.playerId))
    .leftJoin(tribeRanks, eq(tribeRanks.id, tribeMembers.rankId))
    .where(and(eq(tribeMembers.tribeId, tribeId), eq(tribeMembers.active, active)))
    .orderBy(asc(tribeMembers.joinedAt), asc(players.id))
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.id),
  )
  return Promise.all(
    rows.map(async (row) => ({ ...row, class: await publicClass(tx, row), player: refs.get(row.id)! })),
  )
}

async function memberName(tx: Tx, tribeId: number, playerId: number, active = true) {
  const [row] = await tx
    .select({ id: players.id, name: players.name })
    .from(tribeMembers)
    .innerJoin(players, eq(players.id, tribeMembers.playerId))
    .where(
      and(
        eq(tribeMembers.playerId, playerId),
        eq(tribeMembers.tribeId, tribeId),
        eq(tribeMembers.active, active),
      ),
    )
    .for('update', { of: tribeMembers })
  return must(row, active ? NOT_A_MEMBER : NO_PETITION)
}

const target = z.object({ playerId: rules.id })

export const homeRouter = router({
  /** Plac klanowy; mówi też, które zakładki pokazać temu klanowiczowi. */
  home: memberPage.query(async ({ ctx }) => {
    const { membership, db } = ctx
    const { tribe } = membership
    const buildings = await db
      .select({ type: tribeBuildings.type, level: tribeBuildings.amount })
      .from(tribeBuildings)
      .where(and(eq(tribeBuildings.tribeId, tribe.id), gt(tribeBuildings.amount, 0)))
    const [petitions] = await db
      .select({ total: count() })
      .from(tribeMembers)
      .where(and(eq(tribeMembers.tribeId, tribe.id), eq(tribeMembers.active, false)))
    return {
      id: tribe.id,
      name: tribe.name,
      tag: tribe.tag,
      logo: tribe.logo,
      privateMessage: tribe.privateMessage,
      rank: membership.rank?.name ?? null,
      isLeader: membership.isLeader,
      permissions: TRIBE_PERMISSION_KEYS.filter((key) => membership.can(key)),
      petitions: petitions!.total,
      buildings: buildings as { type: TribeBuildingType; level: number }[],
    }
  }),

  info: memberPage.query(async ({ ctx }) => {
    const { tribe } = ctx.membership
    return {
      name: tribe.name,
      tag: tribe.tag,
      owner: await playerRef(ctx.db, tribe.ownerId),
      members: await roster(ctx.db, tribe.id, true),
    }
  }),

  leave: memberAction.mutation(async ({ ctx }) => {
    const { actor, tx, membership } = ctx
    if (membership.isLeader) fail('Przywódca nie może opuścić klanu. Najpierw przekaż komuś przywództwo.')
    await removeMember(tx, actor.id)
    await notifyTribe(
      tx,
      membership.tribeId,
      ['membersAdd', 'membersDelete'],
      `${playerTag(actor)} opuścił klan.`,
    )
    return done('Opuściłeś swój klan. Teraz możesz założyć nowy lub ubiegać się o przyłączenie do innego.', {
      goto: '/klany',
    })
  }),

  transfer: memberAction.input(target).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    if (!membership.isLeader) forbid('Nie jesteś przywódcą klanu.')
    if (input.playerId === actor.id) fail('Już jesteś przywódcą klanu.')
    const heir = await memberName(tx, membership.tribeId, input.playerId)
    await tx.update(tribes).set({ ownerId: heir.id }).where(eq(tribes.id, membership.tribeId))
    const message = `Nowym przywódcą klanu został ${playerTag(heir)}.`
    for (const playerId of await activeMemberIds(tx, membership.tribeId)) {
      await addLog(tx, playerId, message, 'tribe')
    }
    return done(message)
  }),
})

const MANAGERS = ['membersAdd', 'membersDelete', 'rankSet'] as const
const membersPage = memberPage.use(({ ctx, next }) => {
  if (!MANAGERS.some((permission) => ctx.membership.can(permission))) {
    forbid('Nie masz uprawnień do wykonania tej akcji.')
  }
  return next()
})

/** Rozstrzyga podanie i powiadamia o tym klan oraz kandydata. */
async function settlePetition(actor: Actor, membership: Membership, playerId: number, accepted: boolean) {
  const { tx } = actor
  const { tribeId, tribe } = membership
  const candidate = await memberName(tx, tribeId, playerId, false)
  if (accepted) {
    await tx
      .update(tribeMembers)
      .set({ active: true, petition: '', joinedAt: new Date() })
      .where(eq(tribeMembers.playerId, playerId))
  } else {
    await tx.delete(tribeMembers).where(eq(tribeMembers.playerId, playerId))
  }
  const verb = accepted ? 'przyjął' : 'odrzucił'
  await notifyTribe(
    tx,
    tribeId,
    'membersAdd',
    `Gracz ${playerTag(actor)} ${verb} podanie gracza ${playerTag(candidate)} o przyjęcie do klanu.`,
  )
  await addLog(
    tx,
    playerId,
    accepted
      ? `Twoje podanie zostało przyjęte. Należysz teraz do klanu ${tribeLink(tribe)}.`
      : `Klan ${tribeLink(tribe)} odrzucił Twoje podanie.`,
    'tribe',
  )
  await publish(tx, playerTopic(playerId), 'tribes')
  return candidate
}

export const membersRouter = router({
  list: membersPage.query(async ({ ctx }) => {
    const { membership, db } = ctx
    return {
      ownerId: membership.tribe.ownerId,
      can: Object.fromEntries(MANAGERS.map((key) => [key, membership.can(key)])) as Record<
        (typeof MANAGERS)[number],
        boolean
      >,
      members: await roster(db, membership.tribeId, true),
      petitions: await roster(db, membership.tribeId, false),
      ranks: await db
        .select({ id: tribeRanks.id, name: tribeRanks.name })
        .from(tribeRanks)
        .where(eq(tribeRanks.tribeId, membership.tribeId))
        .orderBy(asc(tribeRanks.id)),
    }
  }),

  accept: permittedAction('membersAdd')
    .input(target)
    .mutation(async ({ ctx, input }) => {
      const candidate = await settlePetition(ctx.actor, ctx.membership, input.playerId, true)
      return done(`Przyjąłeś do klanu gracza ${playerTag(candidate)}.`)
    }),

  refuse: permittedAction('membersAdd')
    .input(target)
    .mutation(async ({ ctx, input }) => {
      const candidate = await settlePetition(ctx.actor, ctx.membership, input.playerId, false)
      return done(`Odrzuciłeś podanie gracza ${playerTag(candidate)}.`)
    }),

  remove: permittedAction('membersDelete')
    .input(target)
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const member = await memberName(tx, membership.tribeId, input.playerId)
      if (member.id === membership.tribe.ownerId) fail('Nie możesz usunąć przywódcy klanu.')
      await removeMember(tx, member.id)
      await notifyTribe(
        tx,
        membership.tribeId,
        'membersDelete',
        `Gracz ${playerTag(actor)} usunął gracza ${playerTag(member)} z klanu.`,
      )
      await addLog(tx, member.id, `Usunięto cię z klanu ${tribeLink(membership.tribe)}.`, 'tribe')
      return done('Gracz został usunięty z klanu.')
    }),

  setRank: permittedAction('rankSet')
    .input(target.extend({ rankId: rules.id.nullable() }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const member = await memberName(tx, membership.tribeId, input.playerId)
      const rank = input.rankId === null ? null : await ownRank(tx, membership.tribeId, input.rankId)
      await tx.update(tribeMembers).set({ rankId: input.rankId }).where(eq(tribeMembers.playerId, member.id))
      await notifyTribe(
        tx,
        membership.tribeId,
        'rankSet',
        rank
          ? `Gracz ${playerTag(actor)} ustawił graczowi ${playerTag(member)} rangę ${escapeBBCode(rank.name)}.`
          : `Gracz ${playerTag(actor)} odebrał rangę graczowi ${playerTag(member)}.`,
      )
      return done(rank ? 'Nadałeś rangę graczowi.' : 'Odebrałeś rangę graczowi.')
    }),
})

export async function ownRank(tx: Tx, tribeId: number, rankId: number) {
  const [rank] = await tx
    .select()
    .from(tribeRanks)
    .where(and(eq(tribeRanks.id, rankId), eq(tribeRanks.tribeId, tribeId)))
    .for('update')
  return must(rank, 'Nie ma takiej rangi w twoim klanie.')
}
