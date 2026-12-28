import { TRIBE_BUILDINGS, type TribeBuildingType, type TribePermission } from '@orodlin/shared'
import { and, eq, gt } from 'drizzle-orm'
import { fail, forbid, must } from '../../core/errors.ts'
import { type Tribe, tribeBuildings, tribeMembers, tribeRanks, tribes } from '../../core/schema.ts'
import { action, page } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'

type Member = typeof tribeMembers.$inferSelect
export type Rank = typeof tribeRanks.$inferSelect

export const NO_TRIBE = 'Nie należysz do żadnego klanu.'

/** Klanowicz i to, na co pozwala mu ranga. */
export class Membership {
  constructor(
    readonly tribe: Tribe,
    readonly member: Member,
    readonly rank: Rank | null,
  ) {}
  get tribeId(): number {
    return this.tribe.id
  }
  get isLeader(): boolean {
    return this.tribe.ownerId === this.member.playerId
  }
  can(permission: TribePermission): boolean {
    return this.isLeader || this.rank?.permissions[permission] !== undefined
  }
  require(permission: TribePermission): void {
    if (!this.can(permission)) forbid('Nie masz uprawnień do wykonania tej akcji.')
  }
}

async function loadMembership(tx: Executor, playerId: number): Promise<Membership> {
  const [row] = await tx
    .select({ tribe: tribes, member: tribeMembers, rank: tribeRanks })
    .from(tribeMembers)
    .innerJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
    .leftJoin(tribeRanks, eq(tribeRanks.id, tribeMembers.rankId))
    .where(and(eq(tribeMembers.playerId, playerId), eq(tribeMembers.active, true)))
  const found = must(row, NO_TRIBE)
  return new Membership(found.tribe, found.member, found.rank)
}

/** Jak wyżej, ale z blokadą wiersza klanu: działania jednego klanu wykonują się po kolei. */
export async function lockMembership(tx: Executor, playerId: number): Promise<Membership> {
  const { tribeId } = await loadMembership(tx, playerId)
  await tx.select({ id: tribes.id }).from(tribes).where(eq(tribes.id, tribeId)).for('update')
  return loadMembership(tx, playerId)
}

/** Siedziby klanów stoją w obu miastach, ale nie w Pirackiej Przystani. */
export const AT_TRIBES = { at: ['altara', 'ardulith'] } as const

export const tribesPage = page.meta(AT_TRIBES)
export const tribesAction = action.meta(AT_TRIBES)

/** Strony i akcje dostępne z każdego miejsca, byle dla klanowicza (forum). */
export const anywhereMemberPage = page.use(async ({ ctx, next }) =>
  next({ ctx: { membership: await loadMembership(ctx.db, ctx.me.id) } }),
)
export const anywhereMemberAction = action.use(async ({ ctx, next }) =>
  next({ ctx: { membership: await lockMembership(ctx.tx, ctx.actor.id) } }),
)
export const memberPage = anywhereMemberPage.meta(AT_TRIBES)
export const memberAction = anywhereMemberAction.meta(AT_TRIBES)

export const permittedPage = (permission: TribePermission) =>
  memberPage.use(({ ctx, next }) => {
    ctx.membership.require(permission)
    return next()
  })
export const permittedAction = (permission: TribePermission) =>
  memberAction.use(({ ctx, next }) => {
    ctx.membership.require(permission)
    return next()
  })

/** Poziom budynku; trwająca rozbudowa nie wyłącza tego, co już stoi. */
export async function buildingLevel(tx: Executor, tribeId: number, type: TribeBuildingType): Promise<number> {
  const [row] = await tx
    .select({ amount: tribeBuildings.amount })
    .from(tribeBuildings)
    .where(
      and(eq(tribeBuildings.tribeId, tribeId), eq(tribeBuildings.type, type), gt(tribeBuildings.amount, 0)),
    )
  return row?.amount ?? 0
}
async function requireBuilding(tx: Executor, tribeId: number, type: TribeBuildingType): Promise<number> {
  const level = await buildingLevel(tx, tribeId, type)
  if (!level) fail(`Twój klan nie wybudował jeszcze tego budynku: ${TRIBE_BUILDINGS[type].label}.`)
  return level
}

/** Wnętrze budynku: każdy klanowicz może wejść, o ile budynek stoi. */
export const buildingPage = (type: TribeBuildingType) =>
  memberPage.use(async ({ ctx, next }) =>
    next({ ctx: { buildingLevel: await requireBuilding(ctx.db, ctx.membership.tribeId, type) } }),
  )
export const buildingAction = (type: TribeBuildingType) =>
  memberAction.use(async ({ ctx, next }) =>
    next({ ctx: { buildingLevel: await requireBuilding(ctx.tx, ctx.membership.tribeId, type) } }),
  )
