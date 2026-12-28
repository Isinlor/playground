import {
  ASTRAL,
  ASTRAL_COMPONENT_KINDS,
  ASTRAL_MACHINE,
  ASTRAL_PLAN_KINDS,
  type AstralComponentKind,
  type AstralKind,
  astralLabel,
  astralMachinePercent,
  isAstralPlanKind,
  playerTag,
  rules,
  TRIBE_SAFE_COSTS,
} from '@orodlin/shared'
import { and, eq, inArray, sql } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addAstral, addAstralPlan, type Owner, takeAstral, takeAstralPlan } from '../../core/inventory.ts'
import { addLog } from '../../core/log.ts'
import { astralPieces, astralPlans } from '../../core/schema.ts'
import { getSetting } from '../../core/settings.ts'
import { done, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { buildingAction, buildingPage, type Membership } from './access.ts'
import { tribeAstral } from './schema.ts'
import { notifyTribe, tribeSafeLevel } from './service.ts'
import { payFromTribe } from './stock.ts'
import { anyPlayer } from './stores.ts'

const NOT_ENOUGH = 'Nie posiadasz takiej ilości!'
const TRIBE_NOT_ENOUGH = 'Klan nie posiada takiej ilości!'
const NO_COMPONENTS = 'Klan nie może budować astralnej machiny, ponieważ brakuje mu komponentów!'
const ALREADY_BUILT = 'Klan nie może budować astralnej machiny, ponieważ została ona już wybudowana!'

const tier = z.number().int().min(0).max(6)
const planKey = z.object({ kind: z.enum(ASTRAL_PLAN_KINDS), tier })
const pieceKey = z
  .object({
    kind: z.enum([...ASTRAL_PLAN_KINDS, ...ASTRAL_COMPONENT_KINDS]),
    tier,
    piece: z.number().int().min(0).max(14).default(0),
  })
  .refine(({ kind, tier, piece }) => tier < ASTRAL[kind].names.length && piece < ASTRAL[kind].pieces, {
    error: 'Nie ma takiego elementu astralnego.',
  })
const amount = { amount: rules.amount }

async function belongings(tx: Executor, owner: Owner) {
  const piecesOf =
    'ownerId' in owner ? eq(astralPieces.ownerId, owner.ownerId) : eq(astralPieces.tribeId, owner.tribeId)
  const plansOf =
    'ownerId' in owner ? eq(astralPlans.ownerId, owner.ownerId) : eq(astralPlans.tribeId, owner.tribeId)
  return {
    pieces: await tx
      .select({
        kind: astralPieces.kind,
        tier: astralPieces.tier,
        piece: astralPieces.piece,
        amount: astralPieces.amount,
      })
      .from(astralPieces)
      .where(piecesOf),
    plans: await tx
      .select({ kind: astralPlans.kind, tier: astralPlans.tier, amount: astralPlans.amount })
      .from(astralPlans)
      .where(plansOf),
  }
}

/**
 * Sprawdza komplet komponentów machiny. Dzieje się to tylko przy wpłacie i wydaniu elementów, więc
 * raz zebrany komplet pozwala budować dalej, nawet gdy część zabierze złodziej albo wróg.
 */
async function checkMachineComponents(tx: Tx, tribeId: number): Promise<void> {
  const owned = await tx
    .select()
    .from(astralPieces)
    .where(and(eq(astralPieces.tribeId, tribeId), inArray(astralPieces.kind, [...ASTRAL_COMPONENT_KINDS])))
  const amountOf = (kind: AstralKind, tier: number) =>
    owned.find((row) => row.kind === kind && row.tier === tier)?.amount ?? 0
  const machineReady = ASTRAL_COMPONENT_KINDS.every((kind: AstralComponentKind) =>
    ASTRAL_MACHINE.components[kind].every((needed, tier) => amountOf(kind, tier) >= needed),
  )
  await tx
    .insert(tribeAstral)
    .values({ tribeId, machineReady })
    .onConflictDoUpdate({ target: tribeAstral.tribeId, set: { machineReady } })
}

async function machineOf(tx: Executor, tribeId: number) {
  const [row] = await tx.select().from(tribeAstral).where(eq(tribeAstral.tribeId, tribeId))
  return {
    used: row?.machineUsed ?? 0,
    directed: row?.machineDirected ?? 0,
    obstacle:
      (await getSetting(tx, 'astralTribeId')) !== null
        ? ALREADY_BUILT
        : row?.machineReady
          ? null
          : NO_COMPONENTS,
  }
}

/** Darowizna klanowicza: powiadamia opiekunów magazynu astralnego. */
async function recordDonation(actor: Actor, membership: Membership, what: string) {
  await notifyTribe(
    actor.tx,
    membership.tribeId,
    'astral',
    `Gracz ${playerTag(actor)} dodał do astralnego skarbca klanu: ${what}.`,
  )
  return done(`Dodałeś do astralnego skarbca klanu: ${what}.`)
}

/** Wydanie elementu graczowi: wie o tym odbiorca, przywódca i opiekunowie magazynu. */
async function recordGift(
  actor: Actor,
  membership: Membership,
  to: { id: number; name: string },
  what: string,
) {
  await addLog(actor.tx, to.id, `Dostałeś z klanu: ${what}.`, 'tribe')
  await notifyTribe(
    actor.tx,
    membership.tribeId,
    'astral',
    `Gracz ${playerTag(actor)} przekazał z astralnego skarbca graczowi ${playerTag(to)}: ${what}.`,
    { alsoTo: membership.tribe.ownerId },
  )
  return done(`Przekazałeś graczowi ${playerTag(to)}: ${what}.`)
}

const pieceName = (key: { kind: AstralKind; tier: number; piece: number }, count: number): string =>
  `${isAstralPlanKind(key.kind) ? 'fragment' : 'komponent'} [b]${astralLabel(key.kind, key.tier, key.piece)}[/b], ${count} szt.`
const planName = (key: { kind: AstralKind; tier: number }, count: number): string =>
  `kompletny plan [b]${astralLabel(key.kind, key.tier)}[/b], ${count} szt.`

const HOARDS = {
  pieces: { kinds: ASTRAL_PLAN_KINDS, label: 'wszystkie swoje fragmenty planów' },
  components: { kinds: ASTRAL_COMPONENT_KINDS, label: 'wszystkie swoje gotowe komponenty' },
} as const

async function moveAllPieces(
  tx: Tx,
  from: Owner & { ownerId: number },
  to: Owner,
  kinds: readonly AstralKind[],
) {
  const rows = await tx
    .delete(astralPieces)
    .where(and(eq(astralPieces.ownerId, from.ownerId), inArray(astralPieces.kind, [...kinds])))
    .returning()
  for (const { kind, tier, piece, amount } of rows) await addAstral(tx, to, { kind, tier, piece }, amount)
  return rows.length
}
async function moveAllPlans(tx: Tx, from: Owner & { ownerId: number }, to: Owner) {
  const rows = await tx.delete(astralPlans).where(eq(astralPlans.ownerId, from.ownerId)).returning()
  for (const { kind, tier, amount } of rows) await addAstralPlan(tx, to, { kind, tier }, amount)
  return rows.length
}

const act = buildingAction('astralwarehouse')

/** Magazyn astralny klanu, jego sejf i budowa astralnej machiny. */
export const astralRouter = router({
  overview: buildingPage('astralwarehouse').query(async ({ ctx }) => {
    const { membership, db, me } = ctx
    const { tribeId } = membership
    const machine = await machineOf(db, tribeId)
    const level = await tribeSafeLevel(db, tribeId)
    return {
      canManage: membership.can('astral'),
      tribe: await belongings(db, { tribeId }),
      mine: await belongings(db, { ownerId: me.id }),
      safe: { level, next: TRIBE_SAFE_COSTS[level] ?? null },
      machine: { ...machine, percent: astralMachinePercent(machine.used) },
      energy: me.energy,
    }
  }),

  merge: act.input(planKey).mutation(async ({ ctx, input }) => {
    ctx.membership.require('astral')
    const owner = { tribeId: ctx.membership.tribeId }
    for (let piece = 0; piece < ASTRAL[input.kind].pieces; piece++) {
      if (!(await takeAstral(ctx.tx, owner, { ...input, piece }))) {
        fail('Klan nie ma wszystkich fragmentów.')
      }
    }
    await addAstralPlan(ctx.tx, owner, input)
    return done(`Skompletowałeś plan: ${astralLabel(input.kind, input.tier)}.`)
  }),

  donate: act.input(z.intersection(pieceKey, z.object(amount))).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const { amount, ...key } = input
    if (!(await takeAstral(tx, { ownerId: actor.id }, key, amount))) fail(NOT_ENOUGH)
    await addAstral(tx, { tribeId: membership.tribeId }, key, amount)
    await checkMachineComponents(tx, membership.tribeId)
    return recordDonation(actor, membership, pieceName(key, amount))
  }),

  donatePlan: act.input(planKey.extend(amount)).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const { amount, ...key } = input
    if (!(await takeAstralPlan(tx, { ownerId: actor.id }, key, amount))) fail(NOT_ENOUGH)
    await addAstralPlan(tx, { tribeId: membership.tribeId }, key, amount)
    return recordDonation(actor, membership, planName(key, amount))
  }),

  donateAll: act
    .input(z.object({ what: z.enum(['pieces', 'plans', 'components']) }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      const from = { ownerId: actor.id }
      const to = { tribeId: membership.tribeId }
      const moved =
        input.what === 'plans'
          ? await moveAllPlans(tx, from, to)
          : await moveAllPieces(tx, from, to, HOARDS[input.what].kinds)
      if (!moved) fail('Nie masz nic do przekazania!')
      if (input.what !== 'plans') await checkMachineComponents(tx, membership.tribeId)
      const label = input.what === 'plans' ? 'wszystkie swoje kompletne plany' : HOARDS[input.what].label
      return recordDonation(actor, membership, label)
    }),

  give: act
    .input(z.intersection(pieceKey, z.object({ ...amount, playerId: rules.id })))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx, membership } = ctx
      membership.require('astral')
      const { amount, playerId, ...key } = input
      const to = await anyPlayer(tx, playerId)
      if (!(await takeAstral(tx, { tribeId: membership.tribeId }, key, amount))) fail(TRIBE_NOT_ENOUGH)
      await addAstral(tx, { ownerId: to.id }, key, amount)
      await checkMachineComponents(tx, membership.tribeId)
      return recordGift(actor, membership, to, pieceName(key, amount))
    }),

  givePlan: act.input(planKey.extend({ ...amount, playerId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    membership.require('astral')
    const { amount, playerId, ...key } = input
    const to = await anyPlayer(tx, playerId)
    if (!(await takeAstralPlan(tx, { tribeId: membership.tribeId }, key, amount))) fail(TRIBE_NOT_ENOUGH)
    await addAstralPlan(tx, { ownerId: to.id }, key, amount)
    return recordGift(actor, membership, to, planName(key, amount))
  }),

  upgradeSafe: act.mutation(async ({ ctx }) => {
    const { tx, membership } = ctx
    membership.require('astral')
    const { tribeId } = membership
    const level = await tribeSafeLevel(tx, tribeId)
    const cost = TRIBE_SAFE_COSTS[level]
    if (!cost) return fail('Nie możesz rozbudować sejfu, ponieważ już osiągnąłeś maksymalny jego poziom!')
    await payFromTribe(tx, tribeId, cost, 'Klan nie ma dość złota lub surowców na rozbudowę sejfu.')
    await tx
      .insert(tribeAstral)
      .values({ tribeId, safeLevel: level + 1 })
      .onConflictDoUpdate({ target: tribeAstral.tribeId, set: { safeLevel: level + 1 } })
    return done(`Rozbudowałeś klanowy sejf na astralne komponenty do poziomu ${level + 1}.`)
  }),

  /** Energia trafia do machiny dopiero przy głównym resecie. */
  buildMachine: act.input(z.object({ energy: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx, membership } = ctx
    const { tribeId } = membership
    const { used, directed, obstacle } = await machineOf(tx, tribeId)
    if (obstacle) fail(obstacle)
    if (directed + input.energy > ASTRAL_MACHINE.dailyEnergy) {
      fail('W sumie klan nie może przeznaczyć więcej niż 1000 energii w ciągu jednego dnia!')
    }
    if (used + directed + input.energy > ASTRAL_MACHINE.energy) {
      fail('Nie możesz przeznaczyć więcej energii niż potrzeba!')
    }
    await actor.spendEnergy(input.energy, 'Nie masz tyle energii!')
    await tx
      .insert(tribeAstral)
      .values({ tribeId, machineDirected: input.energy })
      .onConflictDoUpdate({
        target: tribeAstral.tribeId,
        set: { machineDirected: sql`${tribeAstral.machineDirected} + ${input.energy}` },
      })
    return done(`Przeznaczyłeś na budowę astralnej machiny ${input.energy} energii.`)
  }),
})
