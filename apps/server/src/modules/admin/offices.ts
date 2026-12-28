import { type Permission, rules } from '@orodlin/shared'
import { count, desc, isNotNull, isNull } from 'drizzle-orm'
import { z } from 'zod'
import { fail, forbid } from '../../core/errors.ts'
import { grantRole, mainRole } from '../../core/permissions.ts'
import { getSettings } from '../../core/settings.ts'
import { done, page, router } from '../../core/trpc.ts'
import { gossip } from '../news/schema.ts'
import { latestUpdates } from '../news/service.ts'
import { characterVerifications } from '../players/schema.ts'
import { dropVerification, listVerifications, takeVerification } from '../players/service.ts'
import { record, staffAction, staffPage, subordinate } from './access.ts'
import { revokeRole } from './ranks.ts'

/** Panele władz i uprawnienie, które do każdego wpuszcza. */
const PANELS = {
  administration: 'adminStuff',
  prince: 'princeStuff',
  gamemaster: 'gamemasterStuff',
  technical: 'techStuff',
} as const satisfies Record<string, Permission>

/** Rangi, którymi zarządza sędzia. Awans na nie i powrót do mieszczan dotyczy tylko ludzi sądu. */
const RESIDENT = 2
const JUDGE = 8
const COURT_RANKS = { resident: RESIDENT, lawyer: 9, juror: 10 } as const
type CourtRank = keyof typeof COURT_RANKS
const RANK_LABELS: Record<CourtRank, string> = {
  resident: 'Mieszkaniec',
  lawyer: 'Prawnik',
  juror: 'Ławnik',
}
const COURT_RANK_KEYS = Object.keys(COURT_RANKS) as [CourtRank, ...CourtRank[]]
const COURT_ROLES: number[] = [JUDGE, COURT_RANKS.lawyer, COURT_RANKS.juror]

const byRequest = z.object({ id: rules.id })
const master = staffAction('characterAccept')

export const officesRouter = router({
  /** Strona powitalna panelu: ile spraw czeka i czy gra jest otwarta. */
  panel: staffPage(Object.values(PANELS))
    .input(z.object({ name: z.enum(Object.keys(PANELS) as [keyof typeof PANELS]) }))
    .query(async ({ ctx, input }) => {
      if (!ctx.permissions.has(PANELS[input.name])) forbid('Nie masz uprawnień, by tu wejść.')
      const [requests] = await ctx.db
        .select({ pending: count() })
        .from(characterVerifications)
        .where(isNull(characterVerifications.decidedAt))
      const [rumours] = await ctx.db
        .select({ waiting: count() })
        .from(gossip)
        .where(isNull(gossip.acceptedAt))
      return {
        ...(await getSettings(ctx.db, 'closedByAdmin', 'closedByTech', 'registrationOpen')),
        waitingGossip: rumours!.waiting,
        pendingVerifications: requests!.pending,
      }
    }),

  // --- sędzia --------------------------------------------------------------------------
  setCourtRank: staffAction('judgeStuff', 'playerId')
    .input(z.object({ playerId: rules.id, rank: z.enum(COURT_RANK_KEYS, { error: 'Wybierz rangę' }) }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const player = await subordinate(ctx, input.playerId)
      const current = await mainRole(tx, player.id, player.row.gender)
      if (current && current.id !== RESIDENT && !COURT_ROLES.includes(current.id)) {
        fail('Sędzia rozporządza tylko rangami mieszkańców, prawników, ławników i sędziów.')
      }
      const rank = COURT_RANKS[input.rank]
      if (current?.id === rank) fail('Ten gracz ma już taką rangę.')
      for (const role of COURT_ROLES) if (role !== rank) await revokeRole(tx, player.id, role)
      await grantRole(tx, player.id, rank, true)
      const label = RANK_LABELS[input.rank]
      await record(ctx, `Ranga sądowa: ${label}.`, player.id)
      return done(`${actor.gendered('Dodałeś', 'Dodałaś')} ID ${player.id} jako ${label}.`)
    }),

  // --- mistrz gry ----------------------------------------------------------------------
  verifications: staffPage('characterAccept').query(({ ctx }) => listVerifications(ctx.db)),

  takeVerification: master.input(byRequest).mutation(async ({ ctx, input }) => {
    if (!(await takeVerification(ctx.tx, input.id, ctx.actor.id)))
      fail('Zgłoszenie nie mogło zostać przejęte.')
    return done('Zgłoszenie przejęte.')
  }),

  dropVerification: master.input(byRequest).mutation(async ({ ctx, input }) => {
    if (!(await dropVerification(ctx.tx, input.id, ctx.actor.id))) {
      fail('Rezygnacja nie mogła zostać przeprowadzona.')
    }
    return done('Rezygnacja przebiegła pomyślnie.')
  }),

  // --- strona startowa -----------------------------------------------------------------
  /** Najświeższa wieść i plotka, które wita gracza strona „Start”. */
  start: page.query(async ({ ctx }) => {
    const [update] = await latestUpdates(ctx.db, 1)
    const [rumour] = await ctx.db
      .select({ id: gossip.id, title: gossip.title, body: gossip.body })
      .from(gossip)
      .where(isNotNull(gossip.publishedAt))
      .orderBy(desc(gossip.publishedAt))
      .limit(1)
    return {
      update: update ? { id: update.id, title: update.title, body: update.body } : null,
      gossip: rumour ?? null,
    }
  }),
})
