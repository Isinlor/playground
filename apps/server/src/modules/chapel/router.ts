import { type Permission, playerTag, plural, rules } from '@orodlin/shared'
import { and, count, desc, eq, gt, isNotNull, isNull, or, sql } from 'drizzle-orm'
import { z } from 'zod'
import { type Actor, lockPlayer } from '../../core/actor.ts'
import { censor } from '../../core/censor.ts'
import { fail, forbid, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { playersWith } from '../../core/permissions.ts'
import { DEAD_SOUL, playerRefs, withAuthors } from '../../core/player-ref.ts'
import { players } from '../../core/schema.ts'
import { getSetting, setSetting } from '../../core/settings.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import {
  brokenEngagements,
  CHAPEL_ROOMS,
  type ChapelRoom,
  chapelBans,
  chapelGuests,
  chapelInvitations,
  chapelMessages,
  type Marriage,
  marriages,
} from './schema.ts'
import { isWidowed, relationshipOf } from './service.ts'

/** Porządku pilnuje i w sprawach kaplicy przemawia. */
const INQUISITOR = 'Inkwizytor'
const LAST_MESSAGES = 30
const PRESENCE_MS = 30_000
/** Zaproszenie do kaplicy wygasa przy najbliższym resecie. */
const INVITATION_RESETS = 1

/** Do kaplicy wchodzą tylko ci, którzy biorą udział w fabule; dotyczy to także jej opiekunów. */
const VISITORS: Permission = 'viewFable'
const believer = page.meta({ can: VISITORS })
const believerAction = action.meta({ can: VISITORS })
const priest = action.meta({ can: 'priestStuff' })
/** Ceremonii pilnują kapłani i karczmarze. */
const keeper = action.meta({ can: ['priestStuff', 'innkeeperStuff'] })
const byId = z.object({ id: rules.id })

const engaged = and(isNotNull(marriages.confirmedAt), isNull(marriages.marriedAt))
const weddingDate = new Intl.DateTimeFormat('pl-PL', {
  dateStyle: 'long',
  timeStyle: 'short',
  timeZone: 'Europe/Warsaw',
})

async function withCouples<T extends { proposerId: number; partnerId: number }>(tx: Executor, rows: T[]) {
  const refs = await playerRefs(
    tx,
    rows.flatMap((row) => [row.proposerId, row.partnerId]),
  )
  return rows.map((row) => ({
    ...row,
    proposer: refs.get(row.proposerId) ?? DEAD_SOUL,
    partner: refs.get(row.partnerId) ?? DEAD_SOUL,
  }))
}
async function lockCouple(tx: Tx, id: number): Promise<Marriage> {
  const [couple] = await tx
    .select()
    .from(marriages)
    .where(and(eq(marriages.id, id), engaged))
    .for('update')
  return must(couple, 'Taka para nie istnieje.')
}
const bothOf = (couple: Marriage) => [couple.proposerId, couple.partnerId]

const speakAs = (tx: Tx, room: ChapelRoom, voice: string, body: string) =>
  tx.insert(chapelMessages).values({ room, voice, body })

async function openCeremony(tx: Executor) {
  const id = await getSetting(tx, 'currentMarriage')
  const [couple] = id === null ? [] : await tx.select().from(marriages).where(eq(marriages.id, id))
  return couple ?? null
}
const requireCeremony = async (tx: Executor) =>
  (await openCeremony(tx)) ?? fail('W tej chwili nie odbywa się żadna ceremonia.')

async function isInvited(tx: Executor, playerId: number): Promise<boolean> {
  const [row] = await tx.select().from(chapelInvitations).where(eq(chapelInvitations.playerId, playerId))
  return row !== undefined
}
async function banOf(tx: Executor, playerId: number): Promise<number> {
  const [row] = await tx.select().from(chapelBans).where(eq(chapelBans.playerId, playerId))
  return row?.resets ?? 0
}

export const chapelRouter = router({
  overview: believer.query(async ({ ctx }) => {
    const { db, me } = ctx
    const mine = await relationshipOf(db, me.id)
    const proposals = await db
      .select()
      .from(marriages)
      .where(and(eq(marriages.partnerId, me.id), isNull(marriages.confirmedAt)))
    const upcoming = await db
      .select()
      .from(marriages)
      .where(and(engaged, gt(marriages.weddingAt, new Date())))
      .orderBy(marriages.weddingAt)
    return {
      mine: mine ? (await withCouples(db, [mine]))[0]! : null,
      proposals: await withCouples(db, proposals),
      upcoming: await withCouples(db, upcoming),
      ceremony: (await openCeremony(db)) !== null,
      isPriest: ctx.permissions.has('priestStuff'),
    }
  }),

  /** Oświadczyny. Gdy wybrana osoba już wcześniej oświadczyła się graczowi, potwierdzają narzeczeństwo. */
  propose: believerAction
    .input(z.object({ playerId: z.number({ error: 'Wskaż gracza' }).int().positive() }))
    .mutation(async ({ ctx, input }) => {
      const { tx, actor } = ctx
      if (input.playerId === actor.id) fail('Nie możesz oświadczyć się samemu sobie.')
      const chosen = await lockPlayer(tx, input.playerId, 'Nie istnieje nikt o podanym ID.')
      if (chosen.row.gender === actor.row.gender) {
        fail('Ten gracz jest tej samej płci co Ty! Upewnij się, że ID jest poprawne.')
      }
      const taken = 'lub planujesz ślub z kimś innym.'
      if ((await relationshipOf(tx, actor.id)) || (await isWidowed(tx, actor.id))) {
        fail(`Nie można zgłosić ślubu, ponieważ masz już ${actor.gendered('żonę', 'męża')} ${taken}`)
      }
      const theirs = await relationshipOf(tx, chosen.id)
      if (theirs ? theirs.partnerId !== actor.id : await isWidowed(tx, chosen.id)) {
        fail(`Nie można zgłosić ślubu, ponieważ ${chosen.name} planuje już ślub z kimś innym.`)
      }
      if (!theirs) {
        await tx.insert(marriages).values({ proposerId: actor.id, partnerId: chosen.id })
        return done('Twoje zgłoszenie zostało dodane. Teraz musi zostać potwierdzone przez drugą osobę.')
      }
      await tx.update(marriages).set({ confirmedAt: new Date() }).where(eq(marriages.id, theirs.id))
      await tellFiance(actor, chosen)
      await tellFiance(chosen, actor)
      for (const id of await playersWith(tx, 'priestStuff')) {
        await addLog(
          tx,
          id,
          `Nowa para zgłosiła się do ślubu: ${playerTag(chosen)} oraz ${playerTag(actor)}.`,
        )
      }
      return done(
        'Wasze narzeczeństwo zostało oficjalnie potwierdzone. Wkrótce zgłosi się do was kapłan w celu ustalenia terminu ślubu.',
      )
    }),

  cancel: believerAction.mutation(async ({ ctx }) => {
    const { tx, actor } = ctx
    const mine = must(await relationshipOf(tx, actor.id), 'Nie masz czego odwoływać.')
    if (mine.marriedAt) fail('Małżeństwa zawartego w kaplicy nie da się odwołać.')
    await tx.delete(marriages).where(eq(marriages.id, mine.id))
    if (mine.confirmedAt) {
      const abandoned = mine.proposerId === actor.id ? mine.partnerId : mine.proposerId
      const withdrew = actor.gendered('wycofał', 'wycofała')
      await addLog(tx, abandoned, `${playerTag(actor)} ${withdrew} swoje oświadczyny.`)
    }
    // Zerwanie zapisuje się na koncie obu osób, nawet gdy wybrana jeszcze nie odpowiedziała na oświadczyny.
    await tx
      .insert(brokenEngagements)
      .values(bothOf(mine).map((playerId) => ({ playerId, count: 1 })))
      .onConflictDoUpdate({
        target: brokenEngagements.playerId,
        set: { count: sql`${brokenEngagements.count} + 1` },
      })
    return done(`${actor.gendered('Odwołałeś', 'Odwołałaś')} swoje oświadczyny.`)
  }),

  // --- panel kapłana -------------------------------------------------------------------
  couples: page
    .meta({ can: 'priestStuff' })
    .query(async ({ ctx }) =>
      withCouples(
        ctx.db,
        await ctx.db.select().from(marriages).where(engaged).orderBy(marriages.weddingAt, marriages.id),
      ),
    ),

  setDate: priest
    .input(z.object({ id: rules.id, weddingAt: z.iso.datetime({ error: 'Podaj datę i godzinę ślubu' }) }))
    .mutation(async ({ ctx, input }) => {
      const couple = await lockCouple(ctx.tx, input.id)
      const weddingAt = new Date(input.weddingAt)
      await ctx.tx.update(marriages).set({ weddingAt }).where(eq(marriages.id, couple.id))
      const news = `Data twojego ślubu została ustalona na: ${weddingDate.format(weddingAt)}.`
      for (const id of bothOf(couple)) await addLog(ctx.tx, id, news)
      return done('Data ślubu została ustalona.')
    }),

  removeCouple: priest.input(byId).mutation(async ({ ctx, input }) => {
    const couple = await lockCouple(ctx.tx, input.id)
    await ctx.tx.delete(marriages).where(eq(marriages.id, couple.id))
    for (const id of bothOf(couple)) {
      await addLog(ctx.tx, id, `Twój ślub został odwołany przez ${playerTag(ctx.actor)}.`)
    }
    return done('Wpis został pomyślnie usunięty.')
  }),

  startCeremony: priest.input(byId).mutation(async ({ ctx, input }) => {
    const couple = await lockCouple(ctx.tx, input.id)
    await setSetting(ctx.tx, 'currentMarriage', couple.id)
    return done('Ceremonia rozpoczęta.', { goto: '/kaplica/ceremonia' })
  }),

  // --- ceremonia -----------------------------------------------------------------------
  ceremony: believer.query(async ({ ctx }) => {
    const { db, me, permissions } = ctx
    const couple = await requireCeremony(db)
    const isPriest = permissions.has('priestStuff')
    const visible = or(
      isNull(chapelMessages.recipientId),
      eq(chapelMessages.recipientId, me.id),
      eq(chapelMessages.authorId, me.id),
    )
    const rooms = await Promise.all(
      CHAPEL_ROOMS.map(async (room) => {
        const here = and(eq(chapelMessages.room, room), visible)
        const [total] = await db.select({ count: count() }).from(chapelMessages).where(here)
        const latest = await db
          .select()
          .from(chapelMessages)
          .where(here)
          .orderBy(desc(chapelMessages.id))
          .limit(LAST_MESSAGES)
        const recipients = await playerRefs(
          db,
          latest.map((message) => message.recipientId),
        )
        const messages = (await withAuthors(db, latest.reverse())).map((message) => ({
          id: message.id,
          author: message.voice === null ? message.author : { ...DEAD_SOUL, name: message.voice },
          recipient: recipients.get(message.recipientId ?? 0) ?? null,
          body: message.body,
          createdAt: message.createdAt,
        }))
        return { room, total: total!.count, messages }
      }),
    )
    const present = await db
      .select({ id: chapelGuests.playerId })
      .from(chapelGuests)
      .where(gt(chapelGuests.seenAt, new Date(Date.now() - PRESENCE_MS)))
    const guests = await playerRefs(
      db,
      present.map((guest) => guest.id),
    )
    const invited = await db.select({ id: chapelInvitations.playerId }).from(chapelInvitations)
    const banned = await db.select().from(chapelBans)
    const refs = await playerRefs(
      db,
      [...invited, ...banned.map((ban) => ({ id: ban.playerId }))].map((row) => row.id),
    )
    return {
      couple: (await withCouples(db, [couple]))[0]!,
      rooms,
      guests: [...guests.values()],
      invited: invited.map((row) => refs.get(row.id)!),
      banned: banned.map((ban) => ({ ...refs.get(ban.playerId)!, resets: ban.resets })),
      maySpeakInside: isPriest || invited.some((row) => row.id === me.id),
      bannedFor: banned.find((ban) => ban.playerId === me.id)?.resets ?? 0,
      isKeeper: isPriest || permissions.has('innkeeperStuff'),
    }
  }),

  /** Odnawiana co kilkanaście sekund obecność na ceremonii. */
  attend: action.meta({ can: VISITORS, during: '*' }).mutation(async ({ ctx }) => {
    const seenAt = new Date()
    await ctx.tx
      .insert(chapelGuests)
      .values({ playerId: ctx.actor.id, seenAt })
      .onConflictDoUpdate({ target: chapelGuests.playerId, set: { seenAt } })
    return done('Bierzesz udział w ceremonii.')
  }),

  say: action
    .meta({ can: VISITORS, during: '*' })
    .input(
      z.object({
        room: z.enum(CHAPEL_ROOMS),
        body: rules.text(1000, 'Wiadomość'),
        /** Szept do wybranej osoby. */
        recipientId: z.number().int().positive('Wskaż, komu szepczesz').nullable(),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { tx, actor, permissions } = ctx
      await requireCeremony(tx)
      if (input.room === 'inside') {
        const maySpeak = permissions.has('priestStuff') || (await isInvited(tx, actor.id))
        if (!maySpeak) forbid('Nie możesz pisać w kaplicy, ponieważ nikt Cię do niej nie zaprosił.')
      } else {
        const resets = await banOf(tx, actor.id)
        if (resets) {
          const left = `${resets} ${plural(resets, 'reset', 'resety', 'resetów')}`
          forbid(`Nie możesz tutaj pisać, ponieważ masz zakaz jeszcze przez ${left}.`)
        }
      }
      if (input.recipientId) {
        const [recipient] = await tx.select().from(players).where(eq(players.id, input.recipientId))
        must(recipient, 'Użytkownik o podanym ID nie istnieje.')
      }
      await tx.insert(chapelMessages).values({
        room: input.room,
        authorId: actor.id,
        recipientId: input.recipientId,
        body: await censor(tx, input.body),
      })
      return done(input.recipientId ? 'Szepczesz na ucho.' : 'Wiadomość wysłana.')
    }),

  /** Nikt poza kapłanem nie mówi w kaplicy bez zaproszenia, nawet para młoda. */
  invite: keeper.input(z.object({ playerId: rules.id })).mutation(async ({ ctx, input }) => {
    const guest = await lockPlayer(ctx.tx, input.playerId, 'Użytkownik o podanym ID nie istnieje.')
    await ctx.tx
      .insert(chapelInvitations)
      .values({ playerId: guest.id, resets: INVITATION_RESETS })
      .onConflictDoNothing()
    return done(`Dostęp przyznany: ${guest.name}.`)
  }),

  dismiss: keeper.input(z.object({ playerId: rules.id })).mutation(async ({ ctx, input }) => {
    const [row] = await ctx.tx
      .delete(chapelInvitations)
      .where(eq(chapelInvitations.playerId, input.playerId))
      .returning()
    must(row, 'Ten gracz nie ma zaproszenia.')
    return done('Dostęp odebrany.')
  }),

  /** Udziela ślubu. Kaplica pozostaje otwarta do najbliższego resetu, żeby goście mogli złożyć życzenia. */
  marry: keeper.mutation(async ({ ctx }) => {
    const { tx } = ctx
    const couple = await requireCeremony(tx)
    if (couple.marriedAt) fail('Ta para jest już małżeństwem.')
    await tx.update(marriages).set({ marriedAt: new Date() }).where(eq(marriages.id, couple.id))
    const [named] = await withCouples(tx, [couple])
    const both = `${playerTag(named!.proposer)} i ${playerTag(named!.partner)}`
    for (const room of CHAPEL_ROOMS) {
      await speakAs(tx, room, INQUISITOR, `W obliczu bogiń Dintel i Meltis ${both} są odtąd małżeństwem!`)
    }
    return done('Związek małżeński został zawarty.')
  }),

  clear: keeper.input(z.object({ room: z.enum(CHAPEL_ROOMS) })).mutation(async ({ ctx, input }) => {
    await ctx.tx.delete(chapelMessages).where(eq(chapelMessages.room, input.room))
    await speakAs(ctx.tx, input.room, INQUISITOR, 'Kaplica została uprzątnięta.')
    return done('Kaplica została uprzątnięta.')
  }),

  ban: keeper
    .input(
      z.object({
        playerId: z.number({ error: 'Wskaż gracza' }).int().positive(),
        resets: z.number({ error: 'Podaj liczbę resetów' }).int().min(1).max(1000),
        reason: rules.text(200, 'Powód'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { tx, actor } = ctx
      const { playerId, resets, reason } = input
      const banned = await lockPlayer(tx, playerId, 'Użytkownik o podanym ID nie istnieje.')
      await tx
        .insert(chapelBans)
        .values({ playerId, resets })
        .onConflictDoUpdate({ target: chapelBans.playerId, set: { resets } })
      await speakAs(
        tx,
        'outside',
        INQUISITOR,
        `Gracz ${banned.name} został wyrzucony sprzed kaplicy z powodu: ${reason}`,
      )
      await banned.log(
        `Masz zakaz pisania przed kaplicą na ${resets} ${plural(resets, 'reset', 'resety', 'resetów')} z przyczyny: ${reason}. Zablokował Cię: ${playerTag(actor)}.`,
      )
      return done(`Wyrzucono sprzed kaplicy: ${banned.name}.`)
    }),

  unban: keeper.input(z.object({ playerId: rules.id })).mutation(async ({ ctx, input }) => {
    const { tx } = ctx
    const [row] = await tx.delete(chapelBans).where(eq(chapelBans.playerId, input.playerId)).returning()
    must(row, 'Ten gracz nie ma zakazu.')
    await addLog(
      tx,
      input.playerId,
      `Możesz znów rozmawiać przed kaplicą. Zakaz zdjął: ${playerTag(ctx.actor)}.`,
    )
    return done('Zakaz został zdjęty.')
  }),

  /** Głos postaci o wymyślonym imieniu: chóru, posągu bogini, dzwonów. */
  speak: keeper
    .input(
      z.object({
        room: z.enum(CHAPEL_ROOMS),
        voice: rules.text(40, 'Imię postaci'),
        body: rules.text(1000, 'Wiadomość'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      await speakAs(ctx.tx, input.room, input.voice, input.body)
      return done('Wiadomość wysłana.')
    }),
})

async function tellFiance(of: Actor, reader: Actor): Promise<void> {
  const became = of.gendered('został twoim narzeczonym', 'została twoją narzeczoną')
  await reader.log(
    `${playerTag(of)} ${became}. Wkrótce zgłosi się do was kapłan w celu ustalenia terminu ślubu.`,
  )
}
