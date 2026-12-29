import { mysqlRound, rules } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { sendMail } from '../../core/mailer.ts'
import { hashPassword } from '../../core/new-player.ts'
import { players } from '../../core/schema.ts'
import { closeOtherSessions, closeSession, onlineSince } from '../../core/session.ts'
import { action, done, publicAction, publicPage, router } from '../../core/trpc.ts'
import { env } from '../../env.ts'
import { assertEmailFree, confirmPassword, suggestEmail } from '../auth/service.ts'
import { consumeToken, issueToken, peekToken } from '../auth/tokens.ts'
import { deleteCharacter, renamePlayer, resetCharacter } from './service.ts'

const MAX_FREEZE_DAYS = 21
/** Tyle zostaje z cech po rezygnacji z immunitetu. */
const AFTER_IMMUNITY = 0.75
const LINK_HOURS = 24

const settings = action.meta({ incomplete: true })
const currentPassword = z.string().min(1, 'Podaj obecne hasło').max(255)
const token = z.string().min(1).max(100)

/** Tożsamość gracza i los całego konta. */
export const identityRouter = router({
  rename: settings.input(z.object({ name: rules.characterName })).mutation(async ({ ctx, input }) => {
    await renamePlayer(ctx.tx, ctx.actor.id, input.name)
    return done(`Zmieniłeś imię na ${input.name}.`)
  }),

  changePassword: settings
    .input(z.object({ current: currentPassword, password: rules.password }))
    .mutation(async ({ ctx, input }) => {
      const { id, row } = ctx.actor
      await confirmPassword(row, input.current, ctx.req, 'Niepoprawne stare hasło!')
      await ctx.actor.update({ passwordHash: await hashPassword(input.password) })
      await closeOtherSessions(ctx.tx, id, ctx.req)
      return done('Hasło zostało zmienione. Inne urządzenia wylogowaliśmy z gry.')
    }),

  /** Nowy adres zaczyna obowiązywać dopiero po otwarciu odnośnika z listu. */
  requestEmailChange: settings
    .input(z.object({ email: rules.email, password: currentPassword }))
    .mutation(async ({ ctx, input }) => {
      const { id, name, row } = ctx.actor
      const suggestion = suggestEmail(input.email)
      if (suggestion) fail(`Nieprawidłowa domena adresu e-mail. Czy chodziło Ci o: ${suggestion}?`)
      await confirmPassword(row, input.password, ctx.req, 'Niepoprawne hasło!')
      await assertEmailFree(ctx.tx, input.email)
      const link = await issueToken(ctx.tx, 'email', {
        playerId: id,
        data: { email: input.email },
        hours: LINK_HOURS,
      })
      await sendMail({
        to: input.email,
        subject: 'Zmiana adresu e-mail w Orodlinie',
        text:
          `Witaj, ${name}!\n\nDostałeś ten list, ponieważ chcesz zmienić adres e-mail w Orodlinie. ` +
          `Aby aktywować nowy adres, otwórz poniższy odnośnik. Jest ważny przez ${LINK_HOURS} godziny.\n\n` +
          `${env.PUBLIC_URL}/konto/potwierdz-email?token=${link}\n\nJeśli to nie Ty, zignoruj tę wiadomość.`,
      })
      return done(
        'Zmieniasz adres e-mail. Aby dokończyć procedurę, odbierz z nowego adresu wysłany do Ciebie list, a następnie otwórz odnośnik umieszczony w liście. Dopiero wtedy adres zostanie zmieniony.',
      )
    }),

  /** Odnośnik z listu może zostać otwarty w innej przeglądarce, więc nie wymaga logowania. */
  confirmEmailChange: publicAction.input(z.object({ token })).mutation(async ({ ctx, input }) => {
    const { playerId, data } = await consumeToken(ctx.tx, 'email', input.token)
    await assertEmailFree(ctx.tx, data.email!)
    await ctx.tx.update(players).set({ email: data.email! }).where(eq(players.id, playerId!))
    return done('Adres e-mail został zmieniony.', { goto: '/' })
  }),

  requestReset: settings.mutation(async ({ ctx }) => {
    const { id, name, row } = ctx.actor
    const link = await issueToken(ctx.tx, 'reset', { playerId: id, hours: LINK_HOURS })
    await sendMail({
      to: row.email,
      subject: 'Reset postaci w Orodlinie',
      text:
        `Witaj, ${name}!\n\nDostałeś ten list, ponieważ chciałeś zresetować postać. Jeżeli nadal tego pragniesz, ` +
        `otwórz poniższy odnośnik. Jest ważny przez ${LINK_HOURS} godziny.\n\n` +
        `${env.PUBLIC_URL}/konto/reset/potwierdz?token=${link}\n\n` +
        'Jeżeli zmieniłeś zdanie albo ktoś inny zgłosił taką chęć za Ciebie, na tej samej stronie anulujesz prośbę.',
    })
    return done('Na Twoją skrzynkę e-mail został wysłany list z prośbą o potwierdzenie resetu postaci.')
  }),

  /** Czyja postać ma zostać zresetowana; null = odnośnik wygasł. */
  pendingReset: publicPage.input(z.object({ token })).query(async ({ ctx, input }) => {
    const pending = await peekToken(ctx.db, 'reset', input.token)
    if (!pending) return null
    const [player] = await ctx.db
      .select({ name: players.name })
      .from(players)
      .where(eq(players.id, pending.playerId!))
    return player ?? null
  }),

  confirmReset: publicAction.input(z.object({ token })).mutation(async ({ ctx, input }) => {
    const { playerId } = await consumeToken(ctx.tx, 'reset', input.token)
    await resetCharacter(ctx.tx, playerId!, { hard: false })
    return done('Postać została zresetowana.', { goto: '/' })
  }),

  cancelReset: publicAction.input(z.object({ token })).mutation(async ({ ctx, input }) => {
    await consumeToken(ctx.tx, 'reset', input.token)
    return done('Próba resetu została anulowana.', { goto: '/' })
  }),

  takeImmunity: action.mutation(async ({ ctx }) => {
    if (ctx.actor.row.immune) fail('Posiadasz już immunitet!')
    if (ctx.actor.row.class !== 'artisan') fail('Nie jesteś rzemieślnikiem!')
    await ctx.actor.update({ immune: true })
    return done('Od tej chwili posiadasz immunitet.')
  }),

  /** Rezygnacja z opieki władców kosztuje ćwierć każdej z cech. */
  dropImmunity: action.mutation(async ({ ctx }) => {
    const { row } = ctx.actor
    if (!row.immune) fail('Nie posiadasz immunitetu!')
    const weakened = (value: number) => mysqlRound(value * AFTER_IMMUNITY, 3)
    await ctx.actor.update({
      immune: false,
      strength: weakened(row.strength),
      agility: weakened(row.agility),
      intelligence: weakened(row.intelligence),
      willpower: weakened(row.willpower),
      speed: weakened(row.speed),
      endurance: weakened(row.endurance),
    })
    return done('Immunitet został zdjęty.')
  }),

  freeze: settings
    .input(
      z.object({
        days: rules.amount.max(MAX_FREEZE_DAYS, 'Podałeś zbyt długi okres blokady.'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      await ctx.actor.update({ frozenDays: input.days, lastSeenAt: onlineSince() })
      await closeOtherSessions(ctx.tx, ctx.actor.id)
      await closeSession(ctx.tx, ctx.req, ctx.res)
      return done(
        `Zablokowałeś swoje konto na okres ${input.days} dni. Ponieważ Twoje konto jest już zablokowane, zostałeś wylogowany z gry.`,
        { goto: '/' },
      )
    }),

  remove: settings.input(z.object({ password: currentPassword })).mutation(async ({ ctx, input }) => {
    await confirmPassword(ctx.actor.row, input.password, ctx.req, 'Niepoprawne hasło!')
    await deleteCharacter(ctx.tx, ctx.actor.id)
    await closeSession(ctx.tx, ctx.req, ctx.res)
    return done('Twoje konto zostało usunięte. Żegnaj, wędrowcze.', { goto: '/' })
  }),
})
