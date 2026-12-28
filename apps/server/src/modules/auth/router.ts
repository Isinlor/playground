import { rules } from '@orodlin/shared'
import { eq, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { sendMail } from '../../core/mailer.ts'
import { hashPassword } from '../../core/new-player.ts'
import { players } from '../../core/schema.ts'
import { closeOtherSessions, closeSession, onlineSince } from '../../core/session.ts'
import { getSettings } from '../../core/settings.ts'
import { action, done, page, publicAction, publicPage, router } from '../../core/trpc.ts'
import { env } from '../../env.ts'
import { configuredProviders, PROVIDER_COLUMN, PROVIDER_LABEL, PROVIDERS, type Provider } from './oauth.ts'
import { checkPassword, enterGame, signUp, suggestEmail, verifyCaptcha } from './service.ts'
import { consumeToken, issueToken, peekToken } from './tokens.ts'

const acceptedRules = z.literal(true, { error: 'Do zarejestrowania się wymagana jest akceptacja zasad gry' })

export const authRouter = router({
  /** Czego potrzebują formularze logowania i rejestracji. */
  options: publicPage.query(async ({ ctx }) => ({
    providers: configuredProviders(),
    captchaKey: env.RECAPTCHA_SECRET ? (env.RECAPTCHA_SITE_KEY ?? null) : null,
    ...(await getSettings(ctx.db, 'registrationOpen', 'registrationClosedReason')),
  })),

  register: publicAction
    .input(
      z.object({
        name: rules.characterName,
        email: rules.email,
        password: rules.password,
        rules: acceptedRules,
        captcha: z.string().optional(),
        /** Kto polecił grę (odnośnik ze strony „Reputacja”). */
        referrerId: rules.id.optional(),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const suggestion = suggestEmail(input.email)
      if (suggestion) fail(`Nieprawidłowa domena adresu e-mail. Czy chodziło Ci o: ${suggestion}?`)
      await verifyCaptcha(input.captcha, ctx.req.ip)
      const { name, email, password, referrerId } = input
      await signUp(ctx.tx, { name, email, password, referrerId }, ctx.req)
      return done('Twoje konto zostało utworzone. Możesz zalogować się do gry.', { goto: '/logowanie' })
    }),

  login: publicAction
    .input(
      z.object({
        email: z.string().trim().min(1, 'Proszę wypełnić wszystkie pola.').max(60),
        password: z.string().min(1, 'Proszę wypełnić wszystkie pola.').max(255),
        remember: z.boolean().default(false),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const player = await checkPassword(ctx.tx, input.email, input.password, ctx.req)
      await enterGame(ctx.tx, player, ctx.req, ctx.res, input.remember)
      return done(`Witaj w Orodlinie, ${player.name}!`)
    }),

  logout: publicAction.mutation(async ({ ctx }) => {
    if (ctx.player)
      await ctx.tx.update(players).set({ lastSeenAt: onlineSince() }).where(eq(players.id, ctx.player.id))
    await closeSession(ctx.tx, ctx.req, ctx.res)
    return done('Zostałeś wylogowany z gry.')
  }),

  requestPasswordReset: publicAction
    .input(z.object({ email: rules.email }))
    .mutation(async ({ ctx, input }) => {
      const [player] = await ctx.tx
        .select()
        .from(players)
        .where(sql`lower(${players.email}) = ${input.email.toLowerCase()}`)
      if (player) {
        const token = await issueToken(ctx.tx, 'password', { playerId: player.id, hours: 24 })
        await sendMail({
          to: player.email,
          subject: 'Przypomnienie hasła w Orodlinie',
          text:
            `Witaj, ${player.name}!\n\nKtoś (zapewne Ty) poprosił o zmianę hasła do Orodlinu. ` +
            `Aby ustawić nowe hasło, otwórz poniższy odnośnik. Jest ważny przez 24 godziny.\n\n` +
            `${env.PUBLIC_URL}/nowe-haslo?token=${token}\n\nJeśli to nie Ty, zignoruj tę wiadomość.`,
        })
      }
      // Ta sama odpowiedź w obu przypadkach nie zdradza, kto ma konto w grze.
      return done(
        'Jeśli podany adres należy do mieszkańca Orodlinu, wysłaliśmy na niego odnośnik do zmiany hasła.',
      )
    }),

  resetPassword: publicAction
    .input(z.object({ token: z.string().min(1), password: rules.password }))
    .mutation(async ({ ctx, input }) => {
      const { playerId } = await consumeToken(ctx.tx, 'password', input.token)
      await ctx.tx
        .update(players)
        .set({ passwordHash: await hashPassword(input.password) })
        .where(eq(players.id, playerId!))
      await closeOtherSessions(ctx.tx, playerId!)
      return done('Hasło do konta zostało zmienione. Możesz się zalogować.', { goto: '/logowanie' })
    }),

  /** Dane z rozpoczętej rejestracji przez Google lub Facebooka. */
  pendingProvider: publicPage.input(z.object({ token: z.string() })).query(async ({ ctx, input }) => {
    const pending = await peekToken(ctx.db, 'oauth', input.token)
    return pending
      ? { email: pending.data.email!, provider: PROVIDER_LABEL[pending.data.provider as Provider] }
      : null
  }),

  registerWithProvider: publicAction
    .input(z.object({ token: z.string(), name: rules.characterName, rules: acceptedRules }))
    .mutation(async ({ ctx, input }) => {
      const { data } = await consumeToken(ctx.tx, 'oauth', input.token)
      const player = await signUp(
        ctx.tx,
        {
          name: input.name,
          email: data.email!,
          // Losowe hasło: gracz loguje się przez dostawcę, a własne może ustawić przez „Zapomniałem hasła”.
          password: crypto.randomUUID(),
          [PROVIDER_COLUMN[data.provider as Provider]]: data.providerId,
        },
        ctx.req,
      )
      await enterGame(ctx.tx, player, ctx.req, ctx.res)
      return done('Twoje konto zostało utworzone.')
    }),

  linkedProviders: page.meta({ incomplete: true }).query(({ ctx }) =>
    PROVIDERS.map((provider) => ({
      provider,
      label: PROVIDER_LABEL[provider],
      available: configuredProviders().includes(provider),
      linked: ctx.me[PROVIDER_COLUMN[provider]] !== null,
    })),
  ),

  unlinkProvider: action
    .meta({ incomplete: true })
    .input(z.object({ provider: z.enum(PROVIDERS) }))
    .mutation(async ({ ctx, input }) => {
      await ctx.actor.update({ [PROVIDER_COLUMN[input.provider]]: null })
      return done(`Konto ${PROVIDER_LABEL[input.provider]} zostało odłączone od Twojej postaci.`)
    }),
})
