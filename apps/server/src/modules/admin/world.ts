import { type Permission, plural, rules } from '@orodlin/shared'
import { asc, count, eq, inArray } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { badWords, playerRoles, players, roles } from '../../core/schema.ts'
import { getSetting, getSettings, setSetting } from '../../core/settings.ts'
import { done, router } from '../../core/trpc.ts'
import { MAX_SUBJECT, sendMail as sendLetter } from '../mail/service.ts'
import { record, staffAction, staffPage } from './access.ts'
import { startNewEra } from './era.ts'
import { deliver } from './letters.ts'

const ruler = staffAction('adminStuff')
const NO_REASON = 'Nie podano'
/** Te słowa trzeba przepisać, by nikt nie zaczął nowej ery przypadkiem. */
const NEW_ERA_PHRASE = 'NOWA ERA'

const switchInput = z.object({
  open: z.boolean(),
  reason: z.string().trim().max(500, 'Powód: najwyżej 500 znaków'),
})

/** Zamyka i otwiera grę. Zamknięta wpuszcza tylko tych, którzy mają uprawnienie `can`. */
const gate = (setting: 'closedByAdmin' | 'closedByTech', can: Permission, insiders: string) =>
  staffAction(can)
    .input(switchInput)
    .mutation(async ({ ctx, input }) => {
      const closed = (await getSetting(ctx.tx, setting)) !== null
      if (closed !== input.open) fail(input.open ? 'Gra jest już otwarta.' : 'Gra jest już zamknięta.')
      const reason = input.reason || NO_REASON
      await setSetting(ctx.tx, setting, input.open ? null : reason)
      await record(
        ctx,
        input.open
          ? `Otwarcie gry zamkniętej dla wszystkich oprócz ${insiders}.`
          : `Zamknięcie gry dla wszystkich oprócz ${insiders}. Powód: ${reason}`,
      )
      return done(input.open ? 'Gra została otwarta.' : 'Gra została zamknięta.')
    })

const word = z.object({
  word: rules.text(50, 'Słowo').transform((text) => text.toLowerCase()),
})

export const worldRouter = router({
  status: staffPage(['adminStuff', 'techStuff']).query(({ ctx }) =>
    getSettings(
      ctx.db,
      'era',
      'day',
      'closedByAdmin',
      'closedByTech',
      'registrationOpen',
      'registrationClosedReason',
      'metaKeywords',
      'metaDescription',
    ),
  ),

  setAdminGate: gate('closedByAdmin', 'adminStuff', 'grupy władców'),
  setTechGate: gate('closedByTech', 'techStuff', 'grupy budowniczych'),

  setRegistration: ruler.input(switchInput).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    if (!input.open && !input.reason) fail('Podaj przyczynę zablokowania rejestracji.')
    await setSetting(tx, 'registrationOpen', input.open)
    await setSetting(tx, 'registrationClosedReason', input.open ? '' : input.reason)
    await record(
      ctx,
      input.open ? 'Odblokowanie rejestracji.' : `Blokada rejestracji. Powód: ${input.reason}`,
    )
    return done(
      input.open
        ? `${actor.gendered('Odblokowałeś', 'Odblokowałaś')} rejestrację nowych graczy.`
        : `${actor.gendered('Zablokowałeś', 'Zablokowałaś')} rejestrację nowych graczy.`,
    )
  }),

  setMetaTags: ruler
    .input(
      z.object({
        keywords: z.string().trim().max(500, 'Słowa kluczowe: najwyżej 500 znaków'),
        description: z.string().trim().max(300, 'Opis: najwyżej 300 znaków'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      await setSetting(ctx.tx, 'metaKeywords', input.keywords)
      await setSetting(ctx.tx, 'metaDescription', input.description)
      await record(ctx, 'Zmiana znaczników meta.')
      return done('Zaktualizowano znaczniki meta.')
    }),

  // --- słowa zabronione ----------------------------------------------------------------
  badWords: staffPage('adminStuff').query(async ({ ctx }) => {
    const rows = await ctx.db.select().from(badWords).orderBy(asc(badWords.word))
    return rows.map((row) => row.word)
  }),

  addBadWord: ruler.input(word).mutation(async ({ ctx, input }) => {
    const added = await ctx.tx.insert(badWords).values(input).onConflictDoNothing().returning()
    if (!added.length) fail('To słowo jest już na liście.')
    await record(ctx, `Nowe słowo zabronione: ${input.word}.`)
    const verb = ctx.actor.gendered('Dodałeś', 'Dodałaś')
    return done(`${verb} nowe słowo do listy słów zabronionych: ${input.word}.`)
  }),

  removeBadWord: ruler.input(word).mutation(async ({ ctx, input }) => {
    const removed = await ctx.tx.delete(badWords).where(eq(badWords.word, input.word)).returning()
    if (!removed.length) fail('Tego słowa nie ma na liście.')
    await record(ctx, `Słowo zdjęte z listy zabronionych: ${input.word}.`)
    const verb = ctx.actor.gendered('Skasowałeś', 'Skasowałaś')
    return done(`${verb} słowo z listy słów zabronionych: ${input.word}.`)
  }),

  // --- listy do wszystkich -------------------------------------------------------------
  /** Grupy, do których można napisać, z liczbą członków. */
  recipients: staffPage('adminStuff').query(async ({ ctx }) => ({
    everyone: await ctx.db.$count(players),
    groups: await ctx.db
      .select({ id: roles.id, name: roles.pluralName, members: count() })
      .from(roles)
      .innerJoin(playerRoles, eq(playerRoles.roleId, roles.id))
      .groupBy(roles.id)
      .orderBy(asc(roles.sort), asc(roles.id)),
  })),

  /** Wiadomość w grze do członków wybranej grupy albo (`roleId: null`) do wszystkich. */
  writeToGroup: ruler
    .input(
      z.object({
        roleId: rules.id.nullable(),
        subject: rules.text(MAX_SUBJECT, 'Temat'),
        body: rules.text(20_000, 'Treść'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const { roleId } = input
      const members = (id: number) =>
        tx.select({ id: playerRoles.playerId }).from(playerRoles).where(eq(playerRoles.roleId, id))
      const to = await tx
        .select({ id: players.id })
        .from(players)
        .where(roleId === null ? undefined : inArray(players.id, members(roleId)))
      if (!to.length) fail('W tej grupie nie ma nikogo.')
      const { subject, body } = input
      await sendLetter(tx, { from: actor.id, to: to.map(({ id }) => id), subject, body, official: true })
      const audience = `${to.length} ${plural(to.length, 'gracza', 'graczy', 'graczy')}`
      await record(ctx, `Wiadomość „${input.subject}” do ${audience}.`)
      return done(`${actor.gendered('Wysłałeś', 'Wysłałaś')} wiadomość do ${audience}.`)
    }),

  /** Listy e-mail do wszystkich graczy. Rozsyłają się w tle, bo może to potrwać. */
  emailEveryone: ruler
    .input(z.object({ subject: rules.text(100, 'Temat'), body: rules.text(20_000, 'Treść') }))
    .mutation(async ({ ctx, input }) => {
      const everyone = await ctx.tx
        .select({ name: players.name, email: players.email })
        .from(players)
        .orderBy(asc(players.id))
      await record(ctx, `E-mail „${input.subject}” do wszystkich graczy (${everyone.length}).`)
      deliver(
        everyone.map(({ name, email }) => ({
          to: email,
          subject: `${name}! ${input.subject}`,
          text: `Adresatem tej wiadomości jest gracz ${name}.\n\n${input.body}\n\n--\nPozdrawia załoga gry Orodlin`,
        })),
      )
      return done(`Maile są rozsyłane (adresatów: ${everyone.length}).`)
    }),

  // --- nowa era ------------------------------------------------------------------------
  newEra: ruler
    .input(z.object({ phrase: z.literal(NEW_ERA_PHRASE, { error: `Przepisz słowa: ${NEW_ERA_PHRASE}` }) }))
    .mutation(async ({ ctx }) => {
      const era = await startNewEra(ctx.tx)
      await record(ctx, `Początek ery ${era}.`)
      return done(`Rozpoczęła się era ${era}. Wszyscy mieszkańcy tworzą swoje postacie od nowa.`, {
        goto: '/panel/administracja',
      })
    }),
})
