import { rules, stripBBCode } from '@orodlin/shared'
import { z } from 'zod'
import { fail, forbid } from '../../core/errors.ts'
import { playersWith } from '../../core/permissions.ts'
import { DEFAULT_PREFERENCES } from '../../core/schema.ts'
import { action, done, mergeRouters, page, router } from '../../core/trpc.ts'
import { isMailBanned, sendMail } from '../mail/service.ts'
import { appearanceRouter } from './appearance.ts'
import { identityRouter } from './identity.ts'
import { menuRouter } from './menu.ts'

const generalRouter = router({
  /** Obecne ustawienia, od których zaczynają formularze. */
  settings: page.meta({ incomplete: true }).query(({ ctx: { me } }) => ({
    id: me.id,
    name: me.name,
    email: me.email,
    class: me.class,
    immune: me.immune,
    avatar: me.avatar,
    description: me.description,
    contacts: me.contacts,
    preferences: { ...DEFAULT_PREFERENCES, ...me.preferences },
  })),

  /** Zgłoszenie trafia do poczty wszystkich, którzy opiekują się techniczną stroną gry. */
  reportBug: action
    .meta({ incomplete: true })
    .input(z.object({ subject: rules.text(40, 'Temat'), body: rules.text(5000, 'Opis błędu') }))
    .mutation(async ({ ctx, input }) => {
      if (await isMailBanned(ctx.tx, ctx.actor.id)) forbid('Władze zabroniły Ci wysyłania wiadomości.')
      const builders = (await playersWith(ctx.tx, 'techStuff')).filter((id) => id !== ctx.actor.id)
      if (!builders.length) fail('Nikt nie przyjmuje teraz zgłoszeń. Spróbuj później.')
      await sendMail(ctx.tx, {
        from: ctx.actor.id,
        to: builders,
        subject: `Błąd: ${stripBBCode(input.subject)}`,
        body: input.body,
      })
      return done('Dziękujemy! Zgłoszenie zostało wysłane do budowniczych krainy.')
    }),
})

export const accountRouter = mergeRouters(generalRouter, identityRouter, appearanceRouter, menuRouter)
