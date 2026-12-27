import {
  CLASS_LABELS,
  CLASSES,
  DEITIES,
  DEITY_ACCUSATIVE,
  GENDERS,
  LOCATION_LABELS,
  RACE_LABELS,
  RACES,
} from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { rogueDisguises } from './schema.ts'

const FAITH_PER_CHANGE = 100
const ENERGY = { artisan: 10, other: 7 }

const creation = action.meta({ incomplete: true })

export const characterRouter = router({
  /** Stan kreatora postaci. */
  state: page.meta({ incomplete: true }).query(async ({ ctx }) => {
    const { me } = ctx
    const [disguise] = await ctx.db.select().from(rogueDisguises).where(eq(rogueDisguises.playerId, me.id))
    return {
      gender: me.gender,
      race: me.race,
      class: me.class,
      fakeClass: disguise?.class ?? null,
      deity: me.deity,
      homeland: me.homeland,
      faith: me.faith,
      deityChangeCost: me.deityChanges * FAITH_PER_CHANGE,
    }
  }),

  chooseGender: creation.input(z.object({ gender: z.enum(GENDERS) })).mutation(async ({ ctx, input }) => {
    if (ctx.actor.row.gender) fail('Płeć została już wybrana.')
    await ctx.actor.update({ gender: input.gender })
    return done('Właśnie wybrałeś płeć swojej postaci. Teraz wybierz rasę.')
  }),

  chooseRace: creation.input(z.object({ race: z.enum(RACES) })).mutation(async ({ ctx, input }) => {
    const { gender, race, avatar } = ctx.actor.row
    if (race) fail('Rasa została już wybrana.')
    if (!gender) fail('Nie masz jeszcze wybranej płci.')
    const isDefault = !avatar || avatar.startsWith('default/')
    await ctx.actor.update({
      race: input.race,
      ...(isDefault ? { avatar: `default/${input.race}_${gender === 'female' ? 'f' : 'm'}.png` } : {}),
    })
    return done(`Twoja rasa: ${RACE_LABELS[input.race]}. Teraz wybierz klasę.`)
  }),

  chooseClass: creation.input(z.object({ class: z.enum(CLASSES) })).mutation(async ({ ctx, input }) => {
    const { row } = ctx.actor
    if (row.class) fail('Klasa została już wybrana.')
    if (!row.gender) fail('Nie masz jeszcze wybranej płci.')
    if (!row.race) fail('Nie masz jeszcze wybranej rasy.')
    await ctx.actor.update({
      class: input.class,
      maxEnergy: input.class === 'artisan' ? ENERGY.artisan : ENERGY.other,
    })
    return done(`Twoja klasa: ${CLASS_LABELS[input.class]}.`)
  }),

  /** Łotrzyk może zmieniać przebranie w dowolnej chwili. */
  chooseDisguise: creation.input(z.object({ class: z.enum(CLASSES) })).mutation(async ({ ctx, input }) => {
    if (ctx.actor.row.class !== 'rogue') fail('Tylko łotrzyk może ukrywać swoją profesję.')
    await ctx.tx
      .insert(rogueDisguises)
      .values({ playerId: ctx.actor.id, class: input.class })
      .onConflictDoUpdate({ target: rogueDisguises.playerId, set: { class: input.class } })
    return done(`Właśnie wybrałeś fałszywą klasę swojej postaci: ${CLASS_LABELS[input.class]}.`)
  }),

  chooseDeity: creation.input(z.object({ deity: z.enum(DEITIES) })).mutation(async ({ ctx, input }) => {
    const { row } = ctx.actor
    if (!row.class) fail('Nie masz jeszcze wybranej klasy.')
    if (row.deity) fail('Posiadasz już wyznanie. Najpierw musisz je porzucić.')
    await ctx.actor.update({ deity: input.deity, deityChanges: row.deityChanges + 1 })
    return done(`Od tej chwili wierzysz w ${DEITY_ACCUSATIVE[input.deity]}.`)
  }),

  abandonDeity: creation.mutation(async ({ ctx }) => {
    const { row } = ctx.actor
    if (!row.deity) fail('Jesteś ateistą.')
    const cost = row.deityChanges * FAITH_PER_CHANGE
    if (row.faith < cost) fail(`Porzucenie wyznania kosztuje ${cost} Punktów Wiary, a masz ich ${row.faith}.`)
    await ctx.actor.update({ deity: null, faith: row.faith - cost })
    return done(`Porzuciłeś wiarę w ${DEITY_ACCUSATIVE[row.deity]}. Możesz wybrać inne wyznanie.`)
  }),

  chooseHomeland: creation
    .input(z.object({ homeland: z.enum(['altara', 'ardulith']) }))
    .mutation(async ({ ctx, input }) => {
      const { row } = ctx.actor
      if (row.homeland) fail('Wyboru miejsca zamieszkania można dokonać tylko raz.')
      if (!row.gender) fail('Nie masz jeszcze wybranej płci.')
      if (!row.race) fail('Nie masz jeszcze wybranej rasy.')
      if (!row.class) fail('Nie masz jeszcze wybranej klasy.')
      await ctx.actor.update({ homeland: input.homeland, location: input.homeland })
      return done(
        `Zamieszkałeś w mieście ${LOCATION_LABELS[input.homeland]}. Twoja postać jest już gotowa.`,
        {
          goto: '/miasto',
        },
      )
    }),
})
