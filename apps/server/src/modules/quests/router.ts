import { rules } from '@orodlin/shared'
import { count, sql } from 'drizzle-orm'
import { z } from 'zod'
import { fail, notFound } from '../../core/errors.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { record, staffAction, staffPage } from '../admin/service.ts'
import { allSettings, visitPage, voluntaryQuests } from './dispatcher.ts'
import { QUEST_PLACE_KEYS, QUEST_PLACES } from './dsl.ts'
import { listChanges, RIDDLE_ATTEMPTS, tell } from './engine.ts'
import { beginQuest, forfeitQuest, getJourney, leaveQuest, moveInQuest, QUEST_KIND } from './journey.ts'
import { QUESTS } from './registry.ts'
import { questSettings, takenQuests } from './schema.ts'

const move = z.discriminatedUnion('type', [
  z.object({ type: z.literal('next') }),
  z.object({ type: z.literal('choose'), option: z.number().int().min(0) }),
  z.object({ type: z.literal('answer'), answer: rules.text(100, 'Odpowiedź') }),
  z.object({ type: z.literal('fight') }),
])
/** Samouczek pomaga także tym, którzy dopiero tworzą postać. */
const inQuest = action.meta({ during: QUEST_KIND, incomplete: true })

const isCalendarDay = (day: string) => {
  const date = new Date(`2024-${day}T00:00:00Z`)
  return !Number.isNaN(date.getTime()) && date.toISOString().slice(5, 10) === day
}
const settingsInput = z.object({
  quest: z.string(),
  enabled: z.boolean(),
  place: z.enum(QUEST_PLACE_KEYS),
  chance: z.number('Podaj szansę w procentach.').int().min(0).max(100, 'Szansa to najwyżej 100%.'),
  day: z
    .string()
    .trim()
    .regex(/^\d\d-\d\d$/, 'Podaj dzień jako miesiąc i dzień, np. 12-06.')
    .refine(isCalendarDay, 'Nie ma takiego dnia w kalendarzu.')
    .nullable(),
})

export const questsRouter = router({
  /** Obecny ekran trwającego zadania i lista zadań, które można zacząć. */
  current: page.meta({ incomplete: true }).query(async ({ ctx: { db, me } }) => {
    const journey = await getJourney(db, me.id)
    if (!journey) return { scene: null, voluntary: await voluntaryQuests(db, me) }
    const { quest, state, screen } = journey
    const told = (text: string) => tell(text, { ...me, changes: state.changes })
    return {
      scene: {
        title: quest.title,
        node: state.node,
        type: screen.type,
        heading: screen.heading ?? null,
        text: told(screen.text),
        image: screen.image ?? null,
        changes: listChanges(state.changes),
        options:
          screen.type === 'choice'
            ? screen.options.map(({ label, cost = 0 }) => ({ label: told(label), cost }))
            : [],
        attempt: state.attempt,
        attempts: RIDDLE_ATTEMPTS,
      },
      voluntary: [],
    }
  }),

  /** Wejście na stronę, na której coś może się graczowi przydarzyć (zob. `shell.quests`). */
  visit: action
    .meta({ during: '*' })
    .input(z.object({ path: z.string().max(200) }))
    .mutation(async ({ ctx, input }) => {
      const goto = await visitPage(ctx.actor, input.path)
      return done('', goto ? { goto } : {})
    }),

  start: action
    .meta({ alive: true, incomplete: true })
    .input(z.object({ quest: z.string() }))
    .mutation(async ({ ctx: { tx, actor }, input }) => {
      const offered = await voluntaryQuests(tx, actor.row)
      if (!offered.some(({ id }) => id === input.quest)) fail('Tej przygody nie możesz teraz zacząć.')
      return done('', { goto: await beginQuest(actor, input.quest) })
    }),

  move: inQuest
    .input(z.object({ node: z.string(), move }))
    .mutation(({ ctx, input }) => moveInQuest(ctx.actor, input.node, input.move)),
  forfeit: inQuest.mutation(({ ctx }) => forfeitQuest(ctx.actor)),
  leave: inQuest.mutation(({ ctx }) => leaveQuest(ctx.actor)),

  /** Panel zadań: gdzie, kiedy i jak często się pojawiają. */
  settings: staffPage('gamemasterStuff').query(async ({ ctx: { db } }) => {
    const settings = await allSettings(db)
    const finished = new Map(
      (
        await db
          .select({ quest: takenQuests.quest, players: count() })
          .from(takenQuests)
          .groupBy(takenQuests.quest)
      ).map(({ quest, players }) => [quest, players]),
    )
    return {
      places: QUEST_PLACE_KEYS.map((value) => ({ value, label: QUEST_PLACES[value].label })),
      quests: Object.entries(QUESTS).map(([id, { title, teaser }]) => {
        const { enabled, place, chance, day } = settings.get(id)!
        return {
          id,
          title,
          voluntary: teaser !== undefined,
          enabled,
          place,
          chance,
          day,
          players: finished.get(id) ?? 0,
        }
      }),
    }
  }),

  saveSettings: staffAction('gamemasterStuff')
    .input(settingsInput)
    .mutation(async ({ ctx, input }) => {
      const quest = QUESTS[input.quest] ?? notFound('Nie ma takiego zadania.')
      await ctx.tx
        .insert(questSettings)
        .values(input)
        .onConflictDoUpdate({
          target: questSettings.quest,
          set: {
            enabled: sql`excluded.enabled`,
            place: sql`excluded.place`,
            chance: sql`excluded.chance`,
            day: sql`excluded.day`,
          },
        })
      const message = input.enabled
        ? `Zadanie „${quest.title}” czeka teraz na graczy.`
        : `Zadanie „${quest.title}” jest wyłączone.`
      await record(ctx, message)
      return done(message)
    }),
})
