import { MAX_NAV_TABS, NAV_TABS, type NavTab } from '@orodlin/shared'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { DEFAULT_PREFERENCES, type PlayerPreferences } from '../../core/schema.ts'
import { action, done, router } from '../../core/trpc.ts'

/** Pierwszą zakładkę zawsze zajmuje miejsce, w którym jest gracz. */
const MAX_OWN_TABS = MAX_NAV_TABS - 1
const MAX_LINKS = 20
const MAX_LINK_LABEL = 30
const MAX_LINK_URL = 200

const settings = action.meta({ incomplete: true })
const tab = z.enum(NAV_TABS)
/** O ile miejsc przesunąć pozycję na liście: w górę albo w dół. */
const step = z.union([z.literal(-1), z.literal(1)])

const savePreferences = (actor: Actor, changes: Partial<PlayerPreferences>) =>
  actor.update({ preferences: { ...actor.row.preferences, ...changes } })

/** Zamienia miejscami element listy z jego sąsiadem; na krańcach niczego nie zmienia. */
function moved<T>(list: readonly T[], from: number, by: -1 | 1): T[] {
  const copy = [...list]
  const [item, neighbour] = [copy[from], copy[from + by]]
  if (item === undefined || neighbour === undefined) return copy
  copy[from] = neighbour
  copy[from + by] = item
  return copy
}

const linkUrl = z
  .string()
  .trim()
  .min(1, 'Wypełnij wszystkie pola!')
  .max(MAX_LINK_URL, 'Adres jest za długi')
  .regex(
    /^(https?:\/\/|\/(?!\/))[^\s"'<>]*$/i,
    'Podaj ścieżkę w grze (np. /miasto) albo pełny adres zaczynający się od https://',
  )
const linkLabel = z
  .string()
  .trim()
  .min(1, 'Wypełnij wszystkie pola!')
  .max(MAX_LINK_LABEL, `Nazwa może mieć najwyżej ${MAX_LINK_LABEL} znaków`)

/** Wygląd interfejsu: dodatkowe opcje, zakładki menu i własne odnośniki. */
export const menuRouter = router({
  saveOptions: settings
    .input(
      z.object({
        logAttacks: z.boolean(),
        logDefences: z.boolean(),
        graphBars: z.boolean(),
        tooltips: z.boolean(),
        notifyLog: z.boolean(),
        notifyMail: z.boolean(),
        showDescription: z.boolean(),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      await savePreferences(ctx.actor, input)
      return done('Dodatkowe opcje zostały zapisane.')
    }),

  addTab: settings.input(z.object({ tab })).mutation(async ({ ctx, input }) => {
    const { tabs } = ctx.actor.preferences
    if (tabs.includes(input.tab)) fail('Masz już taką zakładkę.')
    if (tabs.length >= MAX_OWN_TABS) fail(`Nie możesz dodać kolejnej zakładki! Limit wynosi ${MAX_NAV_TABS}.`)
    await savePreferences(ctx.actor, { tabs: [...tabs, input.tab] })
    return done('Zakładka dodana pomyślnie.')
  }),

  removeTab: settings.input(z.object({ tab })).mutation(async ({ ctx, input }) => {
    const tabs = ctx.actor.preferences.tabs.filter((mine) => mine !== input.tab)
    await savePreferences(ctx.actor, { tabs })
    return done('Zakładka usunięta pomyślnie.')
  }),

  moveTab: settings.input(z.object({ tab, by: step })).mutation(async ({ ctx, input }) => {
    const { tabs } = ctx.actor.preferences
    await savePreferences(ctx.actor, { tabs: moved<NavTab>(tabs, tabs.indexOf(input.tab), input.by) })
    return done('Zakładki zaktualizowane pomyślnie.')
  }),

  restoreTabs: settings.mutation(async ({ ctx }) => {
    await savePreferences(ctx.actor, { tabs: DEFAULT_PREFERENCES.tabs })
    return done('Zakładki zaktualizowane pomyślnie.')
  }),

  /** Dodaje odnośnik albo zmienia istniejący; `previousUrl` wskazuje, który. */
  saveLink: settings
    .input(z.object({ previousUrl: z.string().nullable(), url: linkUrl, label: linkLabel }))
    .mutation(async ({ ctx, input }) => {
      const { previousUrl, ...link } = input
      const { links } = ctx.actor.preferences
      if (links.some(({ url }) => url === link.url && url !== previousUrl)) fail('Masz już taki odnośnik.')
      if (previousUrl === null) {
        if (links.length >= MAX_LINKS) fail(`Możesz mieć najwyżej ${MAX_LINKS} własnych odnośników.`)
        await savePreferences(ctx.actor, { links: [...links, link] })
        return done('Dodałeś odnośnik do menu.')
      }
      if (!links.some(({ url }) => url === previousUrl)) fail('To nie jest Twój odnośnik!')
      await savePreferences(ctx.actor, { links: links.map((old) => (old.url === previousUrl ? link : old)) })
      return done('Zmieniłeś odnośnik w menu.')
    }),

  moveLink: settings.input(z.object({ url: z.string(), by: step })).mutation(async ({ ctx, input }) => {
    const { links } = ctx.actor.preferences
    const index = links.findIndex(({ url }) => url === input.url)
    await savePreferences(ctx.actor, { links: moved(links, index, input.by) })
    return done('Zmieniłeś kolejność odnośników.')
  }),

  removeLink: settings.input(z.object({ url: z.string() })).mutation(async ({ ctx, input }) => {
    const links = ctx.actor.preferences.links.filter(({ url }) => url !== input.url)
    await savePreferences(ctx.actor, { links })
    return done('Usunąłeś odnośnik z menu.')
  }),
})
