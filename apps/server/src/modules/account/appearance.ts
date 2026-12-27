import { CONTACT_KINDS, CONTACT_LABELS, rules } from '@orodlin/shared'
import { and, asc, eq, max, ne, sql } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { censor } from '../../core/censor.ts'
import { fail, must } from '../../core/errors.ts'
import { grantRole } from '../../core/permissions.ts'
import { playerRoles, players, roles } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { removeImage } from '../../core/uploads.ts'
import { profileSections } from './schema.ts'
import { defaultAvatar } from './service.ts'

const MAX_DESCRIPTION = 100
const MAX_CONTACT = 50
const MAX_SECTIONS = 10
const MAX_SECTION_TITLE = 40
const MAX_SECTION_CONTENT = 20_000

const settings = action.meta({ incomplete: true })

const ownSection = async (actor: Actor, id: number) => {
  const [section] = await actor.tx
    .select()
    .from(profileSections)
    .where(and(eq(profileSections.id, id), eq(profileSections.playerId, actor.id)))
  return must(section, 'Nie masz takiej zakładki profilu.')
}

/** To, co widzą o graczu inni: opis, kontakt, ranga, awatar i profil. */
export const appearanceRouter = router({
  setDescription: settings
    .input(
      z.object({
        description: z
          .string()
          .trim()
          .max(MAX_DESCRIPTION, `Opis może mieć najwyżej ${MAX_DESCRIPTION} znaków`),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const description = input.description.replace(/\s+/g, ' ')
      await ctx.actor.update({ description })
      return done(description ? `Zmieniłeś poprzedni opis na: ${description}` : 'Usunąłeś swój opis.')
    }),

  setContact: settings
    .input(z.object({ kind: z.enum(CONTACT_KINDS), value: rules.text(MAX_CONTACT, 'Identyfikator') }))
    .mutation(async ({ ctx, input }) => {
      const { kind, value } = input
      if (kind === 'gg' && !/^\d+$/.test(value)) fail('Numer GG składa się z samych cyfr.')
      const [taken] = await ctx.tx
        .select({ id: players.id })
        .from(players)
        .where(and(sql`${players.contacts} ->> ${kind} = ${value}`, ne(players.id, ctx.actor.id)))
      if (taken) fail('Ktoś już posiada taki identyfikator.')
      await ctx.actor.update({ contacts: { ...ctx.actor.row.contacts, [kind]: value } })
      return done(`Zmieniłeś identyfikator komunikatora ${CONTACT_LABELS[kind]}.`)
    }),

  removeContact: settings
    .input(z.object({ kind: z.enum(CONTACT_KINDS) }))
    .mutation(async ({ ctx, input }) => {
      const { [input.kind]: _removed, ...contacts } = ctx.actor.row.contacts
      await ctx.actor.update({ contacts })
      return done('Usunąłeś informację o komunikatorze.')
    }),

  /** Wgrywanie awatara to zwykła trasa HTTP: `avatar.ts`. */
  removeAvatar: settings.mutation(async ({ ctx }) => {
    const { avatar } = ctx.actor.row
    if (!avatar?.startsWith('/uploads/')) fail('Nie masz własnego awatara.')
    await ctx.actor.update({ avatar: defaultAvatar(ctx.actor.row) })
    await removeImage(avatar)
    return done('Awatar został usunięty.')
  }),

  roles: page.meta({ incomplete: true }).query(async ({ ctx }) => {
    const rows = await ctx.db
      .select({ role: roles, isMain: playerRoles.isMain })
      .from(playerRoles)
      .innerJoin(roles, eq(roles.id, playerRoles.roleId))
      .where(eq(playerRoles.playerId, ctx.me.id))
      .orderBy(asc(roles.sort), asc(roles.id))
    const female = ctx.me.gender === 'female'
    return rows.map(({ role, isMain }) => ({
      id: role.id,
      name: female ? role.femaleName : role.maleName,
      icon: female ? role.femaleIcon : role.maleIcon,
      isMain,
    }))
  }),

  setMainRole: settings.input(z.object({ roleId: rules.id })).mutation(async ({ ctx, input }) => {
    const [owned] = await ctx.tx
      .select({ roleId: playerRoles.roleId })
      .from(playerRoles)
      .where(and(eq(playerRoles.playerId, ctx.actor.id), eq(playerRoles.roleId, input.roleId)))
    if (!owned) fail('Nie posiadasz takiej rangi.')
    await grantRole(ctx.tx, ctx.actor.id, input.roleId, true)
    return done('Zmieniłeś główną rangę.')
  }),

  sections: page
    .meta({ incomplete: true })
    .query(({ ctx }) =>
      ctx.db
        .select({ id: profileSections.id, title: profileSections.title, content: profileSections.content })
        .from(profileSections)
        .where(eq(profileSections.playerId, ctx.me.id))
        .orderBy(asc(profileSections.position), asc(profileSections.id)),
    ),

  /** Dodaje zakładkę profilu (`id: null`) albo zapisuje istniejącą. */
  saveSection: settings
    .input(
      z.object({
        id: rules.id.nullable(),
        title: rules.text(MAX_SECTION_TITLE, 'Zakładka'),
        content: z.string().trim().max(MAX_SECTION_CONTENT, 'Treść zakładki jest za długa'),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const clean = (text: string) =>
        ctx.permissions.has('omitCenshorship') ? Promise.resolve(text) : censor(ctx.tx, text)
      const values = { title: await clean(input.title), content: await clean(input.content) }
      if (input.id !== null) {
        const { id } = await ownSection(ctx.actor, input.id)
        await ctx.tx.update(profileSections).set(values).where(eq(profileSections.id, id))
        return done('Nowy profil został zapisany!')
      }
      const mine = eq(profileSections.playerId, ctx.actor.id)
      if ((await ctx.tx.$count(profileSections, mine)) >= MAX_SECTIONS) {
        fail(`Profil może mieć najwyżej ${MAX_SECTIONS} zakładek.`)
      }
      const [last] = await ctx.tx
        .select({ position: max(profileSections.position) })
        .from(profileSections)
        .where(mine)
      await ctx.tx
        .insert(profileSections)
        .values({ ...values, playerId: ctx.actor.id, position: (last?.position ?? 0) + 1 })
      return done('Dodałeś nową zakładkę profilu.')
    }),

  swapSections: settings
    .input(z.object({ first: rules.id, second: rules.id }))
    .mutation(async ({ ctx, input }) => {
      if (input.first === input.second) fail('Wybierz dwie różne zakładki.')
      const [first, second] = [
        await ownSection(ctx.actor, input.first),
        await ownSection(ctx.actor, input.second),
      ]
      const move = (id: number, position: number) =>
        ctx.tx.update(profileSections).set({ position }).where(eq(profileSections.id, id))
      await move(first.id, second.position)
      await move(second.id, first.position)
      return done('Zakładki zostały zamienione miejscami.')
    }),

  removeSection: settings.input(z.object({ id: rules.id })).mutation(async ({ ctx, input }) => {
    const { id } = await ownSection(ctx.actor, input.id)
    await ctx.tx.delete(profileSections).where(eq(profileSections.id, id))
    return done('Usunąłeś zakładkę profilu.')
  }),
})
