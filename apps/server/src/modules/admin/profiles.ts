import { escapeBBCode, playerTag, rules } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { z } from 'zod'
import { fail, must } from '../../core/errors.ts'
import { playerRef } from '../../core/player-ref.ts'
import { players } from '../../core/schema.ts'
import { done, router } from '../../core/trpc.ts'
import { removeImage } from '../../core/uploads.ts'
import { profileSections } from '../account/schema.ts'
import { defaultAvatar, renamePlayer, setAvatar } from '../account/service.ts'
import { record, staffAction, staffPage, subordinate } from './access.ts'

const CENSORS = ['adminStuff', 'princeStuff', 'gamemasterStuff'] as const
/** Tyle samo, ile w edycji własnego profilu. */
const MAX_TITLE = 40
const MAX_CONTENT = 20_000

const byPlayer = z.object({ playerId: rules.id })
const reason = z
  .string()
  .trim()
  .min(1, 'Podaj przyczynę ingerencji!')
  .max(500, 'Przyczyna: najwyżej 500 znaków')
const censor = staffAction(CENSORS, 'playerId')

export const profilesRouter = router({
  /** To, co władze mogą poprawić w cudzej postaci. */
  person: staffPage(CENSORS)
    .input(byPlayer)
    .query(async ({ ctx, input }) => {
      const [row] = await ctx.db
        .select({ avatar: players.avatar, race: players.race, gender: players.gender })
        .from(players)
        .where(eq(players.id, input.playerId))
      const { avatar, ...body } = must(row, 'Nie ma takiego gracza.')
      return {
        ...(await playerRef(ctx.db, input.playerId)),
        avatar,
        ownAvatar: avatar !== null && avatar !== defaultAvatar(body),
        sections: await ctx.db
          .select({ id: profileSections.id, title: profileSections.title, content: profileSections.content })
          .from(profileSections)
          .where(eq(profileSections.playerId, input.playerId))
          .orderBy(asc(profileSections.position), asc(profileSections.id)),
      }
    }),

  rename: censor
    .input(byPlayer.extend({ name: rules.characterName, reason }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const player = await subordinate(ctx, input.playerId)
      await renamePlayer(tx, player.id, input.name, { byId: actor.id, reason: input.reason })
      const grounds = `Powód ingerencji: ${escapeBBCode(input.reason)}`
      await player.log(`Imię Twojej postaci zostało zmienione przez ${playerTag(actor)}. ${grounds}`, 'staff')
      await record(ctx, `Zmiana imienia z „${player.name}” na „${input.name}”. ${grounds}`, player.id)
      return done(
        `${actor.gendered('Zmieniłeś', 'Zmieniłaś')} imię gracza o ID ${player.id} na ${input.name}.`,
      )
    }),

  editSection: censor
    .input(
      byPlayer.extend({
        sectionId: rules.id,
        title: rules.text(MAX_TITLE, 'Tytuł'),
        content: z.string().trim().max(MAX_CONTENT, `Treść: najwyżej ${MAX_CONTENT} znaków`),
        reason,
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const player = await subordinate(ctx, input.playerId)
      const [section] = await tx
        .update(profileSections)
        .set({ title: input.title, content: input.content })
        .where(and(eq(profileSections.id, input.sectionId), eq(profileSections.playerId, player.id)))
        .returning()
      must(section, 'Nie ma takiej zakładki w profilu tego gracza.')
      const grounds = `Powód ingerencji: ${escapeBBCode(input.reason)}`
      await player.log(
        `Profil Twojej postaci został zmieniony przez ${playerTag(actor)}. ${grounds}`,
        'staff',
      )
      await record(ctx, `Zmiana profilu w zakładce „${escapeBBCode(input.title)}”. ${grounds}`, player.id)
      return done(`${actor.gendered('Zmieniłeś', 'Zmieniłaś')} profil gracza ${player.name}.`)
    }),

  resetAvatar: censor.input(byPlayer.extend({ reason })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const player = await subordinate(ctx, input.playerId)
    const standard = defaultAvatar(player.row)
    if (!player.row.avatar) fail('Podany gracz nie ma w tym momencie ustawionego żadnego wizerunku!')
    if (player.row.avatar === standard) fail('Podany gracz ma w tym momencie ustawiony domyślny avatar!')
    await removeImage(await setAvatar(tx, player.id, standard))
    const grounds = `Powód ingerencji: ${escapeBBCode(input.reason)}`
    await player.log(
      `Wizerunek Twojej postaci został zmieniony przez ${playerTag(actor)}. ${grounds}`,
      'staff',
    )
    await record(ctx, `Usunięcie wizerunku. ${grounds}`, player.id)
    return done(`${actor.gendered('Zmieniłeś', 'Zmieniłaś')} wizerunek gracza ${player.name}.`)
  }),
})
