import { expForNextLevel, isTown } from '@orodlin/shared'
import { and, asc, count, desc, eq, gt, isNull, sql } from 'drizzle-orm'
import { z } from 'zod'
import { resourcesOf } from '../../core/actor.ts'
import { equippedItems, maxManaOf } from '../../core/bonuses.ts'
import { playerTopic, subscribe } from '../../core/bus.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { playerRef, playerRefs } from '../../core/player-ref.ts'
import {
  DEFAULT_PREFERENCES,
  jailSentences,
  logEntries,
  playerRoles,
  players,
  roles,
  tribeMembers,
  tribes,
} from '../../core/schema.ts'
import { onlineSince } from '../../core/session.ts'
import { getSettings, setSetting } from '../../core/settings.ts'
import { action, done, page, publicPage, router } from '../../core/trpc.ts'
import { unvisitedKinds } from '../../core/visits.ts'
import { getEncounter } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { nextReset } from '../../scheduler.ts'
import { chatRoomCounts } from '../chat/service.ts'
import { latestAnnouncements } from '../city/service.ts'
import { healingCost } from '../combat/service.ts'
import { unreadMailCount } from '../mail/service.ts'
import { achievementCount } from '../players/service.ts'
import { questTeasers } from '../quests/service.ts'

const isOnline = () => gt(players.lastSeenAt, onlineSince())

async function worldInfo(tx: Executor) {
  const settings = await getSettings(tx, 'era', 'day', 'onlineRecord', 'playersEver')
  const [counts] = await tx
    .select({ players: count(), online: count(sql`case when ${isOnline()} then 1 end`) })
    .from(players)
  const [newest] = await tx
    .select({ id: players.id, name: players.name })
    .from(players)
    .orderBy(desc(players.id))
    .limit(1)
  const online = counts!.online
  if (online > settings.onlineRecord.count) {
    settings.onlineRecord = { count: online, at: new Date().toISOString() }
    await setSetting(tx, 'onlineRecord', settings.onlineRecord)
  }
  return {
    era: settings.era,
    day: settings.day,
    nextReset: nextReset(),
    playerCount: counts!.players,
    playersEver: settings.playersEver,
    onlineCount: online,
    onlineRecord: settings.onlineRecord.count,
    newest: newest ?? null,
  }
}

export const shellRouter = router({
  /** Dane widoczne przed zalogowaniem oraz w pasku informacji. */
  world: publicPage.query(({ ctx }) => worldInfo(ctx.db)),

  /** Kim jestem; null = niezalogowany. Zawiera wszystko, czego potrzebuje układ strony. */
  me: publicPage.query(async ({ ctx }) => {
    const { player, db } = ctx
    if (!player) return null
    const { passwordHash, googleId, facebookId, lastIp, email, ...me } = player
    const [permissions, ref, unseen, encounter, [unread], unreadMail, achievements, resources, [sentence]] =
      await Promise.all([
        permissionsOf(db, player.id),
        playerRef(db, player.id),
        unvisitedKinds(db, player.id),
        getEncounter(db, player.id),
        db
          .select({ count: count() })
          .from(logEntries)
          .where(and(eq(logEntries.playerId, player.id), isNull(logEntries.readAt))),
        unreadMailCount(db, player.id),
        achievementCount(db, player.id),
        resourcesOf(db, player.id),
        db.select().from(jailSentences).where(eq(jailSentences.playerId, player.id)),
      ])
    const [membership] = await db
      .select({ id: tribes.id, name: tribes.name })
      .from(tribeMembers)
      .innerJoin(tribes, eq(tribes.id, tribeMembers.tribeId))
      .where(and(eq(tribeMembers.playerId, player.id), eq(tribeMembers.active, true)))
    return {
      ...me,
      ref,
      preferences: { ...DEFAULT_PREFERENCES, ...me.preferences },
      expNeeded: expForNextLevel(me.level),
      maxMana: me.class === 'mage' ? maxManaOf(player, await equippedItems(db, player.id)) : null,
      mithril: resources.mithril,
      complete: Boolean(me.race && me.class && me.gender && me.homeland),
      permissions: [...permissions],
      unseen,
      unreadLog: unread!.count,
      unreadMail,
      achievements,
      tribe: membership ?? null,
      healingCost: isTown(me.location) ? await healingCost(db, player) : null,
      jail: sentence ? { duration: sentence.duration } : null,
      encounter: encounter ? { kind: encounter.kind, path: encounter.path } : null,
    }
  }),

  /** Prawa kolumna: kto jest teraz w krainie. */
  online: page.meta({ incomplete: true }).query(async ({ ctx }) => {
    const rows = await ctx.db
      .select({
        id: players.id,
        gender: players.gender,
        lastPage: players.lastPage,
        location: players.location,
        roleSort: roles.sort,
        maleIcon: roles.maleIcon,
        femaleIcon: roles.femaleIcon,
        maleName: roles.maleName,
        femaleName: roles.femaleName,
      })
      .from(players)
      .leftJoin(playerRoles, and(eq(playerRoles.playerId, players.id), eq(playerRoles.isMain, true)))
      .leftJoin(roles, eq(roles.id, playerRoles.roleId))
      .where(isOnline())
      .orderBy(asc(roles.sort), asc(players.id))
      .limit(200)
    const refs = await playerRefs(
      ctx.db,
      rows.map((r) => r.id),
    )
    return {
      players: rows.map((r) => ({
        ...refs.get(r.id)!,
        icon: r.gender === 'female' ? r.femaleIcon : r.maleIcon,
        role: r.gender === 'female' ? r.femaleName : r.maleName,
      })),
      rooms: await chatRoomCounts(ctx.db),
    }
  }),

  /** Pasek ogłoszeń nad treścią strony. */
  announcements: page.meta({ incomplete: true }).query(({ ctx }) => latestAnnouncements(ctx.db)),

  /** Zaproszenia do zadań na odwiedzanej stronie i odpowiedź, czy jakieś może się tu samo zacząć. */
  quests: page
    .meta({ incomplete: true })
    .input(z.object({ path: z.string().max(100) }))
    .query(({ ctx, input }) => questTeasers(ctx.db, ctx.me, input.path)),

  /** Podpowiedzi przy wpisywaniu odbiorcy: początek imienia albo ID. */
  findPlayers: page
    .input(z.object({ query: z.string().trim().min(1).max(25) }))
    .query(async ({ ctx, input }) => {
      const id = /^\d+$/.test(input.query) ? Number(input.query) : null
      const pattern = `${input.query.replace(/[\\%_]/g, '\\$&')}%`
      return ctx.db
        .select({ id: players.id, name: players.name })
        .from(players)
        .where(id === null ? sql`${players.name} ilike ${pattern}` : sql`${players.id}::text like ${pattern}`)
        .orderBy(players.id)
        .limit(20)
    }),

  setTheme: action
    .meta({ incomplete: true, during: '*' })
    .input(z.object({ theme: z.enum(['light', 'dark']) }))
    .mutation(async ({ ctx, input }) => {
      await ctx.actor.update({ preferences: { ...ctx.actor.row.preferences, theme: input.theme } })
      return done(input.theme === 'dark' ? 'Włączono ciemne kolory.' : 'Włączono jasne kolory.')
    }),

  /** Zdarzenia na żywo dla zalogowanego gracza: „me”, „log”, „mail”. */
  live: publicPage.subscription(async function* ({ ctx, signal }) {
    if (!ctx.player) return
    for await (const event of subscribe([playerTopic(ctx.player.id)], signal)) yield event
  }),
})
