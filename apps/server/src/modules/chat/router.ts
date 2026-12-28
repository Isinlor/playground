import { randomUUID } from 'node:crypto'
import { type Permission, rules } from '@orodlin/shared'
import { and, count, desc, eq, inArray, isNull, lt, or } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { tribeHasBuilding, tribeOf } from '../../core/actor.ts'
import { chatTopic, publish, subscribe } from '../../core/bus.ts'
import { censor } from '../../core/censor.ts'
import { fail, forbid } from '../../core/errors.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { DEAD_SOUL, playerRefs } from '../../core/player-ref.ts'
import { playerRoles, players } from '../../core/schema.ts'
import { action, done, page, publicPage, router } from '../../core/trpc.ts'
import { db, type Executor } from '../../db/client.ts'
import { callsInnkeeper, INNKEEPER, innkeeperAnswer } from './innkeeper.ts'
import { type ChatRoomRules, type OpenRoom, openRoom, TAVERN_ROOMS } from './rooms.ts'
import { chatMessages, chatPresence } from './schema.ts'
import {
  activeChatBan,
  banFromChat,
  CHAT_ROOMS,
  chatRoomCounts,
  clearChat,
  isPresent,
  PRESENCE_TIMEOUT_MS,
  postMessage,
  unbanFromChat,
} from './service.ts'

const VISIBLE_MESSAGES = 50
const HEARTBEAT_MS = 20_000
const MAX_MESSAGE = 500
const MAX_BAN_RESETS = 10_000
/** Ranga sędziego. */
const JUDGE = 8

const room = z.string().max(40)
const view = page.meta({ incomplete: true })

/** Wypowiedź mieści się w jednym wierszu, więc nie ma w niej cytatów, wyśrodkowań ani obrazków. */
function formatMessage(text: string): string {
  return text.replace(/\s+/g, ' ').replace(/\[\/?(?:center|quote|size|img|hr)(?:=[^\]]*)?\]/gi, '')
}

async function presentPlayers(tx: Executor, name: string) {
  const rows = await tx
    .selectDistinct({ id: chatPresence.playerId, name: players.name })
    .from(chatPresence)
    .innerJoin(players, eq(players.id, chatPresence.playerId))
    .where(and(eq(chatPresence.room, name), isPresent()))
    .orderBy(players.name)
  const refs = await playerRefs(
    tx,
    rows.map((row) => row.id),
  )
  return rows.map((row) => refs.get(row.id)!)
}

interface Talk {
  actor: Actor
  room: string
  rules: ChatRoomRules
}
/** Komendy karczmarzy i właścicieli pokoju, wpisywane w polu rozmowy. */
const MODERATOR_COMMANDS: { pattern: RegExp; run: (talk: Talk, args: string[]) => Promise<string> }[] = [
  {
    pattern: /^!ban (\d{1,9}) (\d{1,5}) (.+)$/,
    async run({ actor, room, rules }, [id, resets, reason]) {
      const playerId = Number(id)
      if (playerId === actor.id) fail('Nie możesz wyrzucić samego siebie.')
      const target = await findPlayer(actor.tx, playerId)
      if (Number(resets) < 1 || Number(resets) > MAX_BAN_RESETS) {
        fail(`Zakaz może trwać od 1 do ${MAX_BAN_RESETS} resetów.`)
      }
      await banFromChat(actor.tx, { playerId, room, resets: Number(resets), reason: reason!, byId: actor.id })
      await postMessage(actor.tx, {
        room,
        senderId: actor.id,
        speaker: rules.bouncer,
        body: rules.texts.kicked(target.name, reason!),
      })
      return ''
    },
  },
  {
    pattern: /^!unban (\d{1,9})$/,
    async run({ actor, room }, [id]) {
      const found = await unbanFromChat(actor.tx, Number(id), actor.id, room)
      if (!found) fail('Ten gracz nie ma zakazu w tym pokoju.')
      return `Gracz o ID ${id} został odbanowany.`
    },
  },
  {
    pattern: /^!bot (\S{1,25}) (.+)$/,
    async run({ actor, room }, [speaker, body]) {
      await postMessage(actor.tx, { room, senderId: actor.id, speaker: speaker!, body: formatMessage(body!) })
      return ''
    },
  },
  {
    pattern: /^!clear$/,
    async run({ actor, room, rules }) {
      await clearChat(actor.tx, room)
      await postMessage(actor.tx, {
        room,
        senderId: actor.id,
        speaker: rules.cleaner,
        body: rules.texts.cleared,
      })
      return ''
    },
  },
]
const WHISPER = /^!w (\d{1,9}) (.+)$/

async function findPlayer(tx: Executor, id: number): Promise<{ name: string }> {
  const [found] = await tx.select({ name: players.name }).from(players).where(eq(players.id, id))
  return found ?? fail('Użytkownik o podanym ID nie istnieje.')
}

async function runCommand(talk: Talk, opened: OpenRoom, text: string): Promise<string> {
  const { actor } = talk
  const [, whisperTo, whisper] = WHISPER.exec(text) ?? []
  if (whisperTo && whisper) {
    const recipientId = Number(whisperTo)
    await findPlayer(actor.tx, recipientId)
    const body = formatMessage(await censor(actor.tx, whisper))
    await postMessage(actor.tx, { room: talk.room, senderId: actor.id, recipientId, body })
    return ''
  }
  for (const { pattern, run } of MODERATOR_COMMANDS) {
    const match = pattern.exec(text)
    if (!match) continue
    if (!opened.canModerate) forbid('Nie masz uprawnień do używania tej komendy.')
    return run(talk, match.slice(1))
  }
  return fail('Taka komenda nie istnieje.')
}

/** Gdy w pokoju siedzi sędzia, to on zastępuje karczmarza, a Barnaba tylko odsyła do niego. */
async function answerAsInnkeeper({ actor, room, rules }: Talk, text: string): Promise<void> {
  if (!callsInnkeeper(text)) return
  const [deputy] = await actor.tx
    .select({ name: players.name })
    .from(chatPresence)
    .innerJoin(
      playerRoles,
      and(eq(playerRoles.playerId, chatPresence.playerId), eq(playerRoles.roleId, JUDGE)),
    )
    .innerJoin(players, eq(players.id, chatPresence.playerId))
    .where(and(eq(chatPresence.room, room), isPresent()))
    .limit(1)
  const answer = deputy
    ? `Karczmarza nie ma, teraz ${deputy.name} tutaj rządzi.`
    : await innkeeperAnswer(actor.tx, text, actor.name)
  if (answer === null) return
  await postMessage(actor.tx, {
    room,
    senderId: null,
    speaker: deputy ? rules.bouncer : INNKEEPER,
    body: answer,
  })
}

export const chatRouter = router({
  /** Pokoje, do których gracz ma wstęp, z liczbą obecnych. */
  rooms: view.query(async ({ ctx }) => {
    const counts = await chatRoomCounts(ctx.db)
    const tavern = CHAT_ROOMS.map((name) => ({
      room: name as string,
      ...TAVERN_ROOMS[name],
      count: counts[name],
    }))
    const tribeId = await tribeOf(ctx.db, ctx.me.id)
    return {
      tavern: tavern.map(({ room, title, count }) => ({ room, title, count })),
      tribeRoom: tribeId && (await tribeHasBuilding(ctx.db, tribeId, 'tribechat')) ? `klan-${tribeId}` : null,
    }
  }),

  room: view.input(z.object({ room })).query(async ({ ctx, input }) => {
    const { rules: _, ...opened } = await openRoom(ctx.db, input.room, {
      id: ctx.me.id,
      permissions: ctx.permissions,
    })
    const inRoom = eq(chatMessages.room, input.room)
    const rows = await ctx.db
      .select()
      .from(chatMessages)
      .where(
        and(
          inRoom,
          or(
            isNull(chatMessages.recipientId),
            eq(chatMessages.recipientId, ctx.me.id),
            eq(chatMessages.senderId, ctx.me.id),
          ),
        ),
      )
      .orderBy(desc(chatMessages.id))
      .limit(VISIBLE_MESSAGES)
    const [total] = await ctx.db
      .select({ count: count() })
      .from(chatMessages)
      .where(and(inRoom, isNull(chatMessages.recipientId)))
    const refs = await playerRefs(
      ctx.db,
      rows.flatMap((row) => [row.senderId, row.recipientId]),
    )
    const women = await ctx.db
      .select({ id: players.id })
      .from(players)
      .where(and(inArray(players.id, [0, ...refs.keys()]), eq(players.gender, 'female')))
    const female = new Set(women.map((woman) => woman.id))
    const ban = await activeChatBan(ctx.db, ctx.me.id, input.room)
    return {
      ...opened,
      room: input.room,
      bannedFor: ban?.resets ?? 0,
      players: await presentPlayers(ctx.db, input.room),
      messageCount: total!.count,
      messages: rows.reverse().map(({ senderId, recipientId, speaker, ...message }) => ({
        ...message,
        speaker,
        sender: refs.get(senderId!) ?? DEAD_SOUL,
        senderFemale: female.has(senderId!),
        recipient: refs.get(recipientId!) ?? null,
      })),
    }
  }),

  say: action
    .meta({ incomplete: true, during: '*' })
    .input(z.object({ room, text: rules.text(MAX_MESSAGE, 'Wiadomość') }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const { rules: roomRules, ...opened } = await openRoom(tx, input.room, {
        id: actor.id,
        permissions: ctx.permissions,
      })
      const aboveBans = opened.canModerate && !roomRules.silencesModerators
      const ban = aboveBans ? null : await activeChatBan(tx, actor.id, input.room)
      if (ban) fail(`Nie możesz tutaj pisać, ponieważ jesteś zbanowany jeszcze przez ${ban.resets} resetów.`)
      const talk = { actor, room: input.room, rules: roomRules }
      if (input.text.startsWith('!')) return done(await runCommand(talk, opened, input.text))
      const text = await censor(tx, input.text)
      await postMessage(tx, { room: input.room, senderId: actor.id, body: formatMessage(text) })
      if (roomRules.innkeeper) await answerAsInnkeeper(talk, text)
      return done('')
    }),

  /** Połączenie z pokojem: dopóki trwa, gracz jest w nim obecny. */
  live: publicPage.input(z.object({ room })).subscription(async function* ({ ctx, input, signal }) {
    if (!ctx.player) return
    const playerId = ctx.player.id
    const permissions: ReadonlySet<Permission> = await permissionsOf(db, playerId)
    await openRoom(db, input.room, { id: playerId, permissions })
    const presence = { id: randomUUID(), playerId, room: input.room }
    const heartbeat = () =>
      db
        .insert(chatPresence)
        .values({ ...presence, seenAt: new Date() })
        .onConflictDoUpdate({ target: chatPresence.id, set: { seenAt: new Date() } })
    await db.delete(chatPresence).where(lt(chatPresence.seenAt, new Date(Date.now() - PRESENCE_TIMEOUT_MS)))
    await heartbeat()
    const timer = setInterval(() => void heartbeat().catch(() => {}), HEARTBEAT_MS)
    try {
      await publish(db, chatTopic(input.room), 'players')
      yield 'players'
      for await (const event of subscribe([chatTopic(input.room)], signal)) yield event
    } finally {
      clearInterval(timer)
      await db.delete(chatPresence).where(eq(chatPresence.id, presence.id))
      await publish(db, chatTopic(input.room), 'players')
    }
  }),
})
