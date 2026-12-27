import { playerTag } from '@orodlin/shared'
import { and, count, desc, eq, gt, inArray, isNull, or, sql } from 'drizzle-orm'
import { chatTopic, publish } from '../../core/bus.ts'
import { addLog } from '../../core/log.ts'
import { playerRefs } from '../../core/player-ref.ts'
import type { Executor } from '../../db/client.ts'
import { chatBans, chatMessages, chatPresence } from './schema.ts'

export const CHAT_ROOMS = ['izba', 'piwnica'] as const
export type ChatRoom = (typeof CHAT_ROOMS)[number]

/** Połączenie odzywa się co 20 s; po minucie ciszy uznajemy, że gracz wyszedł. */
export const PRESENCE_TIMEOUT_MS = 60_000
export const isPresent = () => gt(chatPresence.seenAt, new Date(Date.now() - PRESENCE_TIMEOUT_MS))

/** Ile osób siedzi teraz w poszczególnych izbach tawerny. */
export async function chatRoomCounts(tx: Executor): Promise<Record<ChatRoom, number>> {
  const rows = await tx
    .select({
      room: chatPresence.room,
      count: sql<number>`count(distinct ${chatPresence.playerId})`.mapWith(Number),
    })
    .from(chatPresence)
    .where(and(isPresent(), inArray(chatPresence.room, [...CHAT_ROOMS])))
    .groupBy(chatPresence.room)
  const counts = Object.fromEntries(rows.map((row) => [row.room, row.count]))
  return { izba: counts.izba ?? 0, piwnica: counts.piwnica ?? 0 }
}

export async function postMessage(
  tx: Executor,
  message: { room: string; senderId: number | null; speaker?: string; recipientId?: number; body: string },
): Promise<void> {
  await tx.insert(chatMessages).values(message)
  await publish(tx, chatTopic(message.room), 'message')
}

export interface ChatBan {
  playerId: number
  /** null = wszystkie pokoje. */
  room: string | null
  resets: number
  reason: string
  byId: number
}
const banIn = (playerId: number, room: string | null) =>
  and(eq(chatBans.playerId, playerId), room === null ? isNull(chatBans.room) : eq(chatBans.room, room))

/** Odbiera graczowi głos na podaną liczbę resetów i zapisuje to w jego dzienniku. */
export async function banFromChat(tx: Executor, ban: ChatBan): Promise<void> {
  await tx.delete(chatBans).where(banIn(ban.playerId, ban.room))
  const { byId, ...values } = ban
  await tx.insert(chatBans).values({ ...values, bannedById: byId })
  const by = (await playerRefs(tx, [byId])).get(byId)!
  await addLog(
    tx,
    ban.playerId,
    `Masz zakaz wchodzenia do karczmy na ${ban.resets} resetów z przyczyny: ${ban.reason}. Zablokował Cię: ${playerTag(by)}.`,
  )
}

/** Przywraca głos. Bez `room` zdejmuje wszystkie zakazy. Zwraca false, gdy gracz nie miał zakazu. */
export async function unbanFromChat(
  tx: Executor,
  playerId: number,
  byId: number,
  room?: string,
): Promise<boolean> {
  const where = room === undefined ? eq(chatBans.playerId, playerId) : banIn(playerId, room)
  const removed = await tx.delete(chatBans).where(where).returning()
  if (!removed.length) return false
  const by = (await playerRefs(tx, [byId])).get(byId)!
  await addLog(tx, playerId, `${playerTag(by)} odblokował Ci możliwość wchodzenia do karczmy.`)
  return true
}

/** Obowiązujący zakaz w danym pokoju: miejscowy albo ogólny. */
export async function activeChatBan(tx: Executor, playerId: number, room: string) {
  const [ban] = await tx
    .select()
    .from(chatBans)
    .where(and(eq(chatBans.playerId, playerId), or(isNull(chatBans.room), eq(chatBans.room, room))))
    .orderBy(desc(chatBans.resets))
    .limit(1)
  return ban ?? null
}

export async function chatBanList(tx: Executor) {
  const rows = await tx.select().from(chatBans).orderBy(chatBans.playerId, chatBans.id)
  const refs = await playerRefs(
    tx,
    rows.flatMap((row) => [row.playerId, row.bannedById]),
  )
  return rows.map(({ playerId, bannedById, ...ban }) => ({
    ...ban,
    player: refs.get(playerId)!,
    bannedBy: refs.get(bannedById!) ?? null,
  }))
}

/** Kasuje rozmowy z jednego pokoju albo ze wszystkich. */
export async function clearChat(tx: Executor, room?: string): Promise<void> {
  const removed = await tx
    .delete(chatMessages)
    .where(room === undefined ? undefined : eq(chatMessages.room, room))
    .returning({ room: chatMessages.room })
  for (const name of new Set(removed.map((message) => message.room))) {
    await publish(tx, chatTopic(name), 'message')
  }
}

export const ARCHIVE_PAGE = 30
/** Archiwum rozmów dla karczmarzy, razem z szeptami i ich adresatami. */
export async function chatArchive(tx: Executor, room: string, page = 1) {
  const [total] = await tx.select({ count: count() }).from(chatMessages).where(eq(chatMessages.room, room))
  const rows = await tx
    .select()
    .from(chatMessages)
    .where(eq(chatMessages.room, room))
    .orderBy(desc(chatMessages.id))
    .limit(ARCHIVE_PAGE)
    .offset((page - 1) * ARCHIVE_PAGE)
  const refs = await playerRefs(
    tx,
    rows.flatMap((row) => [row.senderId, row.recipientId]),
  )
  return {
    pages: Math.max(1, Math.ceil(total!.count / ARCHIVE_PAGE)),
    messages: rows.map(({ senderId, recipientId, ...message }) => ({
      ...message,
      sender: refs.get(senderId!) ?? null,
      recipient: refs.get(recipientId!) ?? null,
    })),
  }
}
