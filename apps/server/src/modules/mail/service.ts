import { and, count, eq, inArray, isNull, notExists, type SQL, sql } from 'drizzle-orm'
import { playerTopic, publish } from '../../core/bus.ts'
import { censor } from '../../core/censor.ts'
import type { Executor } from '../../db/client.ts'
import { mailBans, mailBlocks, mailCopies, mailMessages, mailThreads } from './schema.ts'

export const MAX_SUBJECT = 50
const SUBJECT_FROM_BODY = 20

/** Liczba nieprzeczytanych wiadomości pokazywana w menu. */
export async function unreadMailCount(tx: Executor, playerId: number): Promise<number> {
  const [row] = await tx
    .select({ count: count() })
    .from(mailCopies)
    .where(and(eq(mailCopies.ownerId, playerId), isNull(mailCopies.readAt)))
  return row!.count
}

export interface OutgoingLetter {
  from: number
  to: number | readonly number[]
  /** Pusty temat zastępuje początek treści. */
  subject: string
  /** BBCode. */
  body: string
  /** Zachowaj egzemplarz u autora (listy pisane ręcznie). Listy systemowe widzi tylko odbiorca. */
  keepCopy?: boolean
  official?: boolean
}

/** Dostarcza list bez sprawdzania blokad. Każdy odbiorca dostaje własny wątek. */
export async function sendMail(tx: Executor, letter: OutgoingLetter): Promise<void> {
  const recipients = [...new Set(typeof letter.to === 'number' ? [letter.to] : letter.to)]
  if (!recipients.length) return
  const subject = letter.subject.trim() || `${letter.body.trim().slice(0, SUBJECT_FROM_BODY)}...`
  const threads = await tx
    .insert(mailThreads)
    .values(recipients.map(() => ({ subject, official: letter.official ?? false })))
    .returning({ id: mailThreads.id })
  for (const [index, to] of recipients.entries()) {
    await addMessage(tx, threads[index]!.id, { ...letter, to })
  }
}

/** Dopisuje list do wątku i zostawia egzemplarze w skrzynkach. */
export async function addMessage(
  tx: Executor,
  threadId: number,
  message: { from: number; to: number; body: string; keepCopy?: boolean },
): Promise<void> {
  const [row] = await tx
    .insert(mailMessages)
    .values({
      threadId,
      senderId: message.from,
      recipientId: message.to,
      body: await censor(tx, message.body),
    })
    .returning({ id: mailMessages.id })
  const messageId = row!.id
  await tx.insert(mailCopies).values({ messageId, ownerId: message.to })
  if (message.keepCopy) {
    await tx.insert(mailCopies).values({ messageId, ownerId: message.from, readAt: new Date() })
  }
  await publish(tx, playerTopic(message.to), 'mail')
}

/** Usuwa listy, których nikt już nie trzyma w skrzynce, i puste wątki. Bez `messageIds` sprawdza wszystkie. */
export async function purgeAbandonedMail(tx: Executor, messageIds?: number[]): Promise<void> {
  const copies = tx.select({ one: sql`1` }).from(mailCopies).where(eq(mailCopies.messageId, mailMessages.id))
  const removed = await tx
    .delete(mailMessages)
    .where(and(messageIds ? inArray(mailMessages.id, messageIds) : undefined, notExists(copies)))
    .returning({ threadId: mailMessages.threadId })
  const threadIds = [...new Set(removed.map((message) => message.threadId))]
  if (!threadIds.length) return
  const messages = tx
    .select({ one: sql`1` })
    .from(mailMessages)
    .where(eq(mailMessages.threadId, mailThreads.id))
  await tx.delete(mailThreads).where(and(inArray(mailThreads.id, threadIds), notExists(messages)))
}

/** Wyrzuca wskazane egzemplarze listów ze skrzynek. */
export async function deleteCopies(tx: Executor, where: SQL | undefined): Promise<void> {
  const removed = await tx.delete(mailCopies).where(where).returning({ id: mailCopies.messageId })
  if (removed.length) {
    await purgeAbandonedMail(
      tx,
      removed.map((copy) => copy.id),
    )
  }
}

/** Zakaz pisania listów (panel władz). */
export async function banFromMail(tx: Executor, playerId: number): Promise<void> {
  await tx.insert(mailBans).values({ playerId }).onConflictDoNothing()
}
export async function unbanFromMail(tx: Executor, playerId: number): Promise<boolean> {
  return (await tx.delete(mailBans).where(eq(mailBans.playerId, playerId)).returning()).length > 0
}
export async function mailBannedPlayers(tx: Executor): Promise<number[]> {
  const rows = await tx.select().from(mailBans).orderBy(mailBans.playerId)
  return rows.map((row) => row.playerId)
}
/** Którzy z podanych graczy nie chcą listów od nadawcy. */
export async function blockingMailFrom(
  tx: Executor,
  senderId: number,
  recipients: readonly number[],
): Promise<Set<number>> {
  const rows = await tx
    .select({ id: mailBlocks.ownerId })
    .from(mailBlocks)
    .where(and(eq(mailBlocks.blockedId, senderId), inArray(mailBlocks.ownerId, [...recipients])))
  return new Set(rows.map((row) => row.id))
}
export async function isMailBanned(tx: Executor, playerId: number): Promise<boolean> {
  const rows = await tx.select().from(mailBans).where(eq(mailBans.playerId, playerId))
  return rows.length > 0
}
