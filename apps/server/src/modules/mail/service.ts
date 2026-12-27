import { and, count, eq, isNull } from 'drizzle-orm'
import { playerTopic, publish } from '../../core/bus.ts'
import type { Executor } from '../../db/client.ts'
import { mailBlocks, mailMessages } from './schema.ts'

/** Liczba nieprzeczytanych wiadomości pokazywana w menu. */
export async function unreadMailCount(tx: Executor, playerId: number): Promise<number> {
  const [row] = await tx
    .select({ total: count() })
    .from(mailMessages)
    .where(and(eq(mailMessages.ownerId, playerId), isNull(mailMessages.readAt)))
  return row!.total
}

/** Wkłada list do skrzynki odbiorcy. Zwraca false, gdy odbiorca blokuje pocztę od nadawcy. */
export async function sendMail(
  tx: Executor,
  mail: { fromId: number; toId: number; title: string; body: string },
): Promise<boolean> {
  const [blocked] = await tx
    .select({ id: mailBlocks.blockedId })
    .from(mailBlocks)
    .where(and(eq(mailBlocks.playerId, mail.toId), eq(mailBlocks.blockedId, mail.fromId)))
  if (blocked) return false
  await tx
    .insert(mailMessages)
    .values({ ownerId: mail.toId, senderId: mail.fromId, title: mail.title, body: mail.body })
  await publish(tx, playerTopic(mail.toId), 'mail')
  return true
}
