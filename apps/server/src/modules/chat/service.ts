import type { Executor } from '../../db/client.ts'

export const CHAT_ROOMS = ['izba', 'piwnica'] as const
export type ChatRoom = (typeof CHAT_ROOMS)[number]

/** Ile osób siedzi teraz w poszczególnych izbach tawerny. */
export async function chatRoomCounts(_tx: Executor): Promise<Record<ChatRoom, number>> {
  return { izba: 0, piwnica: 0 }
}
