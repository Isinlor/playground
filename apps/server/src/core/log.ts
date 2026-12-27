import type { LogCategory } from '@orodlin/shared'
import type { Executor } from '../db/client.ts'
import { playerTopic, publish } from './bus.ts'
import { logEntries } from './schema.ts'

/** Dopisuje wpis do dziennika gracza (BBCode) i powiadamia jego przeglądarkę. */
export async function addLog(
  tx: Executor,
  playerId: number,
  body: string,
  category: LogCategory = 'other',
): Promise<void> {
  await tx.insert(logEntries).values({ playerId, body, category })
  await publish(tx, playerTopic(playerId), 'log')
}
