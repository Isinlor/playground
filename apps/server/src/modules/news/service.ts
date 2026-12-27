import type { Executor } from '../../db/client.ts'
import { newsUpdates } from './schema.ts'

/** Ogłasza wieść na stronie wieści. */
export async function publishUpdate(
  tx: Executor,
  update: { authorId: number | null; signature: string; title: string; body: string },
): Promise<void> {
  await tx.insert(newsUpdates).values(update)
}
