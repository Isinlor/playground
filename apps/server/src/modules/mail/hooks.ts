import { and, eq, exists, isNotNull, lt, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { mailBans, mailBlocks, mailCopies, mailMessages, mailThreads } from './schema.ts'
import { purgeAbandonedMail } from './service.ts'

export const hooks: ModuleHooks = {
  /** Przeczytane i niezapisane listy starsze niż trzy tygodnie znikają ze skrzynek. */
  async daily(tx) {
    const old = tx
      .select({ one: sql`1` })
      .from(mailMessages)
      .where(
        and(
          eq(mailMessages.id, mailCopies.messageId),
          lt(mailMessages.createdAt, sql`now() - interval '3 weeks'`),
        ),
      )
    await tx
      .delete(mailCopies)
      .where(and(isNotNull(mailCopies.readAt), eq(mailCopies.saved, false), exists(old)))
    await purgeAbandonedMail(tx)
  },
  async newEra(tx) {
    for (const table of [mailThreads, mailBlocks, mailBans]) await tx.delete(table)
  },
}
