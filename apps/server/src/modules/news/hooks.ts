import { and, asc, eq, isNotNull, isNull } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { markNew } from '../../core/visits.ts'
import { gossip } from './schema.ts'

export const hooks: ModuleHooks = {
  /** Codziennie w obieg trafia jedna, najdłużej czekająca plotka spośród zaakceptowanych. */
  async daily(tx) {
    const [next] = await tx
      .select({ id: gossip.id })
      .from(gossip)
      .where(and(isNotNull(gossip.acceptedAt), isNull(gossip.publishedAt)))
      .orderBy(asc(gossip.id))
      .limit(1)
    if (!next) return
    await tx.update(gossip).set({ publishedAt: new Date() }).where(eq(gossip.id, next.id))
    await markNew(tx, 'news')
  },
}
