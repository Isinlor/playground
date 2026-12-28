import { lte, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { chatBans, chatMessages, chatPresence } from './schema.ts'

export const hooks: ModuleHooks = {
  /** Zakazy wygasają po odsiedzeniu podanej liczby resetów. */
  async every(tx) {
    await tx.update(chatBans).set({ resets: sql`${chatBans.resets} - 1` })
    await tx.delete(chatBans).where(lte(chatBans.resets, 0))
  },
  async newEra(tx) {
    for (const table of [chatMessages, chatPresence, chatBans]) await tx.delete(table)
  },
}
