import { eq, lte, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { getSetting, setSetting } from '../../core/settings.ts'
import {
  brokenEngagements,
  chapelBans,
  chapelGuests,
  chapelInvitations,
  chapelMessages,
  marriages,
  widowhoods,
} from './schema.ts'

export const hooks: ModuleHooks = {
  /** Mijają zaproszenia i zakazy, a świeżo zawarte małżeństwo zwalnia kaplicę. */
  async every(tx) {
    for (const table of [chapelInvitations, chapelBans]) {
      await tx.update(table).set({ resets: sql`${table.resets} - 1` })
      await tx.delete(table).where(lte(table.resets, 0))
    }
    const current = await getSetting(tx, 'currentMarriage')
    if (current === null) return
    const [couple] = await tx.select().from(marriages).where(eq(marriages.id, current))
    if (!couple || couple.marriedAt) await setSetting(tx, 'currentMarriage', null)
  },
  async newEra(tx) {
    for (const table of [
      marriages,
      brokenEngagements,
      widowhoods,
      chapelMessages,
      chapelInvitations,
      chapelBans,
      chapelGuests,
    ]) {
      await tx.delete(table)
    }
  },
}
