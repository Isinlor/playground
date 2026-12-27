import { lt } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { sessions } from '../../core/schema.ts'
import { accountTokens, loginAttempts } from './schema.ts'

const HISTORY_DAYS = 21

export const hooks: ModuleHooks = {
  async daily(tx) {
    const now = new Date()
    await tx.delete(sessions).where(lt(sessions.expiresAt, now))
    await tx.delete(accountTokens).where(lt(accountTokens.expiresAt, now))
    await tx
      .delete(loginAttempts)
      .where(lt(loginAttempts.createdAt, new Date(now.getTime() - HISTORY_DAYS * 24 * 3600_000)))
  },
}
