import { and, eq, lt, ne, or, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { players, sessions } from '../../core/schema.ts'
import { removeImage } from '../../core/uploads.ts'
import { accountTokens, bans, loginAttempts } from './schema.ts'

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
  /** Konta zablokowane po ID lub adresie e-mail znikają; z blokad zostają tylko te na adresy. */
  async newEra(tx) {
    const banned = or(
      and(eq(bans.kind, 'id'), sql`${bans.value} = ${players.id}::text`),
      and(eq(bans.kind, 'email'), sql`lower(${bans.value}) = lower(${players.email})`),
    )
    const removed = await tx
      .delete(players)
      .where(sql`exists (select 1 from ${bans} where ${banned})`)
      .returning({ avatar: players.avatar })
    for (const { avatar } of removed) await removeImage(avatar)
    await tx.delete(bans).where(ne(bans.kind, 'email'))
    await tx.delete(accountTokens)
  },
}
