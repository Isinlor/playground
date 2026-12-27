import { createHash, randomBytes } from 'node:crypto'
import { and, eq, gt } from 'drizzle-orm'
import { fail } from '../../core/errors.ts'
import type { Executor } from '../../db/client.ts'
import { accountTokens, type TokenKind } from './schema.ts'

const digest = (token: string) => createHash('sha256').update(token).digest('hex')

export async function issueToken(
  tx: Executor,
  kind: TokenKind,
  options: { playerId?: number; data?: Record<string, string>; hours: number },
): Promise<string> {
  const token = randomBytes(24).toString('base64url')
  await tx.insert(accountTokens).values({
    tokenHash: digest(token),
    kind,
    playerId: options.playerId ?? null,
    data: options.data ?? {},
    expiresAt: new Date(Date.now() + options.hours * 3600_000),
  })
  return token
}

export async function peekToken(tx: Executor, kind: TokenKind, token: string) {
  const [row] = await tx
    .select()
    .from(accountTokens)
    .where(
      and(
        eq(accountTokens.tokenHash, digest(token)),
        eq(accountTokens.kind, kind),
        gt(accountTokens.expiresAt, new Date()),
      ),
    )
  return row
}

/** Zużywa token; każdy działa tylko raz. */
export async function consumeToken(tx: Executor, kind: TokenKind, token: string) {
  const row = await peekToken(tx, kind, token)
  if (!row) fail('Odnośnik wygasł albo został już użyty.')
  await tx.delete(accountTokens).where(eq(accountTokens.tokenHash, row.tokenHash))
  return row
}
