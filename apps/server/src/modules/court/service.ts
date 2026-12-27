import { like } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { courtTexts } from './schema.ts'

/** Kodeks Orodlin jest zarazem regulaminem gry, dostępnym także dla gości. */
export async function orodlinCode(tx: Executor) {
  const [code] = await tx
    .select({ title: courtTexts.title, body: courtTexts.body, updatedAt: courtTexts.updatedAt })
    .from(courtTexts)
    .where(like(courtTexts.title, 'Kodeks Orodlin%'))
    .orderBy(courtTexts.id)
    .limit(1)
  return code ?? null
}
