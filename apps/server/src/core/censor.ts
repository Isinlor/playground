import type { Executor } from '../db/client.ts'
import { badWords } from './schema.ts'

const REPLACEMENT = '[kwiatek]'
const escapeRegExp = (text: string): string => text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
/** Gracze rozdzielali wulgaryzmy pustymi znacznikami: ku[b][/b]rwa. */
const EMPTY_TAGS = /\[(b|i|u|s|quote|center)\]\[\/\1\]/gi

/** Zamienia każde słowo zawierające wulgaryzm na „[kwiatek]”. */
export async function censor(tx: Executor, text: string): Promise<string> {
  const words = await tx.select().from(badWords)
  if (!words.length) return text
  const pattern = words.map(({ word }) => escapeRegExp(word)).join('|')
  return text
    .replace(EMPTY_TAGS, '')
    .replace(new RegExp(`[^\\s[\\]]*(?:${pattern})[^\\s[\\]]*`, 'giu'), REPLACEMENT)
}
