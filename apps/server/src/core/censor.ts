import type { Permission } from '@orodlin/shared'
import type { Executor } from '../db/client.ts'
import { badWords } from './schema.ts'

/** Tym słowem gra zastępuje przekleństwa. */
export const CENSORED = '[kwiatek]'

const escapeRegExp = (text: string): string => text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')

/**
 * Zamienia podane wulgaryzmy na [kwiatek]. Znika cały wyraz, w którym kryje się przekleństwo;
 * interpunkcja i znaczniki BBCode zostają. Puste pary znaczników („ku[b][/b]rwa”) są wcześniej
 * usuwane, żeby nie dało się nimi obejść cenzury.
 */
export function censorWords(text: string, words: readonly string[]): string {
  let joined = text
  for (let previous = ''; previous !== joined; ) {
    previous = joined
    joined = joined.replace(/\[([a-z]+)(?:=[^\]]*)?\]\[\/\1\]/gi, '')
  }
  if (!words.length) return joined
  const pattern = words.map(escapeRegExp).join('|')
  return joined.replace(new RegExp(`[\\p{L}\\p{N}]*(?:${pattern})[\\p{L}\\p{N}]*`, 'giu'), CENSORED)
}

/** Cenzuruje tekst gracza słowami z listy władz. Kto ma prawo pomijać cenzurę, pisze, co chce. */
export async function censor(
  tx: Executor,
  text: string,
  permissions?: ReadonlySet<Permission>,
): Promise<string> {
  if (permissions?.has('omitCenshorship')) return text
  const words = await tx.select().from(badWords)
  return censorWords(
    text,
    words.map(({ word }) => word),
  )
}
