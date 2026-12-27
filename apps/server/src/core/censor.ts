import type { Permission } from '@orodlin/shared'
import { content } from './seed.ts'

/** Tym słowem gra zastępuje przekleństwa. */
export const CENSORED = '[kwiatek]'

let pattern: Promise<RegExp> | undefined
async function badWords(): Promise<RegExp> {
  const words = (await content<string>('bad-words')).map((word) => word.replaceAll('.', '\\.'))
  // Znika cały wyraz, w którym kryje się przekleństwo; interpunkcja i znaczniki BBCode zostają.
  return new RegExp(`[\\p{L}\\p{N}]*(?:${words.join('|')})[\\p{L}\\p{N}]*`, 'giu')
}

/**
 * Zamienia wulgaryzmy na [kwiatek]. Puste pary znaczników („ku[b][/b]rwa”) są wcześniej
 * usuwane, żeby nie dało się nimi obejść cenzury.
 */
export async function censor(text: string, permissions?: ReadonlySet<Permission>): Promise<string> {
  if (permissions?.has('omitCenshorship')) return text
  pattern ??= badWords()
  let joined = text
  for (let previous = ''; previous !== joined; ) {
    previous = joined
    joined = joined.replace(/\[([a-z]+)(?:=[^\]]*)?\]\[\/\1\]/gi, '')
  }
  return joined.replace(await pattern, CENSORED)
}
