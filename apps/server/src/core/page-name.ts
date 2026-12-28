import { PLACES } from '@orodlin/shared'

/** Strony spoza `PLACES`, na których może przebywać gracz. */
const OTHER_PAGES: Record<string, string> = {
  '/gracz': 'Profil mieszkańca',
  '/moj-klan': 'Siedziba klanu',
  '/panel': 'Komnaty władz',
}
const NAMES = new Map([
  ...Object.values(PLACES).map(({ path, label }) => [path, label] as const),
  ...Object.entries(OTHER_PAGES),
])

/**
 * Nazwa strony zgłoszonej przez przeglądarkę. Inni gracze ją widzą, więc zamiast
 * dowolnego tekstu przyjmujemy tylko ścieżki znane grze.
 */
export function pageName(header: string | string[] | undefined): string | null {
  const [, section] = /^(\/[a-z-]+)/.exec(String(header ?? '')) ?? []
  return NAMES.get(section ?? '') ?? null
}
