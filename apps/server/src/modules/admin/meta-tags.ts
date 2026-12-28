import { readFile } from 'node:fs/promises'
import { join } from 'node:path'
import { getSettings } from '../../core/settings.ts'
import { db } from '../../db/client.ts'

const ENTITIES: Record<string, string> = { '&': '&amp;', '"': '&quot;', '<': '&lt;', '>': '&gt;' }
const escapeHtml = (text: string) => text.replace(/[&"<>]/g, (character) => ENTITIES[character]!)
const metaTag = (name: string, content: string) => `<meta name="${name}" content="${escapeHtml(content)}" />`

const DESCRIPTION = /<meta\s+name="description"[^>]*>/

/** Strona startowa klienta z opisem i słowami kluczowymi ustawionymi przez władze. */
export async function indexPage(webRoot: string): Promise<string> {
  const html = await readFile(join(webRoot, 'index.html'), 'utf8')
  const { metaKeywords, metaDescription } = await getSettings(db, 'metaKeywords', 'metaDescription')
  const described = metaDescription
    ? html.replace(DESCRIPTION, () => metaTag('description', metaDescription))
    : html
  if (!metaKeywords) return described
  return described.replace('</head>', () => `  ${metaTag('keywords', metaKeywords)}\n  </head>`)
}
