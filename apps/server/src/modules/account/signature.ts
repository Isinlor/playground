import { CLASS_LABELS, RACE_LABELS } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { FastifyInstance } from 'fastify'
import { players } from '../../core/schema.ts'
import { db } from '../../db/client.ts'
import { publicClass } from '../character/service.ts'

const CACHE_SECONDS = 12 * 3600
/** Kolory tła, ramki i ozdób kolejnych stylów podpisu. */
const STYLES = {
  1: { from: '#3b1d14', to: '#0f0806', accent: '#c9a26b' },
  2: { from: '#16283d', to: '#060b12', accent: '#8fb3d9' },
  3: { from: '#1f3a22', to: '#081009', accent: '#a9c98a' },
} as const
type Style = keyof typeof STYLES
const isStyle = (value: number): value is Style => value in STYLES

const escapeXml = (text: string): string =>
  text.replace(/[&<>"']/g, (character) => `&#${character.charCodeAt(0)};`)

/** Skrzyżowane miecze w prawym rogu. */
const SWORDS =
  '<g stroke-width="3" stroke-linecap="round" opacity=".55"><path d="M222 20 272 80M272 20 222 80"/><path d="M228 66 238 76M266 66 256 76"/></g>'

function drawSignature(lines: readonly string[], style: Style): string {
  const { from, to, accent } = STYLES[style]
  const [name, ...rest] = lines.map(escapeXml)
  return `<svg xmlns="http://www.w3.org/2000/svg" width="300" height="100" viewBox="0 0 300 100" role="img" aria-label="${lines.map(escapeXml).join(', ')}">
<defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="${from}"/><stop offset="1" stop-color="${to}"/></linearGradient></defs>
<rect x="1.5" y="1.5" width="297" height="97" rx="6" fill="url(#g)" stroke="${accent}" stroke-width="2"/>
<g fill="none" stroke="${accent}">${SWORDS}</g>
<g fill="#fff" font-family="Verdana, DejaVu Sans, sans-serif" font-size="12">
<text x="14" y="30" font-size="15" font-weight="bold" fill="${accent}">${name}</text>
${rest.map((line, index) => `<text x="14" y="${56 + index * 22}">${line}</text>`).join('\n')}
</g></svg>`
}

/** Podpis z danymi postaci do wklejenia na forum lub stronę: `/podpis/:id?styl=1`. */
export async function signatureRoutes(app: FastifyInstance): Promise<void> {
  app.get<{ Params: { id: string }; Querystring: { styl?: string } }>(
    '/podpis/:id',
    async ({ params, query }, reply) => {
      const style = Number(query.styl ?? 1)
      if (!/^[1-9]\d{0,8}$/.test(params.id) || !isStyle(style)) {
        return reply.code(400).send({ error: 'Podaj ID gracza i styl podpisu od 1 do 3.' })
      }
      const [player] = await db
        .select()
        .from(players)
        .where(eq(players.id, Number(params.id)))
      if (!player) return reply.code(404).send({ error: 'Nie ma takiego gracza.' })
      const shownClass = await publicClass(db, player)
      const kind = [player.race && RACE_LABELS[player.race], shownClass && CLASS_LABELS[shownClass]]
      const lines = [
        `${player.name} (${player.id})`,
        kind.filter(Boolean).join(' ') || 'Tajemniczy wędrowiec',
        `Poziom ${player.level}. Wiek ${player.age}.`,
      ]
      return (
        reply
          .header('cache-control', `public, max-age=${CACHE_SECONDS}`)
          // Podpisy z założenia trafiają na obce strony.
          .header('cross-origin-resource-policy', 'cross-origin')
          .header('content-security-policy', "default-src 'none'; style-src 'unsafe-inline'; sandbox")
          .type('image/svg+xml; charset=utf-8')
          .send(drawSignature(lines, style))
      )
    },
  )
}
