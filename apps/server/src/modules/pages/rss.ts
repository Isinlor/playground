import { stripBBCode } from '@orodlin/shared'
import type { FastifyInstance } from 'fastify'
import { db } from '../../db/client.ts'
import { env } from '../../env.ts'
import { latestUpdates } from '../news/service.ts'

const ITEMS = 5
const escapeXml = (text: string): string =>
  text.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;')
const element = (name: string, value: string) => `<${name}>${escapeXml(value)}</${name}>`

/** Kanał RSS z pięcioma najnowszymi wieściami. */
export async function rssRoutes(app: FastifyInstance): Promise<void> {
  app.get('/rss.xml', async (_request, reply) => {
    const items = (await latestUpdates(db, ITEMS)).map((update) => {
      const link = `${env.PUBLIC_URL}/aktualnosci#wiesc-${update.id}`
      return [
        '<item>',
        element('title', update.title),
        element('link', link),
        `<guid isPermaLink="true">${escapeXml(link)}</guid>`,
        element('dc:creator', update.author.name),
        element('description', stripBBCode(update.body)),
        element('pubDate', update.createdAt.toUTCString()),
        '</item>',
      ].join('')
    })
    const channel = [
      element('title', 'Orodlin'),
      element('link', env.PUBLIC_URL),
      element('description', 'Najnowsze wieści z Królestwa Orodlin'),
      element('language', 'pl'),
      ...items,
    ].join('\n')
    return reply
      .type('application/rss+xml; charset=utf-8')
      .send(
        `<?xml version="1.0" encoding="UTF-8"?>\n<rss version="2.0" xmlns:dc="http://purl.org/dc/elements/1.1/"><channel>\n${channel}\n</channel></rss>\n`,
      )
  })
}
