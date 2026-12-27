import { index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { at, authorRef, createdAt, id, playerRef } from '../../core/schema.ts'

/** Działy „Głosu Orodlinu” w kolejności, w jakiej są drukowane. */
export const SECTIONS = [
  'news',
  'gossip',
  'court',
  'council',
  'rulers',
  'chronicle',
  'sensations',
  'humour',
  'interviews',
  'classifieds',
  'creative',
] as const
export type Section = (typeof SECTIONS)[number]

export const newspaperIssues = pgTable('newspaper_issues', {
  id: id(),
  publishedAt: at('published_at').notNull().defaultNow(),
})
export const articles = pgTable(
  'articles',
  {
    id: id(),
    /** null = artykuł czeka w redakcji na najbliższy numer. */
    issueId: integer('issue_id').references(() => newspaperIssues.id, { onDelete: 'cascade' }),
    section: text('section').$type<Section>().notNull(),
    title: text('title').notNull(),
    body: text('body').notNull(),
    authorId: authorRef(),
    editorId: authorRef('editor_id'),
    views: integer('views').notNull().default(0),
    createdAt: createdAt(),
  },
  (t) => [index('articles_issue_idx').on(t.issueId)],
)

/** Kiedy gracz zaglądał do gazety; pozwala wskazać komentarze dodane od poprzedniej wizyty. */
export const newspaperVisits = pgTable('newspaper_visits', {
  playerId: playerRef().primaryKey(),
  visitedAt: at('visited_at').notNull().defaultNow(),
  previousAt: at('previous_at'),
})
