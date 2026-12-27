import { sql } from 'drizzle-orm'
import { boolean, check, index, integer, pgTable, text } from 'drizzle-orm/pg-core'
import { at, authorRef, createdAt, id } from '../../core/schema.ts'
import { libraryTexts } from '../library/schema.ts'
import { articles } from '../newspaper/schema.ts'
import { polls } from '../polls/schema.ts'

/** Plotki: od gracza przez poczekalnię do publikacji podczas głównego resetu. */
export const gossip = pgTable(
  'gossip',
  {
    id: id(),
    authorId: authorRef(),
    title: text('title').notNull(),
    body: text('body').notNull(),
    fable: boolean('fable').notNull().default(false),
    acceptedAt: at('accepted_at'),
    publishedAt: at('published_at'),
    createdAt: createdAt(),
  },
  (t) => [index('gossip_published_idx').on(t.publishedAt)],
)
export type Gossip = typeof gossip.$inferSelect

/** Wieści od władz. Brak autora oznacza wieść ogłoszoną przez samą grę. */
export const updates = pgTable('updates', {
  id: id(),
  authorId: authorRef(),
  title: text('title').notNull(),
  body: text('body').notNull(),
  fable: boolean('fable').notNull().default(false),
  createdAt: createdAt(),
  editorId: authorRef('editor_id'),
  editedAt: at('edited_at'),
})
export type Update = typeof updates.$inferSelect

/** Wspólne komentarze; każdy dotyczy dokładnie jednego tekstu. */
export const comments = pgTable(
  'comments',
  {
    id: id(),
    authorId: authorRef(),
    body: text('body').notNull(),
    createdAt: createdAt(),
    gossipId: integer('gossip_id').references(() => gossip.id, { onDelete: 'cascade' }),
    updateId: integer('update_id').references(() => updates.id, { onDelete: 'cascade' }),
    articleId: integer('article_id').references(() => articles.id, { onDelete: 'cascade' }),
    textId: integer('text_id').references(() => libraryTexts.id, { onDelete: 'cascade' }),
    pollId: integer('poll_id').references(() => polls.id, { onDelete: 'cascade' }),
  },
  (t) => [
    index('comments_gossip_idx').on(t.gossipId),
    index('comments_update_idx').on(t.updateId),
    index('comments_article_idx').on(t.articleId),
    index('comments_text_idx').on(t.textId),
    index('comments_poll_idx').on(t.pollId),
    check(
      'comments_subject_check',
      sql`num_nonnulls(${t.gossipId}, ${t.updateId}, ${t.articleId}, ${t.textId}, ${t.pollId}) = 1`,
    ),
  ],
)
