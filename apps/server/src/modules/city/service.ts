import { desc, eq } from 'drizzle-orm'
import { players } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { announcements } from './schema.ts'

export function latestAnnouncements(tx: Executor, limit = 10) {
  return tx
    .select({
      id: announcements.id,
      title: announcements.title,
      body: announcements.body,
      createdAt: announcements.createdAt,
      author: { id: players.id, name: players.name },
    })
    .from(announcements)
    .innerJoin(players, eq(players.id, announcements.authorId))
    .orderBy(desc(announcements.id))
    .limit(limit)
}
