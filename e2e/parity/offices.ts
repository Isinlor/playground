import { eq, sql, sum } from 'drizzle-orm'
import { companion, place } from './company.ts'
import { forgetLegacyCache, legacyRows, legacyRun } from './legacy.ts'
import { modernDb, schema } from './modern.ts'
import type { Extra, Pair } from './scenario.ts'

/** Władze krainy i to, czym nagradzają albo karzą gracza. */

/**
 * Rangi mają numery `rbacGroups`, wspólne dla obu gier. Zostają na zawsze, więc noszą je osobne postacie:
 * bohater scenariusza zawsze jest zwykłym mieszkańcem. Do kaplicy wchodzą tylko uczestnicy fabuły (ranga 3).
 */
const OFFICES = {
  groom: { nth: 5, roles: [3], gender: 'male' },
  bride: { nth: 6, roles: [3], gender: 'female' },
  rival: { nth: 7, roles: [3], gender: 'female' },
  priest: { nth: 8, roles: [3, 17], gender: 'male' },
  ruler: { nth: 9, roles: [1], gender: 'male' },
} as const
type Office = keyof typeof OFFICES

const appointed = new WeakSet<Pair>()
/** Postać sprawująca urząd; mianuje ją pierwsze wywołanie. */
export async function official(pair: Pair, office: Office): Promise<Pair> {
  const { nth, roles, gender } = OFFICES[office]
  const holder = await companion(pair, nth)
  if (!appointed.has(holder)) {
    await legacyRun(
      roles
        .map((role) => `REPLACE INTO rbacUsersGroups (userId, groupId) VALUES (${holder.legacy.id}, ${role})`)
        .join(';'),
    )
    await modernDb
      .insert(schema.playerRoles)
      .values(roles.map((roleId) => ({ playerId: holder.modern.id, roleId })))
      .onConflictDoNothing()
    await forgetLegacyCache()
    await place(holder, { player: { gender } })
    appointed.add(holder)
  }
  return holder
}

/** Zakaz w tawernie: `null` obejmuje wszystkie izby. */
export interface ChatBan {
  room: 'izba' | 'piwnica' | null
  resets: number
}
/** Zapomina o dawnych nagrodach i karach, a potem ustawia podane. */
export async function clearRecord(
  { legacy, modern }: Pair,
  { reputation = 0, bans = [] }: { reputation?: number; bans?: ChatBan[] } = {},
): Promise<void> {
  await legacyRun(
    [
      `DELETE FROM reputation WHERE player_id=${legacy.id}`,
      `DELETE FROM chat_config WHERE gracz=${legacy.id}`,
      ...(reputation
        ? [`INSERT INTO reputation (player_id, points) VALUES (${legacy.id}, ${reputation})`]
        : []),
      ...bans.map(
        ({ room, resets }) =>
          `INSERT INTO chat_config (gracz, resets, room) VALUES (${legacy.id}, ${resets}, '${room ?? ''}')`,
      ),
    ].join(';'),
  )
  const { chatBans, reputationEntries } = schema
  const playerId = modern.id
  await modernDb.delete(reputationEntries).where(eq(reputationEntries.playerId, playerId))
  await modernDb.delete(chatBans).where(eq(chatBans.playerId, playerId))
  if (reputation) {
    await modernDb.insert(reputationEntries).values({ playerId, points: reputation, description: '' })
  }
  if (bans.length) await modernDb.insert(chatBans).values(bans.map((ban) => ({ playerId, ...ban })))
}

/** Reputacja i zakazy, do pola `extra` scenariusza. */
export async function readRecord({ legacy, modern }: Pair): Promise<Extra> {
  const describe = (reputation: unknown, bans: { room: string | null; resets: number }[]) => ({
    reputacja: Number(reputation ?? 0),
    ...Object.fromEntries(
      bans.map(({ room, resets }) => [`zakaz w tawernie, ${room || 'wszystkie izby'}`, resets]),
    ),
  })
  const { chatBans, reputationEntries } = schema
  const [points] = await legacyRows<{ sum: number }>(
    `SELECT SUM(points) AS sum FROM reputation WHERE player_id=${legacy.id}`,
  )
  const [score] = await modernDb
    .select({ sum: sum(reputationEntries.points) })
    .from(reputationEntries)
    .where(eq(reputationEntries.playerId, modern.id))
  return {
    legacy: describe(
      points!.sum,
      await legacyRows(`SELECT room, resets FROM chat_config WHERE gracz=${legacy.id}`),
    ),
    modern: describe(
      score!.sum,
      await modernDb.select().from(chatBans).where(eq(chatBans.playerId, modern.id)),
    ),
  }
}

/** Kupony loterii i ograniczenia konta, których nie ma w opisie stanu gracza, do pola `extra` scenariusza. */
export async function readHoldings({ legacy, modern }: Pair): Promise<Extra> {
  const [before] = await legacyRows<Record<string, number>>(
    `SELECT (SELECT COUNT(*) FROM lottery WHERE owner=${legacy.id}) AS 'kupony loterii',
       immu='Y' AS 'immunitet', \`freeze\` AS 'zamrożenie'
     FROM players WHERE id=${legacy.id}`,
  )
  const [after] = await modernDb.execute<Record<string, number>>(
    sql`select (select count(*)::int from lottery_coupons where player_id = ${modern.id}) as "kupony loterii",
          immune::int as "immunitet", frozen_days as "zamrożenie"
        from players where id = ${modern.id}`,
  )
  return { legacy: { ...before! }, modern: { ...after! } }
}
