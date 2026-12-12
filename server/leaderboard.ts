// =============================================================================
// Banners of Aethra — leaderboard (agent: server-social), SPEC 2.9.
//
// Every player's score comes from computeScore (shared/rules.ts) and is written to PlayerState.score
// (players see it as PlayerPublic.score). Ranking: score descending, ties by name, ranks 1..n; the top
// LEADERBOARD_SIZE entries form the list. tick() recomputes every 30 s (first run shortly after start)
// and broadcasts the list when it changed; sendTo() answers logins and requestLeaderboard.
// =============================================================================
import { LEADERBOARD_SIZE } from '../shared/constants';
import { computeScore } from '../shared/rules';
import type { Hero, LeaderboardEntry, WorldObject } from '../shared/types';
import type { LeaderboardApi, PlayerState, ServerContext, WorldState } from './types';
import { getOwn, guard } from './social';

/** Recompute + broadcast period (SPEC 2.9). */
export const LEADERBOARD_INTERVAL_MS = 30_000;
/** Delay of the first run after the first tick ("soon after start"). */
export const LEADERBOARD_FIRST_RUN_MS = 2_000;
/** sendTo recomputes when the cached list is older than this, which also bounds what spamming
 *  requestLeaderboard can cost (at most one computation per this period). */
export const LEADERBOARD_REFRESH_MS = 5_000;

interface Row {
  player: PlayerState;
  score: number;
  towns: number;
  heroes: number;
  topHeroLevel: number;
}

function pushTo<T>(map: Map<string, T[]>, key: string, value: T): void {
  const list = map.get(key);
  if (list) list.push(value);
  else map.set(key, [value]);
}

/** Case-insensitive name order, then exact name, so the ranking is total and deterministic. */
function compareNames(a: string, b: string): number {
  const la = a.toLowerCase();
  const lb = b.toLowerCase();
  if (la !== lb) return la < lb ? -1 : 1;
  return a < b ? -1 : a > b ? 1 : 0;
}

function compareRows(a: Row, b: Row): number {
  return b.score - a.score
    || compareNames(String(a.player.name), String(b.player.name))
    || (a.player.id < b.player.id ? -1 : a.player.id > b.player.id ? 1 : 0);
}

function allianceTagOf(world: WorldState, player: PlayerState): string | null {
  const alliance = player.allianceId === null ? undefined : getOwn(world.alliances, player.allianceId);
  return alliance && alliance.members.includes(player.id) ? alliance.tag : null;
}

function copyEntries(entries: readonly LeaderboardEntry[]): LeaderboardEntry[] {
  return entries.map((e) => ({ ...e }));
}

export function createLeaderboard(ctx: ServerContext): LeaderboardApi {
  let entries: LeaderboardEntry[] | null = null;
  let computedAt = 0;
  let nextRunAt: number | null = null;
  let broadcastJson = '';
  /** Players whose score cannot be computed (corrupt data); logged once until it works again. */
  const failing = new Set<string>();

  /** computeScore for one player; on corrupt data the previous score is kept instead of failing everyone. */
  function scoreOf(player: PlayerState, objects: WorldObject[], heroes: Hero[]): number {
    const previous = Number.isFinite(player.score) ? player.score : 0;
    try {
      const score = computeScore(player.id, objects, heroes);
      if (!Number.isFinite(score)) throw new Error(`non-finite score ${score}`);
      failing.delete(player.id);
      return score;
    } catch (err) {
      if (!failing.has(player.id)) {
        failing.add(player.id);
        console.error(`[leaderboard] cannot compute the score of player ${player.id}; keeping ${previous}:`, err);
      }
      return previous;
    }
  }

  function computeNow(): LeaderboardEntry[] {
    const world = ctx.world;
    // One pass over the world instead of one per player.
    const objectsByOwner = new Map<string, WorldObject[]>();
    for (const o of Object.values(world.objects)) {
      if ((o.kind === 'town' || o.kind === 'mine') && typeof o.owner === 'string') pushTo(objectsByOwner, o.owner, o);
    }
    const heroesByOwner = new Map<string, Hero[]>();
    for (const h of Object.values(world.heroes)) {
      if (typeof h.owner === 'string') pushTo(heroesByOwner, h.owner, h);
    }

    const rows: Row[] = [];
    const changed: string[] = [];
    for (const player of Object.values(world.players)) {
      const objects = objectsByOwner.get(player.id) ?? [];
      const heroes = heroesByOwner.get(player.id) ?? [];
      const score = scoreOf(player, objects, heroes);
      if (player.score !== score) {
        player.score = score;
        changed.push(player.id);
      }
      rows.push({
        player,
        score,
        towns: objects.filter((o) => o.kind === 'town').length,
        heroes: heroes.length,
        topHeroLevel: heroes.reduce((top, h) => (Number.isFinite(h.level) && h.level > top ? h.level : top), 0),
      });
    }
    rows.sort(compareRows);

    entries = rows.slice(0, LEADERBOARD_SIZE).map((r, i) => ({
      rank: i + 1,
      playerId: r.player.id,
      name: r.player.name,
      faction: r.player.faction,
      color: r.player.color,
      allianceTag: allianceTagOf(world, r.player),
      score: r.score,
      towns: r.towns,
      heroes: r.heroes,
      topHeroLevel: r.topHeroLevel,
    }));
    computedAt = ctx.now();

    if (changed.length > 0) {
      ctx.markDirty(); // PlayerPublic.score is part of every player's view
      for (const id of changed) ctx.markPlayerDirty(id);
    }
    return entries;
  }

  return {
    compute(): LeaderboardEntry[] {
      try {
        return copyEntries(computeNow());
      } catch (err) {
        console.error('[leaderboard] compute failed:', err);
        return copyEntries(entries ?? []);
      }
    },

    sendTo(playerId: string): void {
      guard(ctx, 'leaderboard', 'sendTo', null, () => {
        const list = entries === null || !(ctx.now() - computedAt < LEADERBOARD_REFRESH_MS) ? computeNow() : entries;
        ctx.hub.sendTo(playerId, { t: 'leaderboard', entries: copyEntries(list) });
      });
    },

    tick(now: number): void {
      guard(ctx, 'leaderboard', 'tick', null, () => {
        if (!Number.isFinite(now)) return;
        if (nextRunAt === null) nextRunAt = now + LEADERBOARD_FIRST_RUN_MS;
        // Not due yet, unless the clock jumped backwards (the next run would be over one period away).
        if (now < nextRunAt && nextRunAt - now <= LEADERBOARD_INTERVAL_MS) return;
        nextRunAt = now + LEADERBOARD_INTERVAL_MS;
        const list = computeNow();
        const json = JSON.stringify(list);
        if (json === broadcastJson) return; // nothing new for anyone
        broadcastJson = json;
        ctx.hub.broadcast({ t: 'leaderboard', entries: copyEntries(list) });
      });
    },
  };
}
