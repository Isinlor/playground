// =============================================================================
// View synchronization (agent: server-core). SPEC 2.4 + 4 "Sync".
//
// What a player sees (recomputed on every flush for each online, initialized connection):
//   - objects: every world object with at least one tile (visit or footprint) in the player's explored
//     set, in its CURRENT state; towns not owned by the player are sanitized (available = {},
//     guildSpells = [], tavernOffers = []);
//   - heroes: own heroes as full Hero records; heroes of alliance members as HeroPublic; any other hero
//     as HeroPublic only while it stands on a tile currently visible to the player's vision group;
//   - players: every PlayerPublic (with the online flag);
//   - explored tiles: everything currently visible to the vision group (player + alliance) becomes
//     explored; newly explored tiles are sent as `revealed` (or `exploredFull` when there are many);
//   - `you` (PlayerPrivate) whenever its JSON changed.
// Each entity is JSON-stringified at most once per flush (per variant) and every connection keeps a
// Map<key, json> of what it was sent; a sync message only carries the differences. Sync messages are
// assembled from the cached JSON strings (no re-serialization per connection).
//
// Flushes are throttled: markDirty() schedules one within FLUSH_INTERVAL_MS (max 10 Hz). Game events
// queued with queueEvent()/queueEventAll() are delivered right AFTER the sync of the same flush, so the
// client state already reflects whatever the event is about.
// =============================================================================
import type { GameEvent, Hero, HeroPublic, PlayerPrivate, PlayerPublic, TownObj, WorldObject } from '../shared/types';
import { isObjectExplored, visionSources, type VisionSource } from '../shared/visibility';
import type { PlayerState } from './types';
import type { CoreContext } from './context';
import type { ClientConnection } from './session';
import { getOwn } from './game/util';
import { allianceGroup, groupKey, groupVisible, sourcesSee } from './game/vision';

export const FLUSH_INTERVAL_MS = 100;
/** More newly explored tiles than this are sent as a full bitset instead of an index list. */
export const REVEALED_LIST_MAX = 2048;
/** Safety cap for queued events (oldest dropped). */
const MAX_QUEUED_EVENTS = 5000;

/** Per-connection record of what the client was sent. */
export interface ConnectionView {
  /** True once `init` was sent; only initialized connections receive syncs. */
  initialized: boolean;
  /** Entity key -> JSON of the data last sent. */
  sent: Map<string, string>;
  /** Explored bitset as known by the client. */
  sentExplored: Uint8Array | null;
  /** JSON of the last `you` record sent. */
  youJson: string | null;
}

export function newConnectionView(): ConnectionView {
  return { initialized: false, sent: new Map(), sentExplored: null, youJson: null };
}

export interface SyncEngine {
  /** Schedules a flush (throttled to FLUSH_INTERVAL_MS). */
  markDirty(): void;
  /** The player's private record (resources) changed; it is re-sent on the next flush. */
  markPlayerDirty(playerId: string): void;
  /** Queues a game event for one player (delivered after the next flush's sync; dropped if offline). */
  queueEvent(playerId: string, event: GameEvent): void;
  /** Queues a game event for every online player. */
  queueEventAll(event: GameEvent): void;
  /** Flushes immediately (normally not needed). */
  flushNow(): void;
  /** Reveals the player's current vision into its explored set (before `init`). */
  refreshExplored(playerId: string): void;
  /** Resets a connection's view and sends a full sync (all visible entities) to it. */
  sendFullState(playerId: string): void;
  /** Tiles currently visible to the player's vision group (1 byte per tile). */
  visibleTiles(playerId: string): Uint8Array;
  /** JSON of the static map (cached). */
  mapJson(): string;
  /** PlayerPrivate record of a player. */
  playerPrivate(player: PlayerState): PlayerPrivate;
  /** Cancels pending timers (server shutdown). */
  stop(): void;
}

// ----- Entity projections ---------------------------------------------------------------------

export function heroPublic(h: Hero | HeroPublic): HeroPublic {
  return {
    id: h.id, owner: h.owner, name: h.name, faction: h.faction, heroClass: h.heroClass, portrait: h.portrait,
    x: h.x, y: h.y, level: h.level, army: h.army, inBattle: h.inBattle, facing: h.facing,
  };
}

/** A town as seen by a non-owner. */
export function sanitizeTown(t: TownObj): TownObj {
  return { ...t, available: {}, guildSpells: [], tavernOffers: [] };
}

export function playerPublic(p: PlayerState, online: boolean): PlayerPublic {
  return { id: p.id, name: p.name, faction: p.faction, color: p.color, allianceId: p.allianceId, online, score: p.score };
}

// ----- Per-flush caches ----------------------------------------------------------------------------

interface Group {
  members: Set<string>;
  /** Vision sources of all members (heroes, owned towns / mines / dwellings). */
  sources: VisionSource[];
}

class FlushCache {
  readonly objects: WorldObject[];
  readonly heroes: Hero[];
  readonly players: PlayerState[];
  private readonly objPublic = new Map<string, string>();
  private readonly objOwner = new Map<string, string>();
  private readonly heroFull = new Map<string, string>();
  private readonly heroPub = new Map<string, string>();
  private readonly playerPub = new Map<string, string>();
  private readonly groups = new Map<string, Group>();

  constructor(private readonly ctx: CoreContext) {
    this.objects = Object.values(ctx.world.objects);
    this.heroes = Object.values(ctx.world.heroes);
    this.players = Object.values(ctx.world.players);
  }

  objJson(o: WorldObject, viewer: string): string {
    if (o.kind === 'town' && o.owner === viewer) {
      let s = this.objOwner.get(o.id);
      if (s === undefined) this.objOwner.set(o.id, (s = JSON.stringify(o)));
      return s;
    }
    let s = this.objPublic.get(o.id);
    if (s === undefined) this.objPublic.set(o.id, (s = JSON.stringify(o.kind === 'town' ? sanitizeTown(o) : o)));
    return s;
  }

  heroJson(h: Hero, full: boolean): string {
    const cache = full ? this.heroFull : this.heroPub;
    let s = cache.get(h.id);
    if (s === undefined) cache.set(h.id, (s = JSON.stringify(full ? h : heroPublic(h))));
    return s;
  }

  playerJson(p: PlayerState): string {
    let s = this.playerPub.get(p.id);
    if (s === undefined) this.playerPub.set(p.id, (s = JSON.stringify(playerPublic(p, this.ctx.core.hub.isOnline(p.id)))));
    return s;
  }

  group(player: PlayerState): Group {
    const key = groupKey(player);
    let g = this.groups.get(key);
    if (!g) {
      const members = allianceGroup(this.ctx.world, player.id);
      g = { members, sources: visionSources(members, this.objects, this.heroes) };
      this.groups.set(key, g);
    }
    return g;
  }
}

// ----- Engine -------------------------------------------------------------------------------------

type QueuedEvent = { to: string | null; event: GameEvent };

export function createSync(ctx: CoreContext): SyncEngine {
  let dirty = false;
  let timer: ReturnType<typeof setTimeout> | null = null;
  let lastFlushAt = 0;
  let stopped = false;
  let cachedMapJson: string | null = null;
  const queue: QueuedEvent[] = [];
  const w = (): number => ctx.world.map.width;
  const h = (): number => ctx.world.map.height;

  function schedule(): void {
    if (timer !== null || stopped) return;
    const delay = Math.max(0, lastFlushAt + FLUSH_INTERVAL_MS - Date.now());
    timer = setTimeout(() => {
      timer = null;
      flush();
    }, delay);
  }

  function markDirty(): void {
    dirty = true;
    schedule();
  }

  function playerPrivate(p: PlayerState): PlayerPrivate {
    return { ...playerPublic(p, ctx.core.hub.isOnline(p.id)), resources: { ...p.resources } };
  }

  /** Reveals the group's current vision into the player's explored set. */
  function revealVision(player: PlayerState, group: Group): void {
    ctx.core.explored.revealSources(player.id, group.sources);
  }

  /** Newly explored tiles since the last message to this connection (updates view.sentExplored). */
  function exploredDelta(view: ConnectionView, bits: Uint8Array): { revealed?: number[]; exploredFull?: string } {
    const sent = view.sentExplored;
    if (!sent || sent.length !== bits.length) {
      view.sentExplored = bits.slice();
      return { exploredFull: Buffer.from(bits.buffer, bits.byteOffset, bits.byteLength).toString('base64') };
    }
    const out: number[] = [];
    let overflow = false;
    for (let b = 0; b < bits.length; b++) {
      const diff = bits[b] & ~sent[b];
      if (diff === 0) continue;
      sent[b] |= diff;
      if (overflow) continue;
      for (let k = 0; k < 8; k++) if (diff & (1 << k)) out.push(b * 8 + k);
      if (out.length > REVEALED_LIST_MAX) overflow = true;
    }
    if (overflow) return { exploredFull: Buffer.from(bits.buffer, bits.byteOffset, bits.byteLength).toString('base64') };
    return out.length > 0 ? { revealed: out } : {};
  }

  function entity(key: string, type: 'obj' | 'hero' | 'player', json: string): string {
    return `{"key":${JSON.stringify(key)},"type":"${type}","data":${json}}`;
  }

  /** Computes the connection's view, diffs it against what it was sent and sends sync / you. */
  function syncConnection(conn: ClientConnection, cache: FlushCache, full: boolean): void {
    const pid = conn.playerId;
    if (pid === null) return;
    const player = getOwn(ctx.world.players, pid);
    if (!player) return;
    const view = conn.view;
    if (full) {
      view.sent = new Map();
      view.sentExplored = ctx.core.explored.get(pid).slice();
      view.youJson = null;
    }
    const group = cache.group(player);
    revealVision(player, group);
    const bits = ctx.core.explored.get(pid);
    const width = w();
    const height = h();

    const upserts: string[] = [];
    const seen = new Set<string>();
    const consider = (key: string, type: 'obj' | 'hero' | 'player', json: string): void => {
      seen.add(key);
      if (view.sent.get(key) === json) return;
      view.sent.set(key, json);
      upserts.push(entity(key, type, json));
    };

    for (const o of cache.objects) {
      if (!isObjectExplored(o, bits, width, height)) continue;
      consider(`o:${o.id}`, 'obj', cache.objJson(o, pid));
    }
    for (const hero of cache.heroes) {
      if (hero.owner === pid) {
        consider(`h:${hero.id}`, 'hero', cache.heroJson(hero, true));
      } else if (group.members.has(hero.owner)) {
        consider(`h:${hero.id}`, 'hero', cache.heroJson(hero, false));
      } else if (hero.x >= 0 && hero.y >= 0 && hero.x < width && hero.y < height && sourcesSee(group.sources, hero.x, hero.y)) {
        consider(`h:${hero.id}`, 'hero', cache.heroJson(hero, false));
      }
    }
    for (const p of cache.players) consider(`p:${p.id}`, 'player', cache.playerJson(p));

    const removes: string[] = [];
    for (const key of view.sent.keys()) {
      if (!seen.has(key)) removes.push(key);
    }
    for (const key of removes) view.sent.delete(key);

    const delta = exploredDelta(view, bits);
    if (full || upserts.length > 0 || removes.length > 0 || delta.revealed || delta.exploredFull) {
      let msg = `{"t":"sync","upserts":[${upserts.join(',')}],"removes":${JSON.stringify(removes)}`;
      if (delta.revealed) msg += `,"revealed":${JSON.stringify(delta.revealed)}`;
      if (delta.exploredFull) msg += `,"exploredFull":${JSON.stringify(delta.exploredFull)}`;
      msg += '}';
      ctx.core.hub.sendRaw(conn, msg);
    }
    const youJson = JSON.stringify(playerPrivate(player));
    if (youJson !== view.youJson) {
      view.youJson = youJson;
      ctx.core.hub.sendRaw(conn, `{"t":"you","you":${youJson}}`);
    }
  }

  function deliverEvents(): void {
    if (queue.length === 0) return;
    const items = queue.splice(0, queue.length);
    for (const item of items) {
      try {
        if (item.to === null) ctx.core.hub.broadcast({ t: 'event', event: item.event });
        else ctx.core.hub.sendTo(item.to, { t: 'event', event: item.event });
      } catch (e) {
        ctx.core.log.error('event delivery failed', e);
      }
    }
  }

  function flush(): void {
    lastFlushAt = Date.now();
    if (stopped) return;
    if (dirty) {
      dirty = false;
      const cache = new FlushCache(ctx);
      for (const conn of ctx.core.hub.authedConnections()) {
        if (!conn.view.initialized) continue;
        try {
          syncConnection(conn, cache, false);
        } catch (e) {
          ctx.core.log.error(`sync failed for ${conn.playerId}`, e);
        }
      }
    }
    deliverEvents();
  }

  function enqueue(item: QueuedEvent): void {
    queue.push(item);
    if (queue.length > MAX_QUEUED_EVENTS) queue.splice(0, queue.length - MAX_QUEUED_EVENTS);
    schedule();
  }

  return {
    markDirty,
    markPlayerDirty(_playerId: string): void {
      // `you` is compared for every connection on each flush; a flush is all that is needed.
      markDirty();
    },
    queueEvent(playerId: string, event: GameEvent): void {
      if (!ctx.core.hub.isOnline(playerId)) return;
      enqueue({ to: playerId, event });
    },
    queueEventAll(event: GameEvent): void {
      enqueue({ to: null, event });
    },
    flushNow(): void {
      if (timer !== null) {
        clearTimeout(timer);
        timer = null;
      }
      flush();
    },
    refreshExplored(playerId: string): void {
      const player = getOwn(ctx.world.players, playerId);
      if (!player) return;
      const members = allianceGroup(ctx.world, playerId);
      revealVision(player, { members, sources: visionSources(members, Object.values(ctx.world.objects), Object.values(ctx.world.heroes)) });
    },
    sendFullState(playerId: string): void {
      const conn = ctx.core.hub.connectionOf(playerId);
      if (!conn) return;
      syncConnection(conn, new FlushCache(ctx), true);
      conn.view.initialized = true;
    },
    visibleTiles(playerId: string): Uint8Array {
      return groupVisible(ctx.world, allianceGroup(ctx.world, playerId));
    },
    mapJson(): string {
      if (cachedMapJson === null) cachedMapJson = JSON.stringify(ctx.world.map);
      return cachedMapJson;
    },
    playerPrivate,
    stop(): void {
      stopped = true;
      if (timer !== null) clearTimeout(timer);
      timer = null;
      queue.length = 0;
    },
  };
}
