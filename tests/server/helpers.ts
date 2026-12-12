// =============================================================================
// Server integration-test helpers (agent: server-core). Reusable by every server test.
//
// startTestServer(overrides?) -> Promise<TestServer>
//   Starts the REAL server (server/main.ts) on port 0 with a fresh temporary data dir, mapSize 64,
//   a fixed seed (TEST_SEED), no static dir and no background autosave (close() saves). Overrides win,
//   e.g. { dayLengthMs: 500 } for short days, { dataDir } to reuse a directory (persistence tests;
//   such a directory is NOT deleted by close()). ALWAYS `await server.close()` (afterEach / afterAll).
//   TestServer = { port, url (ws://.../ws), httpUrl, ctx (CoreContext: the live server context), dataDir, close() }
//
// TestClient (real `ws` client)
//   const c = await TestClient.connect(server.url)
//   c.send(msg)                      send any JSON value (invalid messages allowed, for negative tests)
//   c.sendRaw(text)                  send a raw text frame
//   await c.next('sync', pred?, ms)  next UNCONSUMED message of that type (oldest first, matching the
//                                    optional predicate); consumes it. Rejects after ms (default 5000).
//   await c.waitFor(pred, ms)        same with an arbitrary predicate over any message
//   await c.expectNone('event', ms, pred?)  resolves if no such message arrives within ms (default 300)
//   c.messages                       log of every message received (never cleared)
//   c.pending                        received but not yet consumed
//   c.drain()                        drops every pending message
//   await c.register(name, faction?, password?)  register; waits for authOk + init + the first sync
//   await c.login(name, password) / await c.resume(token)   same for existing accounts
//                                    -> AuthResult { playerId, token, name, init, sync }
//   c.closed                         Promise<{ code, reason }> resolved when the socket closes
//   await c.close()
//
// World helpers (mutate ctx.world directly and call ctx.markDirty()):
//   uniqueName(prefix)               a fresh valid account name
//   heroesOf(ctx, playerId) / firstHero(ctx, playerId) / homeTown(ctx, playerId)
//   freeTiles(ctx, x, y, radius)     passable tiles without objects, footprints, heroes or guards, nearest first
//   findFreeArea(ctx, x, y, w, h)    top-left corner of a free w x h rectangle near (x,y)
//   placeHero(ctx, heroId, x, y)     teleport a hero (no checks)
//   addObject(ctx, obj)              add a world object (id assigned via ctx.newId('o'))
//   stubBattles(ctx, result)         replace ctx.battles.start with a recorder returning `result`
//                                    (a battle id or null); returns the array of recorded calls
// =============================================================================
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import WebSocket from 'ws';
import type { C2S, S2C } from '../../shared/protocol';
import { WS_PATH } from '../../shared/protocol';
import type { FactionId, Hero, TownObj, WorldObject } from '../../shared/types';
import { buildNavGrid } from '../../shared/pathfinding';
import type { ServerConfig, StartBattleParams } from '../../server/types';
import type { CoreContext } from '../../server/context';
import { startServer } from '../../server/main';

export const TEST_SEED = 424242;
export const TEST_PASSWORD = 'secret-pass';

export type S2COf<T extends S2C['t']> = Extract<S2C, { t: T }>;

export interface TestServer {
  port: number;
  /** WebSocket URL (ws://127.0.0.1:<port>/ws). */
  url: string;
  /** HTTP base URL (http://127.0.0.1:<port>). */
  httpUrl: string;
  ctx: CoreContext;
  dataDir: string;
  close(): Promise<void>;
}

export async function startTestServer(overrides: Partial<ServerConfig> = {}): Promise<TestServer> {
  const ownDir = overrides.dataDir === undefined;
  const dataDir = overrides.dataDir ?? fs.mkdtempSync(path.join(os.tmpdir(), 'aethra-test-'));
  const running = await startServer({
    port: 0,
    mapSize: 64,
    seed: TEST_SEED,
    staticDir: null,
    saveIntervalMs: 3_600_000,
    dev: false,
    ...overrides,
    dataDir,
  });
  let closed = false;
  return {
    port: running.port,
    url: `ws://127.0.0.1:${running.port}${WS_PATH}`,
    httpUrl: `http://127.0.0.1:${running.port}`,
    ctx: running.ctx as CoreContext,
    dataDir,
    async close(): Promise<void> {
      if (closed) return;
      closed = true;
      try {
        await running.close();
      } finally {
        if (ownDir) fs.rmSync(dataDir, { recursive: true, force: true });
      }
    },
  };
}

let nameCounter = 0;
/** A unique, valid (NAME_RE) account name. */
export function uniqueName(prefix = 'p'): string {
  nameCounter++;
  const tag = `${process.pid.toString(36)}${nameCounter.toString(36)}`;
  return `${prefix.slice(0, 16 - tag.length - 1)}_${tag}`.slice(0, 16);
}

export interface AuthResult {
  playerId: string;
  token: string;
  name: string;
  init: S2COf<'init'>;
  sync: S2COf<'sync'>;
}

interface Waiter {
  match: (m: S2C) => boolean;
  resolve: (m: S2C) => void;
}

export class TestClient {
  readonly messages: S2C[] = [];
  readonly pending: S2C[] = [];
  readonly closed: Promise<{ code: number; reason: string }>;
  private readonly waiters: Waiter[] = [];

  private constructor(readonly ws: WebSocket) {
    this.closed = new Promise((resolve) => {
      ws.on('close', (code: number, reason: Buffer) => resolve({ code, reason: reason.toString() }));
    });
    ws.on('message', (data: WebSocket.RawData) => {
      let msg: S2C;
      try {
        msg = JSON.parse(String(data)) as S2C;
      } catch {
        return;
      }
      this.messages.push(msg);
      const i = this.waiters.findIndex((w) => w.match(msg));
      if (i >= 0) this.waiters.splice(i, 1)[0].resolve(msg);
      else this.pending.push(msg);
    });
    ws.on('error', () => undefined);
  }

  static connect(url: string): Promise<TestClient> {
    return new Promise((resolve, reject) => {
      const ws = new WebSocket(url);
      const client = new TestClient(ws);
      ws.once('open', () => resolve(client));
      ws.once('error', (e) => reject(e));
    });
  }

  send(msg: C2S | unknown): void {
    this.ws.send(JSON.stringify(msg));
  }

  sendRaw(data: string): void {
    this.ws.send(data);
  }

  /** Next unconsumed message matching the predicate (consumed when returned). */
  waitFor(match: (m: S2C) => boolean, timeoutMs = 5000, what = 'message'): Promise<S2C> {
    const i = this.pending.findIndex(match);
    if (i >= 0) return Promise.resolve(this.pending.splice(i, 1)[0]);
    return new Promise((resolve, reject) => {
      const waiter: Waiter = {
        match,
        resolve: (m) => {
          clearTimeout(timer);
          resolve(m);
        },
      };
      const timer = setTimeout(() => {
        const k = this.waiters.indexOf(waiter);
        if (k >= 0) this.waiters.splice(k, 1);
        const seen = this.pending.map((m) => (m.t === 'error' ? `error(${m.error})` : m.t)).join(', ');
        reject(new Error(`Timed out after ${timeoutMs} ms waiting for ${what}; pending: [${seen}]`));
      }, timeoutMs);
      this.waiters.push(waiter);
    });
  }

  next<T extends S2C['t']>(type: T, pred?: (m: S2COf<T>) => boolean, timeoutMs = 5000): Promise<S2COf<T>> {
    return this.waitFor((m) => m.t === type && (!pred || pred(m as S2COf<T>)), timeoutMs, `'${type}'`) as Promise<S2COf<T>>;
  }

  /** Resolves when no matching message arrives within `ms` (also checks already-pending messages). */
  async expectNone<T extends S2C['t']>(type: T, ms = 300, pred?: (m: S2COf<T>) => boolean): Promise<void> {
    const match = (m: S2C): boolean => m.t === type && (!pred || pred(m as S2COf<T>));
    const already = this.pending.find(match);
    if (already) throw new Error(`Unexpected '${type}' message: ${JSON.stringify(already).slice(0, 300)}`);
    let got: S2C | null = null;
    try {
      got = await this.waitFor(match, ms);
    } catch {
      return;
    }
    throw new Error(`Unexpected '${type}' message: ${JSON.stringify(got).slice(0, 300)}`);
  }

  drain(): void {
    this.pending.length = 0;
  }

  private async awaitAuth(): Promise<AuthResult> {
    const first = await this.waitFor((m) => m.t === 'authOk' || m.t === 'authError', 15_000, 'authOk/authError');
    if (first.t === 'authError') throw new Error(`authentication failed: ${first.error}`);
    if (first.t !== 'authOk') throw new Error('unexpected auth reply');
    const init = await this.next('init');
    const sync = await this.next('sync');
    return { playerId: first.playerId, token: first.token, name: first.name, init, sync };
  }

  register(name: string, faction: FactionId = 'dominion', password = TEST_PASSWORD): Promise<AuthResult> {
    this.send({ t: 'register', name, password, faction });
    return this.awaitAuth();
  }

  login(name: string, password = TEST_PASSWORD): Promise<AuthResult> {
    this.send({ t: 'login', name, password });
    return this.awaitAuth();
  }

  resume(token: string): Promise<AuthResult> {
    this.send({ t: 'resume', token });
    return this.awaitAuth();
  }

  async close(): Promise<void> {
    if (this.ws.readyState === WebSocket.CLOSED) return;
    this.ws.close();
    await Promise.race([this.closed, new Promise((r) => setTimeout(r, 1000))]);
  }
}

// ----- World helpers ---------------------------------------------------------------------------------

export function heroesOf(ctx: CoreContext, playerId: string): Hero[] {
  return Object.values(ctx.world.heroes)
    .filter((h) => h.owner === playerId)
    .sort((a, b) => Number(a.id.slice(1)) - Number(b.id.slice(1)));
}

export function firstHero(ctx: CoreContext, playerId: string): Hero {
  const h = heroesOf(ctx, playerId)[0];
  if (!h) throw new Error(`player ${playerId} has no hero`);
  return h;
}

export function homeTown(ctx: CoreContext, playerId: string): TownObj {
  const id = ctx.world.players[playerId]?.homeTownId;
  const t = id ? ctx.world.objects[id] : undefined;
  if (!t || t.kind !== 'town') throw new Error(`player ${playerId} has no home town`);
  return t;
}

/** Passable tiles with no object (visit or footprint), no hero and no monster guard, nearest first. */
export function freeTiles(ctx: CoreContext, x: number, y: number, radius: number): { x: number; y: number }[] {
  const nav = buildNavGrid(ctx.core.map, Object.values(ctx.world.objects), Object.values(ctx.world.heroes), { selfHeroId: null, pathfindingPct: 0 });
  const out: { x: number; y: number; d: number }[] = [];
  for (let ty = Math.max(0, y - radius); ty <= Math.min(nav.height - 1, y + radius); ty++) {
    for (let tx = Math.max(0, x - radius); tx <= Math.min(nav.width - 1, x + radius); tx++) {
      const i = ty * nav.width + tx;
      if (nav.blocked[i] || nav.terminal[i]) continue;
      out.push({ x: tx, y: ty, d: (tx - x) ** 2 + (ty - y) ** 2 });
    }
  }
  return out.sort((a, b) => a.d - b.d).map(({ x: px, y: py }) => ({ x: px, y: py }));
}

/**
 * Top-left corner of a w x h rectangle of free tiles (see freeTiles) whose 1-tile border is not guarded,
 * nearest to (x,y). Throws when none exists within 40 tiles.
 */
export function findFreeArea(ctx: CoreContext, x: number, y: number, w: number, h: number): { x: number; y: number } {
  const nav = buildNavGrid(ctx.core.map, Object.values(ctx.world.objects), Object.values(ctx.world.heroes), { selfHeroId: null, pathfindingPct: 0 });
  const free = (tx: number, ty: number): boolean => {
    if (tx < 1 || ty < 1 || tx >= nav.width - 1 || ty >= nav.height - 1) return false;
    const i = ty * nav.width + tx;
    return !nav.blocked[i] && !nav.terminal[i];
  };
  let best: { x: number; y: number; d: number } | null = null;
  for (let ty = Math.max(1, y - 40); ty <= Math.min(nav.height - 1 - h, y + 40); ty++) {
    for (let tx = Math.max(1, x - 40); tx <= Math.min(nav.width - 1 - w, x + 40); tx++) {
      let ok = true;
      for (let dy = 0; dy < h && ok; dy++) for (let dx = 0; dx < w && ok; dx++) ok = free(tx + dx, ty + dy);
      if (!ok) continue;
      const d = (tx - x) ** 2 + (ty - y) ** 2;
      if (!best || d < best.d) best = { x: tx, y: ty, d };
    }
  }
  if (!best) throw new Error(`no free ${w}x${h} area near ${x},${y}`);
  return { x: best.x, y: best.y };
}

export function placeHero(ctx: CoreContext, heroId: string, x: number, y: number): void {
  const h = ctx.world.heroes[heroId];
  if (!h) throw new Error(`unknown hero ${heroId}`);
  h.x = x;
  h.y = y;
  ctx.markDirty();
}

/** Adds an object (any id given is replaced by a fresh one). */
export function addObject<T extends WorldObject>(ctx: CoreContext, obj: Omit<T, 'id'> & { id?: string }): T {
  const full = { ...obj, id: ctx.newId('o') } as T;
  ctx.world.objects[full.id] = full;
  ctx.markDirty();
  return full;
}

/** Replaces ctx.battles.start with a recorder that returns `result`. Returns the recorded calls. */
export function stubBattles(ctx: CoreContext, result: string | null): StartBattleParams[] {
  const calls: StartBattleParams[] = [];
  const real = ctx.battles;
  ctx.battles = {
    start(p: StartBattleParams): string | null {
      calls.push(JSON.parse(JSON.stringify(p)) as StartBattleParams);
      return result;
    },
    handle: (playerId, msg) => real.handle(playerId, msg),
    tick: (now) => real.tick(now),
    sendStateTo: (playerId) => real.sendStateTo(playerId),
    battleOf: (playerId) => real.battleOf(playerId),
  };
  return calls;
}

/** Sleeps for `ms` milliseconds. */
export function sleep(ms: number): Promise<void> {
  return new Promise((r) => setTimeout(r, ms));
}
