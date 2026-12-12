// =============================================================================
// Fixtures for the end-to-end hardening suites (agent: server-harden), built on tests/server/helpers.ts.
//
//   invariantProblems(ctx)          everything that must hold whatever clients send (see the list below)
//   worldSnapshot(ctx)              JSON of all game state a rejected request must leave untouched
//   joinPlayer(srv, prefix, faction) connect + register -> Player { c, auth, pid, name, token }
//   unthrottle(ctx, pid)            refills the player's connection flood bucket (lets a test send hundreds
//                                   of requests quickly; the real socket, validation and routing still run)
//   arena(srv, w, h, near?)         a plain-grass w x h rectangle without objects; returns its top-left
//   waitOffline(ctx, pid)           until the server has processed the player's disconnect
//   driveBattle(players, battleId)  plays a battle over the protocol with explicit (non-auto) actions chosen by
//                                   the shared AI on each client's own copy of the state; resolves with every
//                                   participant's battleOver summary
//   latestBattle(c, id)             the newest {t:'battle'} state the client received for a battle
//   recordErrors(srv)               collects every server log.error call (unexpected exceptions)
//   fogProblems(ctx, c, pid)        what the client's mirrored view knows but must not (fog of war leaks)
//   settle(ctx, clients)            flushes pending syncs/events now and waits until every client has them
// =============================================================================
import type { BattleState, BattleSummary, FactionId, Hero } from '../../shared/types';
import { ARMY_SLOTS, ARTIFACT_SLOTS, RESOURCE_IDS } from '../../shared/types';
import { BACKPACK_MAX, CHAT_HISTORY } from '../../shared/constants';
import { CREATURES } from '../../shared/data/creatures';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { bitGet, footprintTiles } from '../../shared/grid';
import { buildNavGrid } from '../../shared/pathfinding';
import { activeUnit } from '../../shared/battle/engine';
import { chooseAIAction } from '../../shared/battle/ai';
import { RATE_BURST } from '../../server/session';
import type { CoreContext } from '../../server/context';
import { MAX_ALLIANCE_MEMBERS } from '../../server/social';
import { areAllied, playerSources, sourcesSee } from '../../server/game/vision';
import {
  TestClient, findArenaSite, paintArena, sleep, uniqueName, type AuthResult, type S2COf, type TestServer,
} from './helpers';

const hasOwn = (o: object, k: PropertyKey): boolean => Object.prototype.hasOwnProperty.call(o, k);

export interface Player {
  c: TestClient;
  auth: AuthResult;
  pid: string;
  name: string;
  token: string;
}

export async function joinPlayer(srv: TestServer, prefix: string, faction: FactionId = 'dominion'): Promise<Player> {
  const c = await TestClient.connect(srv.url);
  const auth = await c.register(uniqueName(prefix), faction);
  return { c, auth, pid: auth.playerId, name: auth.name, token: auth.token };
}

/** Refills the flood-limiter bucket of the player's connection (test speed only). */
export function unthrottle(ctx: CoreContext, pid: string): void {
  const conn = ctx.core.hub.connectionOf(pid);
  if (conn) {
    conn.tokens = RATE_BURST;
    conn.lastRefill = Date.now();
  }
}

/** A plain-grass rectangle without objects near it (see helpers.paintArena); returns its top-left corner. */
export function arena(srv: TestServer, w: number, h: number, near?: { x: number; y: number }): { x: number; y: number } {
  const map = srv.ctx.world.map;
  const site = findArenaSite(srv.ctx, w, h, near?.x ?? Math.floor(map.width / 2), near?.y ?? Math.floor(map.height / 2));
  paintArena(srv.ctx, site.x, site.y, w, h);
  return site;
}

export async function waitOffline(ctx: CoreContext, pid: string, ms = 3000): Promise<void> {
  const t0 = Date.now();
  while (ctx.hub.isOnline(pid)) {
    if (Date.now() - t0 > ms) throw new Error(`player ${pid} is still online`);
    await sleep(10);
  }
}

/** Flushes pending syncs and events right away and waits until each client has received them. */
export async function settle(ctx: CoreContext, clients: TestClient[]): Promise<void> {
  ctx.core.sync.flushNow();
  for (const c of clients) await c.act({ t: 'ping', ts: 0 });
}

/** Every log.error call of the server from now on (an unexpected exception somewhere). */
export function recordErrors(s: TestServer): unknown[][] {
  const out: unknown[][] = [];
  s.ctx.core.log.error = (...args: unknown[]): void => {
    out.push(args);
  };
  return out;
}

/**
 * Fog-of-war audit of a client's mirrored view against the live world (call it once the last sync has
 * arrived): foreign heroes only as public records and, unless allied, only on tiles the player sees right
 * now; objects only when one of their tiles is explored; foreign towns sanitized; no other player's
 * private record (resources).
 */
export function fogProblems(ctx: CoreContext, c: TestClient, pid: string): string[] {
  const out: string[] = [];
  const world = ctx.world;
  const sources = playerSources(world, pid);
  const explored = ctx.core.explored.get(pid);
  const width = world.map.width;
  for (const [id, h] of c.view.heroes) {
    if (h.owner === pid) continue;
    if ('xp' in h || 'backpack' in h || 'movement' in h || 'spells' in h) out.push(`foreign hero ${id} sent in full`);
    if (!areAllied(world, h.owner, pid) && !sourcesSee(sources, h.x, h.y)) out.push(`hidden hero ${id} at ${h.x},${h.y}`);
  }
  for (const [id, o] of c.view.objects) {
    const tiles = [[o.x, o.y] as [number, number], ...footprintTiles(o)];
    if (!tiles.some(([x, y]) => x >= 0 && y >= 0 && x < width && y < world.map.height && bitGet(explored, y * width + x))) {
      out.push(`unexplored object ${id}`);
    }
    if (o.kind === 'town' && o.owner !== pid) {
      if (Object.keys(o.available).length > 0 || o.guildSpells.length > 0 || o.tavernOffers.length > 0) out.push(`foreign town ${id} not sanitized`);
    }
  }
  for (const [id, p] of c.view.players) if (id !== pid && 'resources' in p) out.push(`private record of ${id}`);
  if (c.view.you && c.view.you.id !== pid) out.push(`'you' is ${c.view.you.id}`);
  return out;
}

export function heroNow(ctx: CoreContext, id: string): Hero {
  const h = ctx.world.heroes[id];
  if (!h) throw new Error(`hero ${id} is gone`);
  return h;
}

// ----- Invariants ------------------------------------------------------------------------------------

/**
 * Everything that must hold whatever the clients send:
 *  - heroes: key = id, existing owner, integer position inside the map on a walkable tile (no water,
 *    obstacle or object footprint), never two on one tile, finite non-negative numbers, valid army
 *    (ARMY_SLOTS slots, known creatures, positive safe-integer counts), known artifacts, backpack within
 *    BACKPACK_MAX, inBattle naming a battle the hero takes part in;
 *  - battles: battles and battleMeta have the same keys; every participant hero is marked inBattle;
 *  - players: resources are non-negative safe integers; allianceId agrees with the alliance roster;
 *  - alliances: existing members, leader among them, at most MAX_ALLIANCE_MEMBERS, no duplicates;
 *  - objects: key = id, visit tile inside the map and not covered by another object, at most one object
 *    per visit tile, existing owners, valid garrisons / availability / counts;
 *  - orders: existing seller, amounts 1..1,000,000, two different resources;
 *  - chat history within CHAT_HISTORY; Object.prototype not polluted.
 */
export function invariantProblems(ctx: CoreContext): string[] {
  const problems: string[] = [];
  const w = ctx.world;
  const { width, height } = w.map;
  const nav = buildNavGrid(ctx.core.map, Object.values(w.objects), [], { selfHeroId: null, pathfindingPct: 0 });

  const checkArmy = (army: unknown, where: string): void => {
    if (!Array.isArray(army) || army.length !== ARMY_SLOTS) {
      problems.push(`${where}: army is not ${ARMY_SLOTS} slots`);
      return;
    }
    army.forEach((s: unknown, i) => {
      if (s === null) return;
      const st = s as { creature: unknown; count: unknown };
      if (typeof st.creature !== 'string' || !hasOwn(CREATURES, st.creature)) problems.push(`${where}[${i}]: creature ${String(st.creature)}`);
      if (!Number.isSafeInteger(st.count) || (st.count as number) <= 0) problems.push(`${where}[${i}]: count ${String(st.count)}`);
    });
  };

  const heroTiles = new Map<number, string>();
  for (const [id, h] of Object.entries(w.heroes)) {
    if (h.id !== id) problems.push(`hero key ${id} != ${h.id}`);
    if (!hasOwn(w.players, h.owner)) problems.push(`hero ${id} has no owner`);
    if (!Number.isInteger(h.x) || !Number.isInteger(h.y) || h.x < 0 || h.y < 0 || h.x >= width || h.y >= height) {
      problems.push(`hero ${id} outside the map at ${h.x},${h.y}`);
      continue;
    }
    const k = h.y * width + h.x;
    if (nav.blocked[k]) problems.push(`hero ${id} stands on a blocked tile ${h.x},${h.y}`);
    const other = heroTiles.get(k);
    if (other) problems.push(`heroes ${other} and ${id} share tile ${h.x},${h.y}`);
    heroTiles.set(k, id);
    for (const f of ['movement', 'mana', 'xp', 'attack', 'defense', 'power', 'knowledge'] as const) {
      if (!Number.isFinite(h[f]) || h[f] < 0) problems.push(`hero ${id} ${f}=${h[f]}`);
    }
    if (!Number.isInteger(h.level) || h.level < 1) problems.push(`hero ${id} level=${h.level}`);
    checkArmy(h.army, `hero ${id}`);
    if (!Array.isArray(h.backpack) || h.backpack.length > BACKPACK_MAX) problems.push(`hero ${id} backpack size`);
    else for (const a of h.backpack) if (!hasOwn(ARTIFACTS, a)) problems.push(`hero ${id} backpack item ${a}`);
    for (const [slot, a] of Object.entries(h.artifacts ?? {})) {
      if (!(ARTIFACT_SLOTS as readonly string[]).includes(slot) || !hasOwn(ARTIFACTS, a as string)) problems.push(`hero ${id} artifact ${slot}=${a}`);
      else if (ARTIFACTS[a as string].slot !== slot) problems.push(`hero ${id} wears ${a} in slot ${slot}`);
    }
    if (h.inBattle !== null) {
      const meta = hasOwn(w.battleMeta, h.inBattle) ? w.battleMeta[h.inBattle] : undefined;
      if (!meta || !hasOwn(w.battles, h.inBattle)) problems.push(`hero ${id} is in a missing battle ${h.inBattle}`);
      else if (meta.attackerHeroId !== id && !(meta.defender.type === 'hero' && meta.defender.heroId === id)) {
        problems.push(`hero ${id} is marked in battle ${h.inBattle} without taking part`);
      }
    }
  }

  const battleIds = Object.keys(w.battles).sort();
  const metaIds = Object.keys(w.battleMeta).sort();
  if (JSON.stringify(battleIds) !== JSON.stringify(metaIds)) problems.push(`battles ${battleIds} vs meta ${metaIds}`);
  for (const [id, meta] of Object.entries(w.battleMeta)) {
    const attacker = hasOwn(w.heroes, meta.attackerHeroId) ? w.heroes[meta.attackerHeroId] : undefined;
    if (attacker && attacker.inBattle !== id) problems.push(`battle ${id}: attacker ${attacker.id} not marked`);
    if (meta.defender.type === 'hero') {
      const d = hasOwn(w.heroes, meta.defender.heroId) ? w.heroes[meta.defender.heroId] : undefined;
      if (d && d.inBattle !== id) problems.push(`battle ${id}: defender ${d.id} not marked`);
    }
  }

  for (const p of Object.values(w.players)) {
    for (const r of RESOURCE_IDS) {
      const v = p.resources[r];
      if (!Number.isSafeInteger(v) || v < 0) problems.push(`player ${p.id} ${r}=${v}`);
    }
    if (p.allianceId !== null) {
      const a = hasOwn(w.alliances, p.allianceId) ? w.alliances[p.allianceId] : undefined;
      if (!a || !a.members.includes(p.id)) problems.push(`player ${p.id} claims alliance ${p.allianceId}`);
    }
  }
  for (const [id, a] of Object.entries(w.alliances)) {
    if (a.id !== id) problems.push(`alliance key ${id} != ${a.id}`);
    if (new Set(a.members).size !== a.members.length) problems.push(`alliance ${id} has duplicate members`);
    if (a.members.length === 0 || a.members.length > MAX_ALLIANCE_MEMBERS) problems.push(`alliance ${id} has ${a.members.length} members`);
    if (!a.members.includes(a.leader)) problems.push(`alliance ${id} leader ${a.leader} is no member`);
    for (const m of a.members) {
      const p = hasOwn(w.players, m) ? w.players[m] : undefined;
      if (!p || p.allianceId !== id) problems.push(`alliance ${id} member ${m} disagrees`);
    }
  }

  const visitTiles = new Map<number, string>();
  const footprint = new Map<number, string>();
  for (const o of Object.values(w.objects)) for (const [fx, fy] of footprintTiles(o)) footprint.set(fy * width + fx, o.id);
  for (const [id, o] of Object.entries(w.objects)) {
    if (o.id !== id) problems.push(`object key ${id} != ${o.id}`);
    if (!Number.isInteger(o.x) || !Number.isInteger(o.y) || o.x < 0 || o.y < 0 || o.x >= width || o.y >= height) {
      problems.push(`object ${id} outside the map`);
      continue;
    }
    const k = o.y * width + o.x;
    const twin = visitTiles.get(k);
    if (twin) problems.push(`objects ${twin} and ${id} share a visit tile`);
    visitTiles.set(k, id);
    const cover = footprint.get(k);
    if (cover && cover !== id) problems.push(`object ${id}'s visit tile is covered by ${cover}`);
    if ('owner' in o && o.owner !== null && !hasOwn(w.players, o.owner)) problems.push(`${id} owned by missing ${o.owner}`);
    if (o.kind === 'town') {
      checkArmy(o.garrison, `garrison ${id}`);
      for (const [c, n] of Object.entries(o.available)) {
        if (!hasOwn(CREATURES, c) || !Number.isSafeInteger(n) || n < 0) problems.push(`town ${id} available ${c}=${n}`);
      }
    } else if (o.kind === 'dwelling') {
      if (!Number.isSafeInteger(o.available) || o.available < 0) problems.push(`dwelling ${id} available=${o.available}`);
    } else if (o.kind === 'monster') {
      if (!Number.isSafeInteger(o.count) || o.count < 1 || !hasOwn(CREATURES, o.creature)) problems.push(`monster ${id} ${o.creature} x${o.count}`);
    } else if (o.kind === 'resource') {
      if (!Number.isSafeInteger(o.amount) || o.amount < 1) problems.push(`resource ${id} amount=${o.amount}`);
    }
  }

  for (const [id, o] of Object.entries(w.orders)) {
    if (o.id !== id || !hasOwn(w.players, o.seller)) problems.push(`order ${id} malformed`);
    for (const side of [o.give, o.want]) {
      if (!Number.isSafeInteger(side.amount) || side.amount < 1 || side.amount > 1_000_000) problems.push(`order ${id} amount ${side.amount}`);
    }
    if (o.give.res === o.want.res) problems.push(`order ${id} trades ${o.give.res} for itself`);
  }
  if (w.chat.length > CHAT_HISTORY) problems.push(`chat history has ${w.chat.length} lines`);
  if ((({}) as Record<string, unknown>).polluted !== undefined) problems.push('Object.prototype polluted');
  return problems;
}

/**
 * The game state a rejected request must not change: every collection plus the id counters and the world
 * RNG. Volatile bookkeeping is masked (scores are recomputed by the leaderboard, lastSeen by presence).
 */
export function worldSnapshot(ctx: CoreContext): string {
  const w = ctx.world;
  const players = Object.fromEntries(Object.entries(w.players).map(([k, p]) => [k, { ...p, score: 0, lastSeen: 0, explored: '' }]));
  return JSON.stringify({
    day: w.day, nextId: w.nextId, nextChatId: w.nextChatId, rng: ctx.rng.state,
    objects: w.objects, heroes: w.heroes, players, alliances: w.alliances, orders: w.orders,
    battles: w.battles, battleMeta: w.battleMeta, chat: w.chat,
  });
}

// ----- Battles over the protocol ---------------------------------------------------------------------

export function latestBattle(c: TestClient, id: string): S2COf<'battle'> | null {
  for (let i = c.messages.length - 1; i >= 0; i--) {
    const m = c.messages[i];
    if (m.t === 'battle' && m.battle.id === id) return m;
  }
  return null;
}

function summaryOf(c: TestClient, id: string): BattleSummary | null {
  for (const m of c.messages) if (m.t === 'battleOver' && m.summary.battleId === id) return m.summary;
  return null;
}

export interface Commander {
  c: TestClient;
  /** Stop sending actions after this many (the side then idles; used to test timers / reconnects). */
  maxActions?: number;
}

/**
 * Plays battle `id` with explicit actions: whenever a participant's latest state shows one of its units
 * active, the participant sends the action the shared AI picks on that (client-side, rng-less) copy of the
 * state. Resolves once every participant has its battleOver summary. Errors from the server fail the drive.
 */
export async function driveBattle(commanders: Commander[], id: string, timeoutMs = 20_000): Promise<BattleSummary[]> {
  const t0 = Date.now();
  const actedOn = new Map<TestClient, S2COf<'battle'>>();
  const sent = new Map<TestClient, number>();
  const errorsBefore = new Map(commanders.map(({ c }) => [c, c.messages.filter((m) => m.t === 'error').length]));
  for (;;) {
    const summaries = commanders.map(({ c }) => summaryOf(c, id));
    if (summaries.every((s) => s !== null)) {
      // The battle's messages are consumed, so later next('battle') calls only see newer battles.
      for (const { c } of commanders) {
        for (let i = c.pending.length - 1; i >= 0; i--) {
          const m = c.pending[i];
          if ((m.t === 'battle' && m.battle.id === id) || (m.t === 'battleOver' && m.summary.battleId === id)) c.pending.splice(i, 1);
        }
      }
      return summaries as BattleSummary[];
    }
    if (Date.now() - t0 > timeoutMs) throw new Error(`battle ${id} did not end within ${timeoutMs} ms`);
    for (const { c, maxActions } of commanders) {
      const errors = c.messages.filter((m) => m.t === 'error');
      if (errors.length > (errorsBefore.get(c) ?? 0)) throw new Error(`server error during battle: ${JSON.stringify(errors[errors.length - 1])}`);
      if (summaryOf(c, id)) continue;
      const msg = latestBattle(c, id);
      if (!msg || msg.side === null || actedOn.get(c) === msg) continue;
      const state: BattleState = msg.battle;
      const unit = state.status === 'active' ? activeUnit(state) : null;
      if (!unit || unit.side !== msg.side) continue;
      if (maxActions !== undefined && (sent.get(c) ?? 0) >= maxActions) continue;
      actedOn.set(c, msg);
      sent.set(c, (sent.get(c) ?? 0) + 1);
      c.send({ t: 'battleAction', battleId: id, action: chooseAIAction(state, msg.side) });
    }
    await sleep(5);
  }
}
