// Server core: robustness. Junk input of every kind may only ever produce error messages: no handler
// throws an unexpected exception (nothing reaches log.error), the process keeps serving, and the world
// stays valid (finite non-negative resources, valid armies, heroes in bounds and never stacked, no
// prototype pollution). Also: frame-level abuse, pre-auth rules, failed-login and flood limits.
import WebSocket from 'ws';
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import type { C2SType } from '../../shared/protocol';
import { MAX_MESSAGE_BYTES } from '../../shared/protocol';
import { ARMY_SLOTS, ARTIFACT_SLOTS, FACTION_IDS, RESOURCE_IDS, type DwellingObj, type Hero, type TownObj } from '../../shared/types';
import { BACKPACK_MAX } from '../../shared/constants';
import { Rng } from '../../shared/rng';
import { CREATURES } from '../../shared/data/creatures';
import { BUILDINGS } from '../../shared/data/buildings';
import { SPELLS } from '../../shared/data/spells';
import { SKILLS } from '../../shared/data/skills';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { POLICY_CLOSE_CODE, RATE_BURST, validateMessage } from '../../server/session';
import type { CoreContext } from '../../server/context';
import {
  TestClient, firstHero, freeTiles, heroesOf, homeTown, sleep, startTestServer, stubBattles, uniqueName,
  type AuthResult, type TestServer,
} from './helpers';

const hasOwn = (o: object, k: PropertyKey): boolean => Object.prototype.hasOwnProperty.call(o, k);

/** Everything that must hold whatever the clients send. Returns a list of violations. */
function worldProblems(ctx: CoreContext): string[] {
  const problems: string[] = [];
  const w = ctx.world;
  const { width, height } = w.map;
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
  const tiles = new Map<number, string>();
  for (const [id, h] of Object.entries(w.heroes)) {
    if (h.id !== id) problems.push(`hero key ${id} != ${h.id}`);
    if (!hasOwn(w.players, h.owner)) problems.push(`hero ${id} without owner`);
    if (!Number.isInteger(h.x) || !Number.isInteger(h.y) || h.x < 0 || h.y < 0 || h.x >= width || h.y >= height) {
      problems.push(`hero ${id} at ${h.x},${h.y}`);
    }
    const k = h.y * width + h.x;
    const other = tiles.get(k);
    if (other) problems.push(`heroes ${other} and ${id} share a tile`);
    tiles.set(k, id);
    for (const f of ['movement', 'mana', 'xp', 'level', 'attack', 'defense', 'power', 'knowledge'] as const) {
      if (!Number.isFinite(h[f]) || h[f] < 0) problems.push(`hero ${id} ${f}=${h[f]}`);
    }
    checkArmy(h.army, `hero ${id}`);
    if (!Array.isArray(h.backpack) || h.backpack.length > BACKPACK_MAX) problems.push(`hero ${id} backpack`);
  }
  for (const p of Object.values(w.players)) {
    for (const r of RESOURCE_IDS) {
      const v = p.resources[r];
      if (!Number.isSafeInteger(v) || v < 0) problems.push(`player ${p.id} ${r}=${v}`);
    }
  }
  for (const o of Object.values(w.objects)) {
    if ('owner' in o && o.owner !== null && !hasOwn(w.players, o.owner)) problems.push(`${o.id} owned by missing ${o.owner}`);
    if (o.kind === 'town') {
      checkArmy(o.garrison, `garrison ${o.id}`);
      for (const [c, n] of Object.entries(o.available)) {
        if (!hasOwn(CREATURES, c) || !Number.isSafeInteger(n) || n < 0) problems.push(`town ${o.id} available ${c}=${n}`);
      }
    } else if (o.kind === 'dwelling' && (!Number.isSafeInteger(o.available) || o.available < 0)) {
      problems.push(`dwelling ${o.id} available=${o.available}`);
    }
  }
  if ((({}) as Record<string, unknown>).polluted !== undefined) problems.push('Object.prototype polluted');
  return problems;
}

/** Records every log.error call (an unexpected exception somewhere). */
function recordErrors(ctx: CoreContext): unknown[][] {
  const errors: unknown[][] = [];
  ctx.core.log.error = (...args: unknown[]): void => {
    errors.push(args);
  };
  return errors;
}

const GAME_TYPES: C2SType[] = [
  'move', 'castAdventure', 'levelUp', 'equip', 'unequip', 'dismissHero', 'build', 'recruit', 'hireHero', 'trade',
  'transfer', 'recruitDwelling', 'restart',
];
const ALL_TYPES: C2SType[] = [
  ...GAME_TYPES, 'register', 'login', 'resume', 'logout', 'battleAction', 'chat', 'allianceCreate', 'allianceInvite',
  'allianceJoin', 'allianceLeave', 'orderPost', 'orderAccept', 'orderCancel', 'requestLeaderboard', 'ping',
];

/** Generates plausible-but-hostile client messages (valid ids and words mixed with junk). */
class Fuzzer {
  readonly rng: Rng;

  constructor(seed: number, private readonly ctx: CoreContext, private readonly playerId: string) {
    this.rng = new Rng(seed);
  }

  private ids(): string[] {
    const w = this.ctx.world;
    const objs = Object.values(w.objects);
    return [
      ...Object.keys(w.heroes), ...objs.filter((o) => o.kind !== 'resource' && o.kind !== 'monster').map((o) => o.id),
      ...objs.slice(0, 5).map((o) => o.id), 'h-none', '', '__proto__', 'constructor',
    ];
  }

  private words(): string[] {
    return [
      ...Object.keys(CREATURES), ...Object.keys(BUILDINGS), ...Object.keys(SPELLS), ...Object.keys(SKILLS), ...RESOURCE_IDS,
      ...ARTIFACT_SLOTS, ...FACTION_IDS, 'global', 'alliance', 'whisper', 'toString', 'valueOf',
    ];
  }

  junk(depth = 0): unknown {
    const r = this.rng;
    switch (r.int(0, 9)) {
      case 0: return null;
      case 1: return r.chance(0.5);
      case 2: return r.pick([-1, 0, 1, 2, 6, 7, 99, -2147483648, 2147483647, 2 ** 53 - 1, -(2 ** 53 - 1), 2 ** 53 + 2, 1e308, -1e308, 0.5, -0.0001]);
      case 3: return r.pick(['', ' ', 'x', '__proto__', 'constructor', 'prototype', 'hasOwnProperty', '\u{1F600}', '\u0000', '<b>', 'a'.repeat(70), 'b'.repeat(3000)]);
      case 4: return r.pick(this.ids());
      case 5: return r.pick(this.words());
      case 6: return depth < 2 ? [this.junk(depth + 1), this.junk(depth + 1)] : [];
      case 7: return depth < 2 ? { kind: r.pick(['hero', 'garrison', 'x']), id: r.pick(this.ids()) } : {};
      case 8: return depth < 2 ? { type: r.pick(['move', 'attack', 'shoot', 'cast', 'auto', 'retreat', 'junk']), to: { c: r.int(-2, 20), r: r.int(-2, 20) }, target: this.junk(depth + 1), on: r.chance(0.5) } : {};
      default: return r.int(-3, 40);
    }
  }

  private coord(axis: 'x' | 'y'): number {
    const heroes = heroesOf(this.ctx, this.playerId);
    const size = axis === 'x' ? this.ctx.world.map.width : this.ctx.world.map.height;
    if (heroes.length > 0 && this.rng.chance(0.7)) return this.rng.pick(heroes)[axis] + this.rng.int(-6, 6);
    return this.rng.int(-2, size + 1);
  }

  private plausible(field: string): unknown {
    const r = this.rng;
    const w = this.ctx.world;
    const own = heroesOf(this.ctx, this.playerId);
    const myTowns = Object.values(w.objects).filter((o): o is TownObj => o.kind === 'town' && o.owner === this.playerId);
    switch (field) {
      case 'heroId': return own.length > 0 && r.chance(0.8) ? r.pick(own).id : r.pick(this.ids());
      case 'townId': return myTowns.length > 0 && r.chance(0.8) ? r.pick(myTowns).id : r.pick(this.ids());
      case 'x': return this.coord('x');
      case 'y': return this.coord('y');
      case 'spell': return r.pick(Object.keys(SPELLS));
      case 'skill': {
        const offered = own.flatMap((h) => h.levelUps[0]?.skillOptions ?? []);
        if (offered.length > 0 && r.chance(0.5)) return r.pick(offered);
        return r.chance(0.1) ? null : r.pick(Object.keys(SKILLS));
      }
      case 'backpackIndex': return r.chance(0.8) ? r.int(0, 2) : r.int(-1, 20);
      case 'offer': return r.chance(0.8) ? r.int(0, 1) : r.int(-1, 5);
      case 'fromSlot': case 'toSlot': return r.chance(0.85) ? r.int(0, ARMY_SLOTS - 1) : r.pick([-1, ARMY_SLOTS, 99]);
      case 'slot': return r.pick(ARTIFACT_SLOTS);
      case 'building': return r.pick(Object.keys(BUILDINGS));
      case 'creature': return r.pick(Object.keys(CREATURES));
      case 'count': case 'amount': case 'giveAmount': case 'wantAmount': return r.pick([0, 1, 2, 5, 10, 100, -1, 2 ** 40]);
      case 'toHero': case 'on': return r.chance(0.5);
      case 'give': case 'get': case 'want': return r.pick(RESOURCE_IDS);
      case 'from': case 'to': {
        if (r.chance(0.5) && own.length > 0) return { kind: 'hero', id: r.pick(own).id };
        if (myTowns.length > 0) return { kind: 'garrison', id: r.pick(myTowns).id };
        return { kind: 'hero', id: 'h-none' };
      }
      case 'dwellingId': {
        const dwellings = Object.values(w.objects).filter((o) => o.kind === 'dwelling');
        const underHero = dwellings.filter((d) => own.some((h) => h.x === d.x && h.y === d.y));
        if (underHero.length > 0 && r.chance(0.7)) return r.pick(underHero).id;
        return r.pick(dwellings.map((o) => o.id).concat(['o-none']));
      }
      case 'faction': return r.pick([...FACTION_IDS, 'nope']);
      case 'channel': return r.pick(['global', 'alliance', 'whisper', 'x']);
      case 'text': return r.pick(['hello', '', 'x'.repeat(1999), '<script>alert(1)</script>']);
      case 'action': return this.junk(1);
      default: return this.junk();
    }
  }

  private static FIELDS: Record<C2SType, string[]> = {
    register: ['name', 'password', 'faction'], login: ['name', 'password'], resume: ['token'], logout: [],
    move: ['heroId', 'x', 'y'], castAdventure: ['heroId', 'spell'], levelUp: ['heroId', 'skill'],
    equip: ['heroId', 'backpackIndex'], unequip: ['heroId', 'slot'], dismissHero: ['heroId'],
    build: ['townId', 'building'], recruit: ['townId', 'creature', 'count', 'toHero'], hireHero: ['townId', 'offer'],
    trade: ['townId', 'give', 'get', 'amount'], transfer: ['from', 'fromSlot', 'to', 'toSlot', 'count'],
    recruitDwelling: ['heroId', 'dwellingId', 'count'], battleAction: ['battleId', 'action'],
    chat: ['channel', 'to', 'text'], allianceCreate: ['name', 'tag'], allianceInvite: ['player'], allianceJoin: ['allianceId'],
    allianceLeave: [], orderPost: ['give', 'giveAmount', 'want', 'wantAmount'], orderAccept: ['orderId'],
    orderCancel: ['orderId'], requestLeaderboard: [], restart: ['faction'], ping: ['ts'],
  };

  /** One message as JSON text (sometimes with extra or prototype-polluting fields). */
  message(types: readonly C2SType[]): string {
    const r = this.rng;
    // Destructive intents are rare, so the others find heroes and towns to act on.
    const t = r.weighted(types, types.map((x) => (x === 'dismissHero' || x === 'restart' ? 1 : 8)));
    const msg: Record<string, unknown> = { t: r.chance(0.01) ? this.junk() : t };
    for (const f of Fuzzer.FIELDS[t]) {
      if (r.chance(0.02)) continue;
      msg[f] = r.chance(0.93) ? this.plausible(f) : this.junk();
    }
    if (r.chance(0.1)) msg[r.pick(['extra', 'playerId', 'owner', 'resources'])] = this.junk();
    let text = JSON.stringify(msg);
    if (r.chance(0.05)) text = `${text.slice(0, -1)},"__proto__":{"polluted":"yes"},"constructor":{"prototype":{"polluted":"yes"}}}`;
    return text;
  }
}

/**
 * Keeps the fuzzed player able to act: at least two heroes (clones of a real hero), resources, movement,
 * mana, adventure spells, artifacts in the backpack, pending level-ups, a marketplace, and sometimes a
 * hero standing on a map dwelling. Returns nothing; mutates the world directly.
 */
function replenish(ctx: CoreContext, pid: string, template: Hero, rng: Rng, round: number): void {
  const w = ctx.world;
  const p = w.players[pid];
  for (const r of RESOURCE_IDS) p.resources[r] = 100_000;
  const towns = Object.values(w.objects).filter((o): o is TownObj => o.kind === 'town' && o.owner === pid);
  for (const t of towns) {
    if (!t.buildings.includes('market')) t.buildings.push('market');
    t.builtToday = false;
  }
  const anchor = towns[0] ?? heroesOf(ctx, pid)[0] ?? { x: template.x, y: template.y };
  while (heroesOf(ctx, pid).length < 2) {
    const spot = freeTiles(ctx, anchor.x, anchor.y + 1, 8)[0];
    if (!spot) break;
    const id = ctx.newId('h');
    w.heroes[id] = { ...(JSON.parse(JSON.stringify(template)) as Hero), id, owner: pid, x: spot.x, y: spot.y, inBattle: null };
  }
  const occupied = new Set(Object.values(w.heroes).map((h) => h.y * w.map.width + h.x));
  for (const h of heroesOf(ctx, pid)) {
    h.movement = 3000;
    h.mana = 100;
    h.spells = [...new Set([...h.spells, 'farsight' as const, 'waygate' as const])];
    if (h.backpack.length < 3) h.backpack.push(rng.pick(Object.keys(ARTIFACTS) as Hero['backpack']));
    if (round % 3 === 0) ctx.game.grantXp(h.id, 3000);
    const base = template.army.find((st) => st !== null)?.creature;
    if (base && !h.army.some((st) => st !== null)) h.army[0] = { creature: base, count: 10 };
  }
  if (round % 2 === 1) {
    const d = rng.pick(Object.values(w.objects).filter((o): o is DwellingObj => o.kind === 'dwelling'));
    const h = heroesOf(ctx, pid)[0];
    if (d && h && !occupied.has(d.y * w.map.width + d.x)) {
      h.x = d.x;
      h.y = d.y;
      d.owner = pid;
      d.available = 5;
    }
  }
  ctx.markDirty();
}

describe('hostile clients', () => {
  let srv: TestServer;
  let a: { c: TestClient; auth: AuthResult };
  let errors: unknown[][];

  beforeAll(async () => {
    srv = await startTestServer();
    errors = recordErrors(srv.ctx);
    stubBattles(srv.ctx, null);
    const c = await TestClient.connect(srv.url);
    a = { c, auth: await c.register(uniqueName('rbA'), 'dominion') };
    const other = await TestClient.connect(srv.url);
    await other.register(uniqueName('rbB'), 'sylvan');
    await other.close();
  });

  afterAll(async () => {
    await a.c.close();
    await srv.close();
  });

  it('thousands of fuzzed game intents only produce errors and keep the world valid', async () => {
    const ctx = srv.ctx;
    const pid = a.auth.playerId;
    const fuzz = new Fuzzer(20261212, ctx, pid);
    const template = JSON.parse(JSON.stringify(firstHero(ctx, pid))) as Hero;
    let accepted = 0;
    const unexpected: string[] = [];
    for (let i = 0; i < 4000; i++) {
      if (i % 100 === 0) {
        // Now and then the player loses its towns, so `restart` can succeed.
        if (i % 1000 === 600) for (const o of Object.values(ctx.world.objects)) if (o.kind === 'town' && o.owner === pid) o.owner = null;
        replenish(ctx, pid, template, fuzz.rng, i / 100);
      }
      const text = fuzz.message(GAME_TYPES);
      const checked = validateMessage(JSON.parse(text));
      if (!checked.ok) continue;
      accepted++;
      try {
        ctx.game.handle(pid, checked.msg);
      } catch (e) {
        unexpected.push(`${text.slice(0, 200)} -> ${(e as Error).stack ?? String(e)}`);
      }
      if (i % 50 === 0) {
        ctx.core.sync.flushNow();
        const problems = worldProblems(ctx);
        if (problems.length > 0) throw new Error(`after ${text.slice(0, 300)}:\n${problems.join('\n')}`);
      }
    }
    expect(unexpected).toEqual([]);
    expect(accepted).toBeGreaterThan(3200);
    expect(worldProblems(ctx)).toEqual([]);
    expect(errors).toEqual([]);
    // Still serving.
    await a.c.act({ t: 'ping', ts: 1 });
  });

  it('every message type with junk fields over the socket: only errors, no internal failures', async () => {
    const c = await TestClient.connect(srv.url);
    const name = uniqueName('rbC');
    const auth = await c.register(name, 'covenant');
    const fuzz = new Fuzzer(77, srv.ctx, auth.playerId);
    for (let round = 0; round < 4; round++) {
      for (let i = 0; i < 40; i++) c.sendRaw(fuzz.message(ALL_TYPES.filter((t) => t !== 'logout')));
      await sleep(1500); // stay under the rate limit
    }
    await c.act({ t: 'ping', ts: 2 });
    expect(c.messages.filter((m) => m.t === 'error' && /internal/i.test(m.error))).toEqual([]);
    expect(errors).toEqual([]);
    expect(worldProblems(srv.ctx)).toEqual([]);
    await c.close();
  });

  it('frame-level junk is answered with errors; oversized frames close the connection', async () => {
    const c = await TestClient.connect(srv.url);
    const cases: [string | Buffer, RegExp][] = [
      ['not json', /invalid JSON/],
      ['null', /JSON objects/],
      ['[1,2]', /JSON objects/],
      ['"move"', /JSON objects/],
      ['{"t":42}', /Unknown message type/],
      ['{"t":"teleport"}', /Unknown message type/],
      ['{"t":"hasOwnProperty"}', /Unknown message type/],
      ['{"t":"__proto__"}', /Unknown message type/],
      ['{"t":"move","heroId":"h1","x":1.5,"y":1}', /bad x/],
      ['{"t":"move","heroId":"h1","x":1}', /missing y/],
      [`${'['.repeat(6000)}${']'.repeat(6000)}`, /JSON objects|invalid JSON/],
    ];
    for (const [frame, re] of cases) {
      c.sendRaw(frame as string);
      expect((await c.next('error')).error).toMatch(re);
    }
    c.ws.send(Buffer.from([1, 2, 3]), { binary: true });
    expect((await c.next('error')).error).toMatch(/Only text JSON/);
    c.sendRaw('{"t":"ping","ts":5,"__proto__":{"polluted":"yes"}}');
    expect((await c.next('pong')).ts).toBe(5);
    expect((({}) as Record<string, unknown>).polluted).toBeUndefined();

    c.sendRaw(JSON.stringify({ t: 'chat', channel: 'global', text: 'x'.repeat(MAX_MESSAGE_BYTES + 10) }));
    expect((await c.closed).code).toBe(1009);
    const d = await TestClient.connect(srv.url);
    await d.act({ t: 'ping', ts: 6 });
    await d.close();
  });

  it('game messages need authentication; auth messages are refused once logged in', async () => {
    const victim = await TestClient.connect(srv.url);
    const v = await victim.register(uniqueName('rbV'));
    const victimHero = firstHero(srv.ctx, v.playerId);
    const c = await TestClient.connect(srv.url);
    await c.act({ t: 'move', heroId: victimHero.id, x: 1, y: 1 });
    expect((await c.next('error')).error).toBe('Not authenticated');
    await c.act({ t: 'requestLeaderboard' });
    expect((await c.next('error')).error).toBe('Not authenticated');
    await c.register(uniqueName('rbD'));
    await c.act({ t: 'login', name: 'someone', password: 'whatever' });
    expect((await c.next('error')).error).toBe('Already logged in');
    // Another player's hero and town cannot be commanded.
    const pos = { x: victimHero.x, y: victimHero.y };
    await c.act({ t: 'move', heroId: victimHero.id, x: pos.x + 1, y: pos.y });
    expect((await c.next('error')).error).toBe('Unknown hero');
    await c.act({ t: 'build', townId: homeTown(srv.ctx, v.playerId).id, building: 'fort2' });
    expect((await c.next('error')).error).toBe('You do not own this town');
    await c.act({ t: 'dismissHero', heroId: victimHero.id });
    expect((await c.next('error')).error).toBe('Unknown hero');
    expect(srv.ctx.world.heroes[victimHero.id]).toBeDefined();
    expect({ x: victimHero.x, y: victimHero.y }).toEqual(pos);
    await c.close();
    await victim.close();
  });

  it('repeated failed logins close the connection', async () => {
    const c = await TestClient.connect(srv.url);
    for (let i = 0; i < 10; i++) {
      c.send({ t: 'login', name: 'nobody-here', password: 'wrong-pass' });
      expect((await c.next('authError')).error).toBe('Invalid name or password');
    }
    expect((await c.closed).code).toBe(POLICY_CLOSE_CODE);
  });

  it('rate limit: bursts beyond the bucket are refused with one error per second; floods are disconnected', async () => {
    const c = await TestClient.connect(srv.url);
    for (let i = 0; i < 100; i++) c.send({ t: 'ping', ts: i });
    await c.next('error', (m) => m.error === 'Too many requests, slow down');
    await sleep(300);
    const pongs = c.messages.filter((m) => m.t === 'pong').length;
    expect(pongs).toBeGreaterThanOrEqual(RATE_BURST);
    expect(pongs).toBeLessThan(RATE_BURST + 15);
    expect(c.messages.filter((m) => m.t === 'error').length).toBe(1);
    await sleep(1000);
    await c.act({ t: 'ping', ts: 1000 });
    await c.close();

    const f = await TestClient.connect(srv.url);
    for (let i = 0; i < 800; i++) f.send({ t: 'ping', ts: i });
    expect((await f.closed).code).toBe(POLICY_CLOSE_CODE);
    const g = await TestClient.connect(srv.url);
    await g.act({ t: 'ping', ts: 7 });
    await g.close();
    expect(errors).toEqual([]);
  });
});
