// Protocol fuzzing (agent: server-harden): every client->server message type is sent over a real socket with
// hostile content — wrong types, missing fields, negative / huge / fractional / non-finite numbers, overlong
// strings, unknown ids, other players' ids, prototype keys such as "__proto__" and "constructor", malformed
// JSON frames — first by an authenticated player, then by an unauthenticated connection. Every single
// request must be answered with exactly one error, must not change the world (worldSnapshot: every
// collection, the id counters and the world RNG), and must never reach an internal error path; the world
// invariants are checked after every batch.
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest';
import type { C2SType, S2C } from '../../shared/protocol';
import { MAX_CHAT_LEN, MAX_MESSAGE_BYTES } from '../../shared/protocol';
import type { ArtifactId, DwellingObj, TownObj } from '../../shared/types';
import { BACKPACK_MAX } from '../../shared/constants';
import { SPELLS } from '../../shared/data/spells';
import { footprintTiles } from '../../shared/grid';
import { buildNavGrid } from '../../shared/pathfinding';
import { activeUnit } from '../../shared/battle/engine';
import { POLICY_CLOSE_CODE } from '../../server/session';
import {
  TestClient, addObject, firstHero, heroesOf, homeTown, placeHero, setArmy, startTestServer, uniqueName, type TestServer,
} from './helpers';
import { addMonster, addTown } from './battles-fixtures';
import {
  arena, driveBattle, invariantProblems, joinPlayer, latestBattle, recordErrors, settle, unthrottle, worldSnapshot, type Player,
} from './e2e-fixtures';

let srv: TestServer;
let A: Player;
let B: Player;
let offlineName = '';
let errors: unknown[][] = [];
let consoleErrors: ReturnType<typeof vi.spyOn>;
const ids = {
  heroA: '', heroA2: '', townA: '', townA2: '', dwellingA: '', orderA: '',
  heroB: '', townB: '', dwellingB: '', battleB: '', orderB: '', allianceB: '', allianceBName: '', allianceBTag: '',
  creatureA: '', availableA: 0, blockedTile: { x: 0, y: 0 },
};

const PROTO_KEYS = ['__proto__', 'constructor', 'prototype', 'toString', 'hasOwnProperty', 'valueOf', '__defineGetter__', 'isPrototypeOf'];
/** Id-like strings that must never resolve to anything a player may act on. */
const junkIds = (...others: string[]): string[] => [...PROTO_KEYS, '', ' ', 'h0', 'o0', 'b0', 'x'.repeat(64), 'h1 ', '\u0000', ...others];
const INTERNAL = ['Internal server error', 'Something went wrong. Please try again.'];

beforeAll(async () => {
  consoleErrors = vi.spyOn(console, 'error');
  srv = await startTestServer({ mapSize: 64, dayLengthMs: 3_600_000 });
  errors = recordErrors(srv);
  const ctx = srv.ctx;
  A = await joinPlayer(srv, 'fza', 'dominion');
  B = await joinPlayer(srv, 'fzb', 'sylvan');
  const gone = await joinPlayer(srv, 'fzd', 'covenant');
  offlineName = gone.name;
  await gone.c.close();

  // A: two heroes standing next to each other (the second hired in the tavern), two towns, a market, an own
  // dwelling, an open order, an equipped artifact and a backpack item.
  const townA = homeTown(ctx, A.pid);
  ids.townA = townA.id;
  await A.c.act({ t: 'hireHero', townId: townA.id, offer: 0 });
  const [h1, h2] = heroesOf(ctx, A.pid);
  ids.heroA = h1.id;
  ids.heroA2 = h2.id;
  const a = arena(srv, 12, 6);
  placeHero(ctx, h1.id, a.x + 1, a.y + 1);
  placeHero(ctx, h2.id, a.x + 2, a.y + 1);
  setArmy(ctx, h1.id, [['militia', 10], ['longbowman', 4]]);
  setArmy(ctx, h2.id, [['militia', 3]]);
  h1.spells = [];
  h1.mana = 0;
  h1.artifacts = { weapon: 'ironbound_blade' as ArtifactId };
  h1.backpack = ['charm_of_fortune' as ArtifactId];
  h2.artifacts = { weapon: 'ironbound_blade' as ArtifactId };
  h2.backpack = Array.from({ length: BACKPACK_MAX }, () => 'scholars_cap' as ArtifactId);
  townA.buildings.push('market');
  const townA2 = addTown(srv, a.x + 8, a.y + 4, [['militia', 5]], { owner: A.pid, faction: 'dominion', name: 'Fuzzhold' });
  ids.townA2 = townA2.id;
  ids.dwellingA = addObject<DwellingObj>(ctx, { kind: 'dwelling', x: a.x + 5, y: a.y + 4, creature: 'militia', available: 3, owner: A.pid }).id;
  const entry = Object.entries(townA.available).find(([, n]) => n > 0);
  if (!entry) throw new Error('no creature available in the home town');
  [ids.creatureA, ids.availableA] = entry;
  await A.c.act({ t: 'orderPost', give: 'wood', giveAmount: 2, want: 'gold', wantAmount: 50 });
  ids.orderA = Object.values(ctx.world.orders).find((o) => o.seller === A.pid)!.id;

  // B: a town, a dwelling, an order A cannot afford, an alliance, and a battle B leaves waiting for orders.
  const townB = homeTown(ctx, B.pid);
  ids.townB = townB.id;
  // findArenaSite only avoids towns and heroes, and painting an arena deletes other objects near it: keep B's
  // arena far from A's so it cannot erase A's dwelling.
  const b = arena(srv, 10, 5, { x: a.x < 32 ? a.x + 28 : a.x - 28, y: a.y < 32 ? a.y + 26 : a.y - 26 });
  if (b.x < a.x + 14 && a.x < b.x + 12 && b.y < a.y + 8 && a.y < b.y + 7) throw new Error("B's arena overlaps A's");
  const hb = firstHero(ctx, B.pid);
  ids.heroB = hb.id;
  ids.dwellingB = addObject<DwellingObj>(ctx, { kind: 'dwelling', x: b.x + 7, y: b.y + 3, creature: 'thornling', available: 5, owner: B.pid }).id;
  await B.c.act({ t: 'orderPost', give: 'wood', giveAmount: 1, want: 'moonstone', wantAmount: 1_000_000 });
  ids.orderB = Object.values(ctx.world.orders).find((o) => o.seller === B.pid)!.id;
  await B.c.act({ t: 'allianceCreate', name: 'Fuzz Pact', tag: 'FZ' });
  const alliance = Object.values(ctx.world.alliances)[0];
  ids.allianceB = alliance.id;
  ids.allianceBName = alliance.name;
  ids.allianceBTag = alliance.tag;
  placeHero(ctx, hb.id, b.x + 1, b.y + 1);
  setArmy(ctx, hb.id, [['thornling', 20]]);
  hb.movement = 3000;
  const wolves = addMonster(srv, b.x + 3, b.y + 1, 'dire_wolf', 3);
  await B.c.act({ t: 'move', heroId: hb.id, x: wolves.x, y: wolves.y });
  const started = await B.c.next('battle', (m) => m.battle.status === 'active');
  ids.battleB = started.battle.id;

  // A tile no path can reach: impassable terrain that no building covers.
  const nav = buildNavGrid(ctx.core.map, Object.values(ctx.world.objects), [], { selfHeroId: null, pathfindingPct: 0 });
  const covered = new Set<number>();
  for (const o of Object.values(ctx.world.objects)) for (const [x, y] of footprintTiles(o)) covered.add(y * nav.width + x);
  const blocked = nav.blocked.findIndex((v, i) => v === 1 && !covered.has(i));
  if (blocked < 0) throw new Error('no impassable tile');
  ids.blockedTile = { x: blocked % nav.width, y: Math.floor(blocked / nav.width) };
  await settle(ctx, [A.c, B.c]);
}, 30_000);

afterAll(async () => {
  consoleErrors?.mockRestore();
  await A?.c.close();
  await B?.c.close();
  await srv?.close();
});

/** Replies that tell the client what happened (syncs, events, chat and lists are not replies). */
function replies(c: TestClient): S2C[] {
  return c.pending.filter((m) => m.t === 'error' || m.t === 'notice' || m.t === 'authError' || m.t === 'authOk' || m.t === 'leaderboard');
}

type Probe = { label: string; msg?: unknown; raw?: string; binary?: boolean };

/**
 * Sends each probe from player `p` and checks: exactly one `error` reply (none internal), the world unchanged.
 * Returns the problems found (empty = all rejected cleanly).
 */
async function probe(p: Player, probes: Probe[]): Promise<string[]> {
  const problems: string[] = [];
  const ctx = srv.ctx;
  for (const pr of probes) {
    unthrottle(ctx, p.pid);
    p.c.drain();
    const before = worldSnapshot(ctx);
    if (pr.binary) p.c.ws.send(Buffer.from(pr.raw ?? ''));
    else if (pr.raw !== undefined) p.c.sendRaw(pr.raw);
    else p.c.send(pr.msg);
    await p.c.act({ t: 'ping', ts: 1 });
    const got = replies(p.c);
    const errs = got.filter((m): m is Extract<S2C, { t: 'error' }> => m.t === 'error');
    if (errs.length !== 1 || got.length !== 1) problems.push(`${pr.label}: replies ${JSON.stringify(got).slice(0, 300)}`);
    for (const e of errs) if (INTERNAL.includes(e.error)) problems.push(`${pr.label}: internal error`);
    if (worldSnapshot(ctx) !== before) problems.push(`${pr.label}: the world changed`);
  }
  return problems;
}

function healthy(): void {
  expect(invariantProblems(srv.ctx)).toEqual([]);
  expect(errors).toEqual([]);
  expect(consoleErrors).not.toHaveBeenCalled();
}

// ----- Field-level fuzzing: values the message validator must refuse ----------------------------------

type Kind = 'str' | 'int' | 'num' | 'strOrNull' | 'bool' | 'armyRef' | 'action';
interface Field { kind: Kind; max?: number; optional?: boolean }
const S = (max = 64): Field => ({ kind: 'str', max });
const I: Field = { kind: 'int' };

/** Field kinds of every message (mirrors server/session.ts SCHEMAS). */
const FIELDS: Record<C2SType, Record<string, Field>> = {
  register: { name: S(32), password: S(128), faction: S(32) },
  login: { name: S(32), password: S(128) },
  resume: { token: S(128) },
  logout: {},
  move: { heroId: S(), x: I, y: I },
  castAdventure: { heroId: S(), spell: S(32) },
  levelUp: { heroId: S(), skill: { kind: 'strOrNull', max: 32 } },
  equip: { heroId: S(), backpackIndex: I },
  unequip: { heroId: S(), slot: S(16) },
  dismissHero: { heroId: S() },
  build: { townId: S(), building: S(16) },
  recruit: { townId: S(), creature: S(), count: I, toHero: { kind: 'bool', optional: true } },
  hireHero: { townId: S(), offer: I },
  trade: { townId: S(), give: S(16), get: S(16), amount: I },
  transfer: { from: { kind: 'armyRef' }, fromSlot: I, to: { kind: 'armyRef' }, toSlot: I, count: { kind: 'int', optional: true } },
  recruitDwelling: { heroId: S(), dwellingId: S(), count: I },
  battleAction: { battleId: S(), action: { kind: 'action' } },
  chat: { channel: S(16), to: { kind: 'str', max: 32, optional: true }, text: S(2000) },
  allianceCreate: { name: S(64), tag: S(16) },
  allianceInvite: { player: S(32) },
  allianceJoin: { allianceId: S() },
  allianceLeave: {},
  orderPost: { give: S(16), giveAmount: I, want: S(16), wantAmount: I },
  orderAccept: { orderId: S() },
  orderCancel: { orderId: S() },
  requestLeaderboard: {},
  restart: { faction: S(32) },
  ping: { ts: { kind: 'num' } },
};

const BAD: Record<Kind, unknown[]> = {
  str: [123, 0, -1, 1.5, true, false, null, [], ['h1'], {}, { id: 'h1' }],
  int: ['1', '', '0x10', true, false, null, [], [1], {}, { valueOf: 1 }, 0.5, -0.5, 1.5, 2 ** 53, -(2 ** 53), 1e300, -1e300, Number.MAX_VALUE],
  num: ['1', '', true, false, null, [], {}],
  strOrNull: [123, true, false, [], {}, 'x'.repeat(33)],
  bool: ['true', 'false', 1, 0, null, [], {}],
  armyRef: [
    null, 'hero', 123, true, [], {}, ['hero', 'h1'], { kind: 'hero' }, { kind: 'hero', id: '' }, { kind: 'hero', id: 5 },
    { kind: 'hero', id: null }, { kind: 'castle', id: 'h1' }, { kind: '__proto__', id: 'h1' }, { kind: 'hero', id: 'x'.repeat(65) },
  ],
  action: [
    null, 'move', 1, true, [], {}, { type: 1 }, { type: null }, { type: 'x'.repeat(33) }, { type: 'move', to: null },
    { type: 'move', to: 5 }, { type: 'move', to: { c: '1', r: 1 } }, { type: 'move', to: { c: 1 } }, { type: 'move', to: [1, 2] },
    { type: 'attack', target: [] }, { type: 'attack', target: null }, { type: 'attack', target: 'x'.repeat(33) },
    { type: 'cast', spell: {} }, { type: 'move', from: 5 }, { type: 'attack', target: 1, from: null },
  ],
};

/** A message of type `t` whose fields are all of the right kind (values chosen to be harmless). */
function shapeOf(t: C2SType): Record<string, unknown> {
  const out: Record<string, unknown> = { t };
  for (const [name, f] of Object.entries(FIELDS[t])) {
    if (f.optional) continue;
    out[name] = f.kind === 'str' ? 'nope' : f.kind === 'int' ? 0 : f.kind === 'num' ? 0 : f.kind === 'strOrNull' ? null
      : f.kind === 'bool' ? false : f.kind === 'armyRef' ? { kind: 'hero', id: 'nope' } : { type: 'wait' };
  }
  return out;
}

function fieldProbes(t: C2SType): Probe[] {
  const out: Probe[] = [];
  for (const [name, f] of Object.entries(FIELDS[t])) {
    const values = [...BAD[f.kind]];
    if (f.kind === 'str' && (f.max ?? 64) < 64) values.push('x'.repeat((f.max ?? 64) + 1));
    if (f.kind === 'str') values.push('x'.repeat(5000));
    for (const v of values) out.push({ label: `${t}.${name}=${JSON.stringify(v)?.slice(0, 40)}`, msg: { ...shapeOf(t), [name]: v } });
    if (!f.optional) {
      const msg = shapeOf(t);
      delete msg[name];
      out.push({ label: `${t} without ${name}`, msg });
    }
  }
  return out;
}

describe('every message type with fields the validator must refuse', () => {
  const types = Object.keys(FIELDS).filter((t) => Object.keys(FIELDS[t as C2SType]).length > 0) as C2SType[];
  for (const t of types) {
    it(t, async () => {
      expect(await probe(A, fieldProbes(t))).toEqual([]);
      healthy();
    });
  }

  it('malformed frames: broken JSON, non-objects, unknown types, prototype keys, non-finite numbers, deep nesting', async () => {
    const raws = [
      '', ' ', 'not json', '{', '}', '[', '{"t":', '{"t":"move"', 'null', 'true', '123', '"move"', '[]', '[{"t":"ping","ts":1}]',
      '{"t":"move","heroId":"nope","x":NaN,"y":1}', '{"t":"move","heroId":"nope","x":Infinity,"y":1}',
      '{"t":"move","heroId":"nope","x":1e400,"y":1}', '{"t":"move","heroId":"nope","x":-1e400,"y":1}', '{"t":"ping","ts":1e400}',
      '{"t":"move","heroId":"nope","x":1,"y":1,}', '{"__proto__":{"t":"ping","ts":1}}', '{"t":"move","__proto__":{"heroId":"nope","x":1,"y":1}}',
      '{"t":"move","constructor":{"prototype":{"polluted":1}},"heroId":"nope","x":1,"y":1}',
      '{"t":"__proto__"}', '{"t":"constructor"}', '{"t":"toString"}', '{"t":"hasOwnProperty"}', '{"t":"valueOf"}', '{"t":"MOVE"}',
      '{"t":" move"}', '{"t":["move"]}', '{"t":null}', '{"t":1}', '{}', '{"t":"move","heroId":"\\ud800","x":1,"y":1}',
      '\u0000', '﻿{"t":"ping","ts":1}', `${'['.repeat(5000)}${']'.repeat(5000)}`,
      `{"t":"chat","channel":"global","text":${'['.repeat(4000)}${']'.repeat(4000)}}`,
      `{"t":"move","heroId":"nope","x":1,"y":1,"pad":"${'x'.repeat(MAX_MESSAGE_BYTES - 200)}"}`,
    ];
    const probes: Probe[] = raws.map((raw, i) => ({ label: `raw#${i} ${raw.slice(0, 30)}`, raw }));
    probes.push({ label: 'binary frame', raw: '{"t":"ping","ts":1}', binary: true });
    expect(await probe(A, probes)).toEqual([]);
    expect(({} as Record<string, unknown>).polluted).toBeUndefined();
    healthy();
  });
});

// ----- Semantic fuzzing: well-formed requests the game must refuse --------------------------------------

describe('well-formed requests with hostile content', () => {
  const W = (): number => srv.ctx.world.map.width;
  const H = (): number => srv.ctx.world.map.height;
  const bigInts = [-1, -(2 ** 53 - 1), 2 ** 53 - 1, 1_000_000_001];

  it('auth messages while logged in', async () => {
    expect(await probe(A, [
      { label: 'register', msg: { t: 'register', name: uniqueName('dup'), password: 'secret-pass', faction: 'dominion' } },
      { label: 'login', msg: { t: 'login', name: A.name, password: 'secret-pass' } },
      { label: 'resume', msg: { t: 'resume', token: A.token } },
    ])).toEqual([]);
    healthy();
  });

  it('move', async () => {
    const h = srv.ctx.world.heroes[ids.heroA];
    const probes: Probe[] = junkIds(ids.heroB, ids.townA, ids.orderB, ids.battleB).map((id) => ({
      label: `move hero ${JSON.stringify(id)}`, msg: { t: 'move', heroId: id, x: h.x + 1, y: h.y + 3 },
    }));
    for (const [x, y] of [[-1, 0], [0, -1], [W(), 0], [0, H()], [1e9, 1], [1, -1e9], [2 ** 53 - 1, 0], [0, -(2 ** 53 - 1)]]) {
      probes.push({ label: `move to ${x},${y}`, msg: { t: 'move', heroId: ids.heroA, x, y } });
    }
    probes.push({ label: 'move onto impassable terrain', msg: { t: 'move', heroId: ids.heroA, ...ids.blockedTile } });
    expect(await probe(A, probes)).toEqual([]);
    healthy();
  });

  it('castAdventure, levelUp, equip, unequip, dismissHero', async () => {
    const battleSpell = Object.values(SPELLS).find((s) => s.target !== 'adventure')!.id;
    const probes: Probe[] = [];
    for (const id of junkIds(ids.heroB)) {
      probes.push({ label: `cast hero ${JSON.stringify(id)}`, msg: { t: 'castAdventure', heroId: id, spell: 'farsight' } });
      probes.push({ label: `levelUp hero ${JSON.stringify(id)}`, msg: { t: 'levelUp', heroId: id, skill: null } });
      probes.push({ label: `equip hero ${JSON.stringify(id)}`, msg: { t: 'equip', heroId: id, backpackIndex: 0 } });
      probes.push({ label: `unequip hero ${JSON.stringify(id)}`, msg: { t: 'unequip', heroId: id, slot: 'weapon' } });
      probes.push({ label: `dismiss hero ${JSON.stringify(id)}`, msg: { t: 'dismissHero', heroId: id } });
    }
    for (const spell of ['nope', '', battleSpell, 'farsight', 'waygate', ...PROTO_KEYS]) {
      probes.push({ label: `cast ${spell}`, msg: { t: 'castAdventure', heroId: ids.heroA, spell } });
    }
    for (const skill of [null, 'nope', '', ...PROTO_KEYS]) {
      probes.push({ label: `levelUp ${skill}`, msg: { t: 'levelUp', heroId: ids.heroA, skill } });
    }
    for (const backpackIndex of [-1, 1, 7, ...bigInts]) {
      probes.push({ label: `equip #${backpackIndex}`, msg: { t: 'equip', heroId: ids.heroA, backpackIndex } });
    }
    for (const slot of ['nope', '', 'Weapon', ...PROTO_KEYS.filter((k) => k.length <= 16)]) {
      probes.push({ label: `unequip ${slot}`, msg: { t: 'unequip', heroId: ids.heroA, slot } });
    }
    probes.push({ label: 'unequip an empty slot', msg: { t: 'unequip', heroId: ids.heroA, slot: 'amulet' } });
    probes.push({ label: 'unequip into a full backpack', msg: { t: 'unequip', heroId: ids.heroA2, slot: 'weapon' } });
    expect(await probe(A, probes)).toEqual([]);
    healthy();
  });

  it('build, recruit, hireHero, trade', async () => {
    const probes: Probe[] = [];
    for (const id of junkIds(ids.townB, ids.heroA, ids.dwellingA, ids.orderA)) {
      const label = JSON.stringify(id);
      probes.push({ label: `build in ${label}`, msg: { t: 'build', townId: id, building: 'guild1' } });
      probes.push({ label: `recruit in ${label}`, msg: { t: 'recruit', townId: id, creature: ids.creatureA, count: 1 } });
      probes.push({ label: `hire in ${label}`, msg: { t: 'hireHero', townId: id, offer: 0 } });
      probes.push({ label: `trade in ${label}`, msg: { t: 'trade', townId: id, give: 'gold', get: 'wood', amount: 1000 } });
    }
    for (const building of ['nope', '', 'hall1', 'market', 'tavern', 'hall4', 'dwell7', 'fort3', 'HALL2', ...PROTO_KEYS.filter((k) => k.length <= 16)]) {
      probes.push({ label: `build ${building}`, msg: { t: 'build', townId: ids.townA, building } });
    }
    for (const creature of ['nope', '', 'thornling', 'brigand', 'thrall', ...PROTO_KEYS]) {
      probes.push({ label: `recruit ${creature}`, msg: { t: 'recruit', townId: ids.townA, creature, count: 1 } });
    }
    for (const count of [0, ids.availableA + 1, 1_000_001, ...bigInts]) {
      probes.push({ label: `recruit x${count}`, msg: { t: 'recruit', townId: ids.townA, creature: ids.creatureA, count } });
    }
    probes.push({ label: 'recruit into an absent hero', msg: { t: 'recruit', townId: ids.townA, creature: ids.creatureA, count: 1, toHero: true } });
    for (const offer of [-1, 2, 99, ...bigInts]) probes.push({ label: `hire offer ${offer}`, msg: { t: 'hireHero', townId: ids.townA, offer } });
    probes.push({ label: 'hire without a tavern', msg: { t: 'hireHero', townId: ids.townA2, offer: 0 } });
    probes.push({ label: 'trade without a market', msg: { t: 'trade', townId: ids.townA2, give: 'gold', get: 'wood', amount: 1000 } });
    for (const [give, get] of [['nope', 'gold'], ['gold', 'nope'], ['__proto__', 'gold'], ['gold', 'constructor'], ['gold', 'gold'], ['', 'wood']]) {
      probes.push({ label: `trade ${give}->${get}`, msg: { t: 'trade', townId: ids.townA, give, get, amount: 10 } });
    }
    for (const amount of [0, -5, 1_000_000_001, ...bigInts]) {
      probes.push({ label: `trade amount ${amount}`, msg: { t: 'trade', townId: ids.townA, give: 'gold', get: 'wood', amount } });
    }
    probes.push({ label: 'trade too little', msg: { t: 'trade', townId: ids.townA, give: 'gold', get: 'moonstone', amount: 1 } });
    probes.push({ label: 'trade more than owned', msg: { t: 'trade', townId: ids.townA, give: 'moonstone', get: 'gold', amount: 999_999 } });
    expect(await probe(A, probes)).toEqual([]);

    // Without gold: hiring and recruiting are refused, nothing is paid.
    const player = srv.ctx.world.players[A.pid];
    const gold = player.resources.gold;
    player.resources.gold = 0;
    try {
      expect(await probe(A, [
        { label: 'hire without gold', msg: { t: 'hireHero', townId: ids.townA, offer: 0 } },
        { label: 'recruit without gold', msg: { t: 'recruit', townId: ids.townA, creature: ids.creatureA, count: 1 } },
        { label: 'build without gold', msg: { t: 'build', townId: ids.townA, building: 'guild1' } },
      ])).toEqual([]);
    } finally {
      player.resources.gold = gold;
    }
    healthy();
  });

  it('transfer and recruitDwelling', async () => {
    const hero = (id: string) => ({ kind: 'hero', id });
    const garrison = (id: string) => ({ kind: 'garrison', id });
    const probes: Probe[] = [];
    for (const id of junkIds(ids.heroB)) {
      probes.push({ label: `transfer from hero ${JSON.stringify(id)}`, msg: { t: 'transfer', from: hero(id), fromSlot: 0, to: hero(ids.heroA), toSlot: 6 } });
      probes.push({ label: `transfer to hero ${JSON.stringify(id)}`, msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 0, to: hero(id), toSlot: 6 } });
    }
    for (const id of junkIds(ids.townB, ids.heroA, ids.dwellingA)) {
      probes.push({ label: `transfer to garrison ${JSON.stringify(id)}`, msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 0, to: garrison(id), toSlot: 6 } });
      probes.push({ label: `transfer from garrison ${JSON.stringify(id)}`, msg: { t: 'transfer', from: garrison(id), fromSlot: 0, to: hero(ids.heroA), toSlot: 6 } });
    }
    for (const slot of [-1, 7, ...bigInts]) {
      probes.push({ label: `transfer from slot ${slot}`, msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: slot, to: hero(ids.heroA), toSlot: 6 } });
      probes.push({ label: `transfer to slot ${slot}`, msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 0, to: hero(ids.heroA), toSlot: slot } });
    }
    for (const count of [0, -1, 11, ...bigInts]) {
      probes.push({ label: `transfer x${count}`, msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 0, to: hero(ids.heroA), toSlot: 6, count } });
    }
    probes.push(
      { label: 'transfer onto itself', msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 0, to: hero(ids.heroA), toSlot: 0 } },
      { label: 'transfer an empty slot', msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 5, to: hero(ids.heroA), toSlot: 6 } },
      { label: 'transfer part onto another creature', msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 0, to: hero(ids.heroA), toSlot: 1, count: 1 } },
      { label: "transfer a hero's last creatures", msg: { t: 'transfer', from: hero(ids.heroA2), fromSlot: 0, to: hero(ids.heroA), toSlot: 6 } },
      { label: 'transfer between garrisons', msg: { t: 'transfer', from: garrison(ids.townA2), fromSlot: 0, to: garrison(ids.townA), toSlot: 6 } },
      { label: 'transfer with a town the hero is not in', msg: { t: 'transfer', from: hero(ids.heroA), fromSlot: 0, to: garrison(ids.townA2), toSlot: 6 } },
    );
    for (const id of junkIds(ids.heroB)) {
      probes.push({ label: `recruitDwelling hero ${JSON.stringify(id)}`, msg: { t: 'recruitDwelling', heroId: id, dwellingId: ids.dwellingA, count: 1 } });
    }
    for (const id of junkIds(ids.townA, ids.heroB, ids.orderB)) {
      probes.push({ label: `recruitDwelling at ${JSON.stringify(id)}`, msg: { t: 'recruitDwelling', heroId: ids.heroA, dwellingId: id, count: 1 } });
    }
    probes.push({ label: "recruitDwelling at B's dwelling", msg: { t: 'recruitDwelling', heroId: ids.heroA, dwellingId: ids.dwellingB, count: 1 } });
    probes.push({ label: 'recruitDwelling away from it', msg: { t: 'recruitDwelling', heroId: ids.heroA, dwellingId: ids.dwellingA, count: 1 } });
    expect(await probe(A, probes)).toEqual([]);

    // Standing on the dwellings: B's is not A's to use; A's own refuses bad counts.
    const ctx = srv.ctx;
    const h = ctx.world.heroes[ids.heroA];
    const home = { x: h.x, y: h.y };
    const dB = ctx.world.objects[ids.dwellingB] as DwellingObj;
    const dA = ctx.world.objects[ids.dwellingA] as DwellingObj;
    try {
      placeHero(ctx, ids.heroA, dB.x, dB.y);
      const onB = await probe(A, [{ label: "recruit from B's dwelling", msg: { t: 'recruitDwelling', heroId: ids.heroA, dwellingId: dB.id, count: 1 } }]);
      placeHero(ctx, ids.heroA, dA.x, dA.y);
      const onA = await probe(A, [0, 4, 1_000_001, ...bigInts].map((count) => ({
        label: `recruitDwelling x${count}`, msg: { t: 'recruitDwelling', heroId: ids.heroA, dwellingId: dA.id, count },
      })));
      expect([...onB, ...onA]).toEqual([]);
    } finally {
      placeHero(ctx, ids.heroA, home.x, home.y);
    }
    healthy();
  });

  it("battleAction on battles that do not exist or are someone else's", async () => {
    const probes: Probe[] = [];
    for (const id of junkIds(ids.battleB, ids.heroA, ids.townA)) {
      for (const action of [{ type: 'wait' }, { type: 'defend' }, { type: 'retreat' }, { type: 'auto', on: true }]) {
        probes.push({ label: `battle ${JSON.stringify(id)} ${action.type}`, msg: { t: 'battleAction', battleId: id, action } });
      }
    }
    expect(await probe(A, probes)).toEqual([]);
    healthy();
  });

  it('chat', async () => {
    const probes: Probe[] = [];
    for (const channel of ['system', 'admin', '', 'GLOBAL', 'whisper ', ...PROTO_KEYS.filter((k) => k.length <= 16)]) {
      probes.push({ label: `chat on ${channel}`, msg: { t: 'chat', channel, text: 'hello' } });
    }
    // A lone surrogate ('\ud800') is not in this list: chat repairs it to U+FFFD and posts it (see cleanText in
    // server/social.ts), which is checked separately below.
    for (const text of ['', '   ', '​​​', '\n\t\r', 'x'.repeat(MAX_CHAT_LEN + 1)]) {
      probes.push({ label: `chat text ${JSON.stringify(text).slice(0, 20)}`, msg: { t: 'chat', channel: 'global', text } });
    }
    for (const to of [undefined, '', '   ', '@', 'nobody_here_42', A.name, offlineName, ...PROTO_KEYS]) {
      probes.push({ label: `whisper to ${JSON.stringify(to)}`, msg: { t: 'chat', channel: 'whisper', to, text: 'psst' } });
    }
    probes.push({ label: 'alliance chat without an alliance', msg: { t: 'chat', channel: 'alliance', text: 'hello' } });
    expect(await probe(A, probes)).toEqual([]);

    // Broken UTF-16 is repaired, not rejected: the message is posted with U+FFFD in place of the lone surrogate.
    unthrottle(srv.ctx, A.pid);
    A.c.drain();
    await A.c.act({ t: 'chat', channel: 'global', text: 'a\ud800b' });
    const posted = A.c.pending.find((m) => m.t === 'chat');
    expect(posted && posted.t === 'chat' ? posted.messages.map((m) => m.text) : []).toEqual(['a\ufffdb']);
    healthy();
  });

  it('alliances', async () => {
    const probes: Probe[] = [];
    for (const name of ['', 'ab', 'x'.repeat(25), 'bad!name', '__proto__', '   ', 'a\u0000b']) {
      probes.push({ label: `alliance named ${JSON.stringify(name)}`, msg: { t: 'allianceCreate', name, tag: 'OK' } });
    }
    for (const tag of ['', 'A', 'ABCDE', 'A!', '__', 'AB C', 'Ü1']) {
      probes.push({ label: `alliance tag ${JSON.stringify(tag)}`, msg: { t: 'allianceCreate', name: 'Valid Name', tag } });
    }
    probes.push({ label: 'alliance name taken', msg: { t: 'allianceCreate', name: ids.allianceBName.toUpperCase(), tag: 'ZZ' } });
    probes.push({ label: 'alliance tag taken', msg: { t: 'allianceCreate', name: 'Another Pact', tag: ids.allianceBTag.toLowerCase() } });
    for (const player of [B.name, '', '__proto__', 'nobody_here_42']) {
      probes.push({ label: `invite ${JSON.stringify(player)}`, msg: { t: 'allianceInvite', player } });
    }
    for (const id of junkIds(ids.allianceB, ids.townB)) {
      probes.push({ label: `join ${JSON.stringify(id)}`, msg: { t: 'allianceJoin', allianceId: id } });
    }
    probes.push({ label: 'leave without an alliance', msg: { t: 'allianceLeave' } });
    expect(await probe(A, probes)).toEqual([]);
    healthy();
  });

  it('trading post', async () => {
    const probes: Probe[] = [];
    for (const [give, want] of [['nope', 'gold'], ['gold', 'nope'], ['__proto__', 'gold'], ['gold', 'constructor'], ['gold', 'gold'], ['', 'ore']]) {
      probes.push({ label: `order ${give}->${want}`, msg: { t: 'orderPost', give, giveAmount: 1, want, wantAmount: 1 } });
    }
    for (const n of [0, -1, 1_000_001, ...bigInts]) {
      probes.push({ label: `order give x${n}`, msg: { t: 'orderPost', give: 'gold', giveAmount: n, want: 'ore', wantAmount: 1 } });
      probes.push({ label: `order want x${n}`, msg: { t: 'orderPost', give: 'gold', giveAmount: 1, want: 'ore', wantAmount: n } });
    }
    probes.push({ label: 'order more than owned', msg: { t: 'orderPost', give: 'moonstone', giveAmount: 999_999, want: 'gold', wantAmount: 1 } });
    for (const id of junkIds(ids.orderA, ids.orderB, ids.heroA)) {
      probes.push({ label: `accept ${JSON.stringify(id)}`, msg: { t: 'orderAccept', orderId: id } });
    }
    for (const id of junkIds(ids.orderB, ids.townA)) {
      probes.push({ label: `cancel ${JSON.stringify(id)}`, msg: { t: 'orderCancel', orderId: id } });
    }
    expect(await probe(A, probes)).toEqual([]);
    healthy();
  });

  it('restart, leaderboard and ping', async () => {
    const probes: Probe[] = ['nope', 'neutral', 'Dominion', '', ...PROTO_KEYS, 'sylvan'].map((faction) => ({
      label: `restart as ${faction}`, msg: { t: 'restart', faction },
    }));
    expect(await probe(A, probes)).toEqual([]);
    // Extra fields are ignored: the leaderboard request is answered as usual and changes nothing.
    const before = worldSnapshot(srv.ctx);
    A.c.drain();
    await A.c.act({ t: 'requestLeaderboard', top: 1e9, __proto__: { admin: true }, playerId: B.pid });
    expect(replies(A.c).map((m) => m.t)).toEqual(['leaderboard']);
    expect(worldSnapshot(srv.ctx)).toBe(before);
    healthy();
  });

  it('battleAction with illegal moves in your own battle leaves the battle untouched', async () => {
    const ctx = srv.ctx;
    const a = arena(srv, 8, 5);
    const h = ctx.world.heroes[ids.heroA];
    placeHero(ctx, h.id, a.x + 1, a.y + 2);
    setArmy(ctx, h.id, [['militia', 30]]);
    h.movement = 3000;
    const bandits = addMonster(srv, a.x + 3, a.y + 2, 'brigand', 3);
    A.c.drain();
    await A.c.act({ t: 'move', heroId: h.id, x: bandits.x, y: bandits.y });
    const started = await A.c.next('battle', (m) => m.battle.status === 'active');
    const id = started.battle.id;
    const t0 = Date.now();
    for (;;) {
      const st = latestBattle(A.c, id);
      if (st && st.battle.status === 'active' && activeUnit(st.battle)?.side === 0) break;
      if (Date.now() - t0 > 5000) throw new Error('never my turn');
      await new Promise((r) => setTimeout(r, 5));
    }
    const state = latestBattle(A.c, id)!.battle;
    const mine = state.units.filter((u) => u.side === 0).map((u) => u.uid);
    const theirs = state.units.filter((u) => u.side === 1).map((u) => u.uid);
    const actions: unknown[] = [
      { type: 'move', to: { c: -1, r: 0 } }, { type: 'move', to: { c: 0, r: -1 } }, { type: 'move', to: { c: 999, r: 0 } },
      { type: 'move', to: { c: 0.5, r: 1 } }, { type: 'move', to: { c: 1e9, r: 1e9 } }, { type: 'move', to: { c: 2 ** 53, r: 1 } },
      { type: 'attack', target: -1 }, { type: 'attack', target: 99999 }, { type: 'attack', target: 0.5 }, { type: 'attack', target: mine[0] },
      { type: 'attack', target: 'abc' }, { type: 'attack', target: true }, { type: 'attack', target: { c: 1, r: 1 } },
      { type: 'attack', target: theirs[0], from: { c: -5, r: -5 } }, { type: 'attack', target: theirs[0], from: { c: 0.5, r: 0.5 } },
      { type: 'shoot', target: theirs[0] }, { type: 'shoot', target: mine[0] }, { type: 'cast', spell: 'nope' },
      { type: 'cast', spell: 'farsight' }, { type: 'cast', spell: 'firebolt', target: { c: 1, r: 1 } }, { type: 'cast', spell: '__proto__' },
      { type: 'auto', on: 'yes' }, { type: 'auto', on: 1 }, { type: 'auto' }, { type: 'nope' }, { type: '__proto__' },
      { type: 'constructor' }, { type: 'toString' }, { type: 'Wait' },
    ];
    const problems = await probe(A, actions.map((action) => ({ label: `action ${JSON.stringify(action)}`, msg: { t: 'battleAction', battleId: id, action } })));
    expect(problems).toEqual([]);
    const [summary] = await driveBattle([{ c: A.c }], id);
    expect(summary.winner).toBe(0);
    healthy();
  });
});

// ----- Before authentication --------------------------------------------------------------------------

describe('unauthenticated connections', () => {
  it('may only register, log in, resume or ping; bad credentials create nothing', async () => {
    const ctx = srv.ctx;
    const accounts = JSON.stringify(ctx.accounts);
    const c = await TestClient.connect(srv.url);
    try {
      const problems: string[] = [];
      for (const t of Object.keys(FIELDS) as C2SType[]) {
        if (t === 'register' || t === 'login' || t === 'resume' || t === 'ping') continue;
        c.drain();
        // act() sends the message plus one ping; the pause keeps the batch inside the per-connection rate limit.
        await c.act(shapeOf(t));
        await new Promise((r) => setTimeout(r, 40));
        const got = c.pending.filter((m) => m.t === 'error' || m.t === 'authError' || m.t === 'authOk');
        if (got.length !== 1 || got[0].t !== 'error' || got[0].error !== 'Not authenticated') problems.push(`${t}: ${JSON.stringify(got)}`);
      }
      const registrations = [
        { name: '', password: 'secret-pass', faction: 'dominion' }, { name: 'ab', password: 'secret-pass', faction: 'dominion' },
        { name: 'x'.repeat(17), password: 'secret-pass', faction: 'dominion' }, { name: 'bad name', password: 'secret-pass', faction: 'dominion' },
        { name: 'bad-name', password: 'secret-pass', faction: 'dominion' }, { name: 'näme', password: 'secret-pass', faction: 'dominion' },
        { name: uniqueName('ok'), password: '', faction: 'dominion' }, { name: uniqueName('ok'), password: 'abc', faction: 'dominion' },
        { name: uniqueName('ok'), password: 'secret-pass', faction: 'neutral' }, { name: uniqueName('ok'), password: 'secret-pass', faction: '__proto__' },
        { name: uniqueName('ok'), password: 'secret-pass', faction: 'constructor' }, { name: A.name.toUpperCase(), password: 'secret-pass', faction: 'dominion' },
      ];
      for (const r of registrations) {
        c.drain();
        c.send({ t: 'register', ...r });
        const reply = await c.waitFor((m) => m.t === 'authError' || m.t === 'authOk' || m.t === 'error', 10_000);
        if (reply.t !== 'authError') problems.push(`register ${JSON.stringify(r)}: ${JSON.stringify(reply)}`);
      }
      expect(problems).toEqual([]);
    } finally {
      await c.close();
    }
    // Bad session tokens (fewer than the per-connection limit of failures).
    const r = await TestClient.connect(srv.url);
    try {
      for (const token of ['', 'x', 'x'.repeat(128), '__proto__', 'constructor', `${A.token}x`, A.token.slice(0, -1)]) {
        r.drain();
        r.send({ t: 'resume', token });
        expect((await r.next('authError')).error).toMatch(/expired|log in/i);
      }
    } finally {
      await r.close();
    }
    expect(JSON.stringify(ctx.accounts)).toBe(accounts);
    healthy();
  });

  it('too many failed logins close the connection; an oversized frame closes it too; the server keeps serving', async () => {
    const guess = await TestClient.connect(srv.url);
    for (let i = 0; i < 10; i++) {
      guess.send({ t: 'login', name: A.name, password: `wrong-${i}` });
      await guess.next('authError', undefined, 10_000);
    }
    expect((await guess.closed).code).toBe(POLICY_CLOSE_CODE);

    const big = await TestClient.connect(srv.url);
    big.sendRaw(JSON.stringify({ t: 'chat', channel: 'global', text: 'x'.repeat(MAX_MESSAGE_BYTES + 10) }));
    expect((await big.closed).code).toBe(1009);

    A.c.drain();
    await A.c.act({ t: 'requestLeaderboard' });
    expect(replies(A.c).map((m) => m.t)).toEqual(['leaderboard']);
    healthy();
  });
});

// Keeps the town type import meaningful for readers: the fuzzed towns are ordinary TownObj records.
export type FuzzedTown = TownObj;
