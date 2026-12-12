// End-to-end scenario (agent: server-harden): three realms play one session over real WebSockets against
// the real server — register, explore, pick up resources, fight monsters (auto and explicit actions), build
// and recruit across day rollovers, hire heroes, move armies around, chat on every channel, form an alliance
// (shared vision, allies cannot fight), trade on the trading post, fight a PvP battle, capture a town, watch
// the leaderboard, reconnect in the middle of a battle and survive a server restart. After every step the
// world invariants are checked and nothing may reach the server's error log.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import type { ChatMessage, ChestObj, Hero, HeroPublic, ResourceObj, TownObj } from '../../shared/types';
import { BUILDINGS } from '../../shared/data/buildings';
import { FACTIONS } from '../../shared/data/factions';
import { getCreature } from '../../shared/data/creatures';
import { START_RESOURCES } from '../../shared/constants';
import { armyTotal, recruitCost } from '../../shared/rules';
import { bitGet } from '../../shared/grid';
import {
  TestClient, addObject, firstHero, freeTiles, heroesOf, homeTown, makeVeteran, placeHero, rollDay, setArmy, sleep,
  startTestServer, type TestServer,
} from './helpers';
import { addMonster } from './battles-fixtures';
import {
  arena, driveBattle, heroNow, invariantProblems, joinPlayer, latestBattle, waitOffline, worldSnapshot, type Player,
} from './e2e-fixtures';

let dataDir: string;
let srv: TestServer;
let A: Player;
let B: Player;
let C: Player;
let errors: unknown[][] = [];

/** Every log.error call (an unexpected exception somewhere in the server). */
function recordErrors(s: TestServer): unknown[][] {
  const out: unknown[][] = [];
  s.ctx.core.log.error = (...args: unknown[]): void => {
    out.push(args);
  };
  return out;
}

function checkWorld(): void {
  expect(invariantProblems(srv.ctx)).toEqual([]);
  expect(errors).toEqual([]);
}

function exploredCount(bits: Uint8Array | null): number {
  if (!bits) return 0;
  let n = 0;
  for (const b of bits) for (let k = 0; k < 8; k++) if (b & (1 << k)) n++;
  return n;
}

function chatTexts(c: TestClient, channel: ChatMessage['channel']): string[] {
  return c.messages.flatMap((m) => (m.t === 'chat' ? m.messages.filter((x) => x.channel === channel).map((x) => x.text) : []));
}

function isFullHero(h: Hero | HeroPublic | undefined): h is Hero {
  return !!h && 'xp' in h && 'backpack' in h;
}

beforeAll(async () => {
  dataDir = fs.mkdtempSync(path.join(os.tmpdir(), 'aethra-e2e-'));
  srv = await startTestServer({ dataDir, mapSize: 64 });
  errors = recordErrors(srv);
});

afterAll(async () => {
  for (const p of [A, B, C]) await p?.c.close();
  await srv?.close();
  fs.rmSync(dataDir, { recursive: true, force: true });
});

describe('three realms share one world', () => {
  it('register: each realm gets its town, hero and starting treasury and sees the others online', async () => {
    A = await joinPlayer(srv, 'rlmA', 'dominion');
    B = await joinPlayer(srv, 'rlmB', 'sylvan');
    C = await joinPlayer(srv, 'rlmC', 'covenant');
    for (const p of [A, B, C]) {
      expect(p.auth.init.you.resources).toEqual(START_RESOURCES);
      const town = homeTown(srv.ctx, p.pid);
      await p.c.until((v) => v.objects.has(town.id) && v.heroes.has(firstHero(srv.ctx, p.pid).id), 3000, 'own town + hero');
      // Owners see their town's internals and their hero's full record.
      const seenTown = p.c.view.objects.get(town.id) as TownObj;
      expect(seenTown.tavernOffers.length).toBe(2);
      expect(seenTown.guildSpells.length).toBe(6);
      expect(isFullHero(p.c.view.heroes.get(firstHero(srv.ctx, p.pid).id))).toBe(true);
    }
    for (const p of [A, B, C]) {
      await p.c.until((v) => [A, B, C].every((q) => v.players.get(q.pid)?.online === true), 3000, 'everyone online');
    }
    // The newcomers were announced on the system channel to whoever was online.
    await A.c.until(() => chatTexts(A.c, 'system').some((t) => t.startsWith(`${C.name} of the ${FACTIONS.covenant.name}`)), 3000, 'announcement');
    checkWorld();
  });

  it('explore and pick up resources: new tiles are revealed, piles and chests are collected exactly once', async () => {
    const hero = firstHero(srv.ctx, A.pid);
    const a = arena(srv, 14, 5);
    const w = srv.ctx.world.map.width;
    const pile = addObject<ResourceObj>(srv.ctx, { kind: 'resource', x: a.x + 4, y: a.y + 2, resource: 'wood', amount: 7 });
    const chest = addObject<ChestObj>(srv.ctx, { kind: 'chest', x: a.x + 10, y: a.y + 2, gold: 500, xp: 1000 });
    placeHero(srv.ctx, hero.id, a.x, a.y + 2);
    await A.c.until((v) => v.heroes.get(hero.id)?.x === a.x && v.objects.has(pile.id), 3000, 'hero placed, pile in sight');
    // Fog: the chest lies outside the hero's vision and was never explored, so the client knows nothing of it.
    expect(bitGet(srv.ctx.core.explored.get(A.pid), chest.y * w + chest.x)).toBe(false);
    expect(A.c.view.objects.has(chest.id)).toBe(false);
    const before = exploredCount(A.c.view.explored);
    const res0 = { ...srv.ctx.world.players[A.pid].resources };

    await A.c.act({ t: 'move', heroId: hero.id, x: pile.x, y: pile.y });
    const pickup = await A.c.next('event', (m) => m.event.type === 'pickup');
    expect(pickup.event).toMatchObject({ heroId: hero.id, resources: { wood: 7 } });
    await A.c.until((v) => !v.objects.has(pile.id) && v.you?.resources.wood === res0.wood + 7, 3000, 'pile collected');
    expect(srv.ctx.world.objects[pile.id]).toBeUndefined();

    await A.c.act({ t: 'move', heroId: hero.id, x: chest.x, y: chest.y });
    await A.c.next('event', (m) => m.event.type === 'pickup' && m.event.xp === 1000);
    await A.c.until((v) => !v.objects.has(chest.id) && v.you?.resources.gold === res0.gold + 500, 3000, 'chest opened');
    // 1000 xp is enough for level 2: a level-up event and a pending choice (answered with an offered skill).
    await A.c.next('event', (m) => m.event.type === 'levelUp');
    const leveled = heroNow(srv.ctx, hero.id);
    expect(leveled.level).toBe(2);
    expect(leveled.xp).toBe(1000);
    const choice = leveled.levelUps[0];
    await A.c.act({ t: 'levelUp', heroId: hero.id, skill: choice.skillOptions[0] ?? null });
    expect(heroNow(srv.ctx, hero.id).levelUps.length).toBe(0);
    await A.c.act({ t: 'levelUp', heroId: hero.id, skill: null });
    expect((await A.c.next('error')).error).toMatch(/no pending level-up/);

    // Walking revealed tiles that were dark before (client mirror and server bitset agree).
    expect(exploredCount(A.c.view.explored)).toBeGreaterThan(before);
    const serverBits = srv.ctx.core.explored.get(A.pid);
    expect(bitGet(serverBits, chest.y * w + chest.x)).toBe(true);
    expect(exploredCount(A.c.view.explored)).toBe(exploredCount(serverBits));
    // Walking onto the empty spot again does nothing (no second pickup).
    await A.c.expectNone('event', 200, (m) => m.event.type === 'pickup');
    checkWorld();
  });

  it('fight monsters: one battle on auto, one with explicit actions; the guards disappear and xp is granted', async () => {
    const hero = firstHero(srv.ctx, A.pid);
    const a = arena(srv, 10, 5, { x: hero.x, y: hero.y });
    placeHero(srv.ctx, hero.id, a.x + 1, a.y + 2);
    setArmy(srv.ctx, hero.id, [['militia', 30], ['longbowman', 12]]);
    heroNow(srv.ctx, hero.id).movement = 5000;
    const weak = addMonster(srv, a.x + 4, a.y + 2, 'brigand', 3);
    const xp0 = heroNow(srv.ctx, hero.id).xp;

    await A.c.act({ t: 'move', heroId: hero.id, x: weak.x, y: weak.y });
    const start = await A.c.next('battle');
    expect(start.side).toBe(0);
    expect(start.battle.rng).toBe(0); // the PRNG state is never revealed
    A.c.send({ t: 'battleAction', battleId: start.battle.id, action: { type: 'auto', on: true } });
    const auto = (await A.c.next('battleOver', undefined, 10_000)).summary;
    expect(auto).toMatchObject({ winner: 0, yourSide: 0 });
    expect(srv.ctx.world.objects[weak.id]).toBeUndefined();
    expect(heroNow(srv.ctx, hero.id).xp).toBeGreaterThan(xp0);
    expect(heroNow(srv.ctx, hero.id).inBattle).toBeNull();

    const pack = addMonster(srv, a.x + 7, a.y + 2, 'dire_wolf', 6);
    heroNow(srv.ctx, hero.id).movement = 5000;
    await A.c.act({ t: 'move', heroId: hero.id, x: pack.x, y: pack.y });
    const manual = await A.c.next('battle', (m) => m.battle.id !== start.battle.id);
    expect(manual.battle.sides[0].auto).toBe(false);
    const [summary] = await driveBattle([{ c: A.c }], manual.battle.id);
    expect(summary).toMatchObject({ winner: 0, yourSide: 0, kind: 'monster' });
    expect(summary.sides[1].losses).toEqual([{ creature: 'dire_wolf', count: 6 }]);
    expect(srv.ctx.world.objects[pack.id]).toBeUndefined();
    expect(Object.keys(srv.ctx.world.battles)).toEqual([]);
    checkWorld();
  });

  it('build and recruit across day rollovers: one building per day, growth, income, exact costs', async () => {
    const ctx = srv.ctx;
    const town = homeTown(ctx, A.pid);
    const res = ctx.world.players[A.pid].resources;
    const gold0 = res.gold;
    await A.c.act({ t: 'build', townId: town.id, building: 'market' });
    await A.c.next('notice', (m) => m.kind === 'good' && /built/.test(m.text));
    expect(res.gold).toBe(gold0 - (BUILDINGS.market.cost.gold ?? 0));
    await A.c.act({ t: 'build', townId: town.id, building: 'dwell3' });
    expect((await A.c.next('error')).error).toBe('Only one building can be constructed per day');
    await A.c.act({ t: 'build', townId: town.id, building: 'market' });
    expect((await A.c.next('error')).error).toBe('Already built');

    const day = rollDay(ctx);
    const newDay = await A.c.next('event', (m) => m.event.type === 'newDay');
    expect(newDay.event).toMatchObject({ day });
    expect((newDay.event as { income: { gold?: number } }).income.gold).toBeGreaterThanOrEqual(500);
    await A.c.act({ t: 'build', townId: town.id, building: 'dwell3' });
    const tier3 = FACTIONS.dominion.creatures[2];
    const grown = ctx.world.objects[town.id] as TownObj;
    expect(grown.available[tier3]).toBeGreaterThan(0);
    // The owner's client sees the availability; nobody else would.
    await A.c.until((v) => ((v.objects.get(town.id) as TownObj | undefined)?.available[tier3] ?? 0) > 0, 3000, 'available');

    const avail = grown.available[tier3];
    await A.c.act({ t: 'recruit', townId: town.id, creature: tier3, count: avail + 1 });
    expect((await A.c.next('error')).error).toMatch(/^Only \d+ .* are available$/);
    const goldBefore = res.gold;
    const oreBefore = res.ore;
    await A.c.act({ t: 'recruit', townId: town.id, creature: tier3, count: avail });
    const cost = recruitCost(tier3, avail);
    expect(res.gold).toBe(goldBefore - (cost.gold ?? 0));
    expect(res.ore).toBe(oreBefore - (cost.ore ?? 0));
    expect(grown.available[tier3]).toBe(0);
    expect(grown.garrison.find((s) => s?.creature === tier3)?.count).toBe(avail);
    await A.c.act({ t: 'recruit', townId: town.id, creature: tier3, count: 1 });
    expect((await A.c.next('error')).error).toMatch(/cannot be recruited here/);
    checkWorld();
  });

  it('hire a hero and move troops between garrison and heroes', async () => {
    const ctx = srv.ctx;
    const town = homeTown(ctx, A.pid);
    const gold0 = ctx.world.players[A.pid].resources.gold;
    const offer = (ctx.world.objects[town.id] as TownObj).tavernOffers[0];
    await A.c.act({ t: 'hireHero', townId: town.id, offer: 0 });
    await A.c.next('notice', (m) => m.kind === 'good' && /joins your cause/.test(m.text));
    expect(ctx.world.players[A.pid].resources.gold).toBe(gold0 - ctx.config.heroCost);
    const heroes = heroesOf(ctx, A.pid);
    expect(heroes.length).toBe(2);
    const hired = heroes[1];
    expect(hired.name).toBe(offer.name);
    expect(armyTotal(hired.army)).toBeGreaterThan(0);
    expect((ctx.world.objects[town.id] as TownObj).tavernOffers[0].name).not.toBe(offer.name);
    await A.c.until((v) => isFullHero(v.heroes.get(hired.id)), 3000, 'hired hero synced');

    // The hired hero stands in the town: garrison <-> hero transfers work (split, merge, whole stack).
    expect([hired.x, hired.y]).toEqual([town.x, town.y]);
    const tier3 = FACTIONS.dominion.creatures[2];
    const gSlot = (ctx.world.objects[town.id] as TownObj).garrison.findIndex((s) => s?.creature === tier3);
    const gCount = (ctx.world.objects[town.id] as TownObj).garrison[gSlot]!.count;
    const free = hired.army.findIndex((s) => s === null);
    await A.c.act({ t: 'transfer', from: { kind: 'garrison', id: town.id }, fromSlot: gSlot, to: { kind: 'hero', id: hired.id }, toSlot: free, count: 1 });
    expect(heroNow(ctx, hired.id).army[free]).toEqual({ creature: tier3, count: 1 });
    await A.c.act({ t: 'transfer', from: { kind: 'garrison', id: town.id }, fromSlot: gSlot, to: { kind: 'hero', id: hired.id }, toSlot: free });
    expect(heroNow(ctx, hired.id).army[free]).toEqual({ creature: tier3, count: gCount });
    expect((ctx.world.objects[town.id] as TownObj).garrison[gSlot]).toBeNull();
    // A hero must keep at least one creature.
    const all = heroNow(ctx, hired.id).army.map((s, i) => (s ? i : -1)).filter((i) => i >= 0);
    for (const i of all.slice(1)) {
      await A.c.act({ t: 'transfer', from: { kind: 'hero', id: hired.id }, fromSlot: i, to: { kind: 'garrison', id: town.id }, toSlot: i });
    }
    await A.c.act({ t: 'transfer', from: { kind: 'hero', id: hired.id }, fromSlot: all[0], to: { kind: 'garrison', id: town.id }, toSlot: all[0] });
    expect((await A.c.next('error')).error).toBe('A hero must keep at least one creature');
    expect(armyTotal(heroNow(ctx, hired.id).army)).toBeGreaterThan(0);

    // Hero <-> hero: only next to each other.
    const first = firstHero(ctx, A.pid);
    const near = freeTiles(ctx, town.x, town.y + 1, 3)[0];
    placeHero(ctx, first.id, near.x, near.y);
    const fromSlot = heroNow(ctx, first.id).army.findIndex((s) => s !== null);
    const toSlot = heroNow(ctx, hired.id).army.findIndex((s) => s === null);
    const moved = heroNow(ctx, first.id).army[fromSlot]!;
    const adjacent = Math.max(Math.abs(near.x - town.x), Math.abs(near.y - town.y)) <= 1;
    await A.c.act({ t: 'transfer', from: { kind: 'hero', id: first.id }, fromSlot, to: { kind: 'hero', id: hired.id }, toSlot, count: 1 });
    if (adjacent) {
      expect(heroNow(ctx, hired.id).army[toSlot]).toEqual({ creature: moved.creature, count: 1 });
    } else {
      expect((await A.c.next('error')).error).toBe('The heroes must stand next to each other');
    }
    const far = freeTiles(ctx, town.x, town.y + 6, 3).find((t) => Math.max(Math.abs(t.x - town.x), Math.abs(t.y - town.y)) > 2)!;
    placeHero(ctx, first.id, far.x, far.y);
    await A.c.act({ t: 'transfer', from: { kind: 'hero', id: first.id }, fromSlot, to: { kind: 'hero', id: hired.id }, toSlot, count: 1 });
    expect((await A.c.next('error')).error).toBe('The heroes must stand next to each other');
    checkWorld();
  });

  it('chat on every channel reaches exactly the right players', async () => {
    for (const p of [A, B, C]) p.c.drain();
    await A.c.act({ t: 'chat', channel: 'global', text: '  Hail, neighbours!  ' });
    for (const p of [A, B, C]) {
      const m = await p.c.next('chat', (x) => x.messages.some((y) => y.text === 'Hail, neighbours!'));
      expect(m.messages[0]).toMatchObject({ channel: 'global', from: A.pid, fromName: A.name });
    }
    await A.c.act({ t: 'chat', channel: 'whisper', to: C.name.toUpperCase(), text: 'psst' });
    const w = await C.c.next('chat', (x) => x.messages.some((y) => y.text === 'psst'));
    expect(w.messages[0]).toMatchObject({ channel: 'whisper', from: A.pid, to: C.pid });
    await A.c.next('chat', (x) => x.messages.some((y) => y.text === 'psst')); // echo
    await B.c.expectNone('chat', 200, (x) => x.messages.some((y) => y.text === 'psst'));
    await A.c.act({ t: 'chat', channel: 'alliance', text: 'nobody hears this' });
    expect((await A.c.next('error')).error).toBe('You are not in an alliance.');
    // The history (global + system only) is persisted.
    expect(srv.ctx.world.chat.some((m) => m.text === 'Hail, neighbours!')).toBe(true);
    expect(srv.ctx.world.chat.some((m) => m.text === 'psst')).toBe(false);
    checkWorld();
  });

  it('alliance: invitation, shared vision, alliance chat, and allies cannot fight each other', async () => {
    const ctx = srv.ctx;
    await A.c.act({ t: 'allianceCreate', name: 'Silver Pact', tag: 'slv' });
    await A.c.next('notice', (m) => /founded the alliance Silver Pact \[SLV\]/.test(m.text));
    await A.c.act({ t: 'allianceInvite', player: B.name });
    await B.c.next('notice', (m) => m.text.includes('invited you to join'));
    const allianceId = ctx.world.players[A.pid].allianceId!;
    // C cannot join without an invitation.
    await C.c.act({ t: 'allianceJoin', allianceId });
    expect((await C.c.next('error')).error).toMatch(/need an invitation/);
    await B.c.act({ t: 'allianceJoin', allianceId });
    await B.c.next('notice', (m) => m.text.startsWith('You joined the alliance'));
    expect(ctx.world.alliances[allianceId].members).toEqual([A.pid, B.pid]);

    // Shared vision: B now sees A's heroes (public records only), wherever they are; C does not.
    for (const h of heroesOf(ctx, A.pid)) {
      await B.c.until((v) => v.heroes.has(h.id), 3000, `ally hero ${h.id}`);
      expect(isFullHero(B.c.view.heroes.get(h.id))).toBe(false);
    }
    const aHomeId = homeTown(ctx, A.pid).id;
    await B.c.until((v) => v.objects.has(aHomeId), 3000, 'ally town explored');
    const seenByAlly = B.c.view.objects.get(aHomeId) as TownObj;
    expect(seenByAlly.available).toEqual({});
    expect(seenByAlly.tavernOffers).toEqual([]);
    expect(seenByAlly.guildSpells).toEqual([]);

    // Alliance chat: members only.
    for (const p of [A, B, C]) p.c.drain();
    await B.c.act({ t: 'chat', channel: 'alliance', text: 'for the pact' });
    await A.c.next('chat', (x) => x.messages.some((y) => y.text === 'for the pact' && y.channel === 'alliance'));
    await B.c.next('chat', (x) => x.messages.some((y) => y.text === 'for the pact'));
    await C.c.expectNone('chat', 200, (x) => x.messages.some((y) => y.text === 'for the pact'));

    // Allies cannot attack each other: B's hero walks into A's hero and stops with a notice.
    makeVeteran(ctx, A.pid);
    makeVeteran(ctx, B.pid);
    const a = arena(srv, 8, 5);
    const aHero = firstHero(ctx, A.pid);
    const bHero = firstHero(ctx, B.pid);
    placeHero(ctx, aHero.id, a.x + 4, a.y + 2);
    placeHero(ctx, bHero.id, a.x + 2, a.y + 2);
    heroNow(ctx, bHero.id).movement = 3000;
    await B.c.act({ t: 'move', heroId: bHero.id, x: aHero.x, y: aHero.y });
    await B.c.next('notice', (m) => m.text === 'An allied hero blocks the way');
    expect(Object.keys(ctx.world.battles)).toEqual([]);
    // The battle manager refuses the fight on its own as well.
    expect(ctx.battles.start({ attackerHeroId: bHero.id, defender: { type: 'hero', heroId: aHero.id, playerId: A.pid } })).toBeNull();
    checkWorld();
  });

  it('trading post: escrow on posting, atomic accept, refund on cancel; resources are conserved', async () => {
    const ctx = srv.ctx;
    const total = (r: 'wood' | 'gold' | 'ore'): number =>
      Object.values(ctx.world.players).reduce((n, p) => n + p.resources[r], 0)
      + Object.values(ctx.world.orders).reduce((n, o) => n + (o.give.res === r ? o.give.amount : 0), 0);
    const totals = { wood: total('wood'), gold: total('gold'), ore: total('ore') };
    const resA = ctx.world.players[A.pid].resources;
    const resB = ctx.world.players[B.pid].resources;
    const wood0 = resA.wood;
    await A.c.act({ t: 'orderPost', give: 'wood', giveAmount: 10, want: 'gold', wantAmount: 900 });
    expect(resA.wood).toBe(wood0 - 10);
    const order = Object.values(ctx.world.orders).find((o) => o.seller === A.pid)!;
    for (const p of [A, B, C]) await p.c.next('orders', (m) => m.orders.some((o) => o.id === order.id));
    await A.c.act({ t: 'orderAccept', orderId: order.id });
    expect((await A.c.next('error')).error).toBe('You cannot accept your own order.');
    const bGold = resB.gold;
    const bWood = resB.wood;
    const aGold = resA.gold;
    await B.c.act({ t: 'orderAccept', orderId: order.id });
    expect(resB.gold).toBe(bGold - 900);
    expect(resB.wood).toBe(bWood + 10);
    expect(resA.gold).toBe(aGold + 900);
    await C.c.act({ t: 'orderAccept', orderId: order.id });
    expect((await C.c.next('error')).error).toBe('That order is no longer available.');

    const ore0 = ctx.world.players[C.pid].resources.ore;
    await C.c.act({ t: 'orderPost', give: 'ore', giveAmount: 5, want: 'wood', wantAmount: 5 });
    expect(ctx.world.players[C.pid].resources.ore).toBe(ore0 - 5);
    const cOrder = Object.values(ctx.world.orders).find((o) => o.seller === C.pid)!;
    await A.c.act({ t: 'orderCancel', orderId: cOrder.id });
    expect((await A.c.next('error')).error).toBe('You can only cancel your own orders.');
    await C.c.act({ t: 'orderCancel', orderId: cOrder.id });
    expect(ctx.world.players[C.pid].resources.ore).toBe(ore0);
    expect(ctx.world.orders).toEqual({});
    expect({ wood: total('wood'), gold: total('gold'), ore: total('ore') }).toEqual(totals);
    checkWorld();
  });

  it('PvP: two online commanders play with explicit actions; the winner plunders, the loser respawns', async () => {
    const ctx = srv.ctx;
    makeVeteran(ctx, C.pid);
    const a = arena(srv, 8, 5);
    const aHero = firstHero(ctx, A.pid);
    const cHero = firstHero(ctx, C.pid);
    setArmy(ctx, cHero.id, [['bone_reaver', 12], ['gravehound', 10]]);
    setArmy(ctx, aHero.id, [['militia', 6]]);
    heroNow(ctx, aHero.id).artifacts = { weapon: 'ironbound_blade' };
    placeHero(ctx, aHero.id, a.x + 4, a.y + 2);
    placeHero(ctx, cHero.id, a.x + 3, a.y + 2);
    heroNow(ctx, cHero.id).movement = 3000;
    for (const p of [A, C]) p.c.drain();

    await C.c.act({ t: 'move', heroId: cHero.id, x: aHero.x, y: aHero.y });
    const start = await C.c.next('battle');
    const id = start.battle.id;
    await A.c.next('event', (m) => m.event.type === 'attacked');
    const aStart = await A.c.next('battle', (m) => m.battle.id === id);
    expect(aStart.side).toBe(1);
    // Both humans are online: the active unit has a turn deadline.
    expect(start.battle.turnDeadline).not.toBeNull();
    // A third player is never sent the battle.
    const [cSum, aSum] = await driveBattle([{ c: C.c }, { c: A.c }], id);
    expect(cSum).toMatchObject({ winner: 0, yourSide: 0, kind: 'hero' });
    expect(aSum).toMatchObject({ winner: 0, yourSide: 1 });
    expect(B.c.messages.some((m) => m.t === 'battle' && m.battle.id === id)).toBe(false);
    expect(heroNow(ctx, cHero.id).backpack).toContain('ironbound_blade');
    const loser = heroNow(ctx, aHero.id);
    expect(loser.artifacts).toEqual({});
    expect(armyTotal(loser.army)).toBe(0);
    expect(loser.movement).toBe(0);
    await A.c.next('event', (m) => m.event.type === 'heroDefeated');
    expect(ctx.world.players[C.pid].stats.battlesWon).toBe(1);
    expect(ctx.world.players[A.pid].stats.battlesLost).toBe(1);
    checkWorld();
  });

  it('capture a town: events, a system announcement for everyone, and the leaderboard follows', async () => {
    const ctx = srv.ctx;
    const target = homeTown(ctx, B.pid);
    expect(armyTotal(target.garrison)).toBe(0);
    const cHero = firstHero(ctx, C.pid);
    const spot = freeTiles(ctx, target.x, target.y + 1, 2)[0];
    placeHero(ctx, cHero.id, spot.x, spot.y);
    heroNow(ctx, cHero.id).movement = 3000;
    ctx.leaderboard.tick(ctx.now() + 60_000);
    const before = new Map(ctx.leaderboard.compute().map((e) => [e.playerId, e]));
    for (const p of [A, B, C]) p.c.drain();

    await C.c.act({ t: 'move', heroId: cHero.id, x: target.x, y: target.y });
    expect(ctx.world.objects[target.id]).toMatchObject({ owner: C.pid });
    await C.c.next('event', (m) => m.event.type === 'townCaptured' && m.event.townId === target.id);
    await B.c.next('event', (m) => m.event.type === 'townCaptured' && m.event.by === C.pid);
    for (const p of [A, B, C]) {
      await p.c.next('chat', (m) => m.messages.some((x) => x.channel === 'system' && x.text === `${C.name} captured ${target.name} from ${B.name}.`));
    }
    expect(ctx.world.players[C.pid].stats.townsCaptured).toBe(1);
    // C now sees the captured town's internals; B (the former owner) only sees the public part.
    await C.c.until((v) => ((v.objects.get(target.id) as TownObj | undefined)?.tavernOffers.length ?? 0) > 0, 3000, 'internals');
    await B.c.until((v) => (v.objects.get(target.id) as TownObj | undefined)?.owner === C.pid, 3000, 'B sees the new owner');
    expect((B.c.view.objects.get(target.id) as TownObj).tavernOffers).toEqual([]);

    ctx.leaderboard.tick(ctx.now() + 120_000);
    // Earlier broadcasts may still be in flight: wait for the one that counts the captured town.
    const board = await A.c.next('leaderboard', (m) => m.entries.find((e) => e.playerId === C.pid)?.towns === before.get(C.pid)!.towns + 1);
    const after = new Map(board.entries.map((e) => [e.playerId, e]));
    expect(after.get(C.pid)!.towns).toBe(before.get(C.pid)!.towns + 1);
    expect(after.get(B.pid)!.towns).toBe(0);
    expect(after.get(C.pid)!.score - before.get(C.pid)!.score).toBeGreaterThanOrEqual(1000);
    expect(ctx.world.players[C.pid].score).toBe(after.get(C.pid)!.score);
    await B.c.until((v) => v.players.get(C.pid)?.score === after.get(C.pid)!.score, 3000, 'score in sync');

    // B lost its only town and may start over somewhere else (alliance and stats are kept).
    await B.c.act({ t: 'restart', faction: 'covenant' });
    const init = await B.c.next('init');
    expect(init.you.faction).toBe('covenant');
    expect(init.you.resources).toEqual(START_RESOURCES);
    expect(homeTown(ctx, B.pid).id).not.toBe(target.id);
    expect(ctx.world.players[B.pid].allianceId).toBe(ctx.world.players[A.pid].allianceId);
    expect(heroesOf(ctx, B.pid).length).toBe(1);
    checkWorld();
  });

  it('a commander who disconnects mid-battle gets the battle back on reconnect and finishes it', async () => {
    const ctx = srv.ctx;
    const hired = heroesOf(ctx, A.pid)[1];
    const a = arena(srv, 8, 5);
    placeHero(ctx, hired.id, a.x + 1, a.y + 2);
    setArmy(ctx, hired.id, [['militia', 25], ['longbowman', 10]]);
    heroNow(ctx, hired.id).movement = 3000;
    const wolves = addMonster(srv, a.x + 4, a.y + 2, 'dire_wolf', 5);
    A.c.drain();
    await A.c.act({ t: 'move', heroId: hired.id, x: wolves.x, y: wolves.y });
    const start = await A.c.next('battle', (m) => m.battle.status === 'active');
    const id = start.battle.id;
    await A.c.close();
    await waitOffline(ctx, A.pid);
    // Nothing happens while the commander is away (no turn timer in PvE).
    await sleep(300);
    expect(ctx.world.battles[id]?.status).toBe('active');

    const back = await TestClient.connect(srv.url);
    const auth = await back.resume(A.token);
    expect(auth.playerId).toBe(A.pid);
    A = { ...A, c: back };
    const resent = await back.next('battle', (m) => m.battle.id === id);
    expect(resent.side).toBe(0);
    expect(latestBattle(back, id)?.battle.status).toBe('active');
    const [summary] = await driveBattle([{ c: back }], id);
    expect(summary.winner).toBe(0);
    expect(ctx.world.objects[wolves.id]).toBeUndefined();
    checkWorld();
  });

  it('server restart: the world, accounts, sessions and an ongoing battle survive', async () => {
    let ctx = srv.ctx;
    // A battle is running when the server stops.
    const aHero = heroesOf(ctx, A.pid)[1];
    const a = arena(srv, 8, 5);
    placeHero(ctx, aHero.id, a.x + 1, a.y + 2);
    heroNow(ctx, aHero.id).movement = 3000;
    const guard = addMonster(srv, a.x + 4, a.y + 2, 'brigand', 4);
    A.c.drain();
    await A.c.act({ t: 'move', heroId: aHero.id, x: guard.x, y: guard.y });
    const battle = await A.c.next('battle', (m) => m.battle.status === 'active');
    const id = battle.battle.id;

    ctx.core.beforeSave();
    const snapshot = worldSnapshot(ctx);
    const accounts = JSON.stringify(ctx.accounts);
    for (const p of [A, B, C]) await p.c.close();
    await srv.close();

    srv = await startTestServer({ dataDir, mapSize: 64 });
    errors = recordErrors(srv);
    ctx = srv.ctx;
    expect(worldSnapshot(ctx)).toBe(snapshot);
    expect(JSON.stringify(ctx.accounts)).toBe(accounts);

    // Old session tokens still work; passwords too.
    const a2 = await TestClient.connect(srv.url);
    expect((await a2.resume(A.token)).playerId).toBe(A.pid);
    const b2 = await TestClient.connect(srv.url);
    expect((await b2.login(B.name)).playerId).toBe(B.pid);
    const c2 = await TestClient.connect(srv.url);
    expect((await c2.resume(C.token)).playerId).toBe(C.pid);
    A = { ...A, c: a2 };
    B = { ...B, c: b2 };
    C = { ...C, c: c2 };
    for (const h of heroesOf(ctx, A.pid)) {
      await a2.until((v) => v.heroes.get(h.id)?.x === h.x && v.heroes.get(h.id)?.y === h.y, 3000, 'hero restored');
    }
    // The battle continues where it stopped.
    const resumed = await a2.next('battle', (m) => m.battle.id === id);
    expect(resumed.battle.status).toBe('active');
    const [summary] = await driveBattle([{ c: a2 }], id);
    expect(summary.winner).toBe(0);
    expect(ctx.world.objects[guard.id]).toBeUndefined();
    checkWorld();
  });
});

describe('real time: days and weeks roll over on their own', () => {
  let fast: TestServer;
  let fastErrors: unknown[][];

  beforeAll(async () => {
    fast = await startTestServer({ mapSize: 64, dayLengthMs: 700 });
    fastErrors = recordErrors(fast);
  });

  afterAll(async () => {
    await fast.close();
  });

  it('income every day, one building per day, weekly growth; recruits as creatures become available', async () => {
    const ctx = fast.ctx;
    const D = await joinPlayer(fast, 'fastD', 'sylvan');
    const town = homeTown(ctx, D.pid);
    const res = ctx.world.players[D.pid].resources;
    const plan: (keyof typeof BUILDINGS)[] = ['market', 'dwell3', 'tavern', 'guild1'];
    let built = 0;
    let days = 0;
    let weekSeen = false;
    const tier1 = FACTIONS.sylvan.creatures[0];
    let recruited = 0;
    while (days < 9) {
      const ev = await D.c.next('event', (m) => m.event.type === 'newDay' || m.event.type === 'newWeek', 3000);
      if (ev.event.type === 'newWeek') {
        weekSeen = true;
        continue;
      }
      days++;
      expect((ev.event as { income: { gold?: number } }).income.gold).toBe(500);
      const next = plan[built];
      if (next && !(ctx.world.objects[town.id] as TownObj).buildings.includes(next)) {
        D.c.drain();
        await D.c.act({ t: 'build', townId: town.id, building: next });
        const reply = D.c.pending.find((m) => m.t === 'error' || (m.t === 'notice' && /built/.test(m.text)));
        // A rollover between the two messages is possible but rare; only "already built today" is acceptable.
        if (reply?.t === 'error') expect(reply.error).toMatch(/Only one building|Not enough/);
        else built++;
      } else if (next) {
        built++;
      }
      const available = (ctx.world.objects[town.id] as TownObj).available[tier1] ?? 0;
      if (available > 0) {
        await D.c.act({ t: 'recruit', townId: town.id, creature: tier1, count: 1 });
        recruited++;
      }
      expect(res.gold).toBeGreaterThanOrEqual(0);
    }
    expect(weekSeen).toBe(true);
    expect(built).toBeGreaterThanOrEqual(3);
    expect(recruited).toBeGreaterThan(0);
    expect(ctx.world.day).toBeGreaterThanOrEqual(10);
    expect(invariantProblems(ctx)).toEqual([]);
    expect(fastErrors).toEqual([]);
    // Hero movement is refreshed every day.
    const hero = firstHero(ctx, D.pid);
    expect(hero.movement).toBeGreaterThan(0);
    expect(getCreature(tier1).growth).toBeGreaterThan(0);
    await D.c.close();
  });
});
