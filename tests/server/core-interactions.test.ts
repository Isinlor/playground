// Server core: object interactions (SPEC 2.3 table) and map dwellings (SPEC 2.7 recruitDwelling).
import { afterAll, beforeAll, beforeEach, describe, expect, it } from 'vitest';
import type {
  ArtifactObj, ChestObj, DwellingObj, Hero, MineObj, PortalObj, ResourceObj, ShrineObj, StatueObj, TownObj, WellObj,
} from '../../shared/types';
import { BACKPACK_MAX, MINE_INCOME, START_RESOURCES } from '../../shared/constants';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { getCreature } from '../../shared/data/creatures';
import { SPELLS } from '../../shared/data/spells';
import { dailyIncome, heroMaxMana, xpForLevel } from '../../shared/rules';
import type { StartBattleParams } from '../../server/types';
import {
  TestClient, addObject, findArenaSite, firstHero, freeTiles, homeTown, makeVeteran, paintArena, placeHero, rollDay,
  setArmy, sleep, startTestServer, stubBattles, uniqueName, type AuthResult, type TestServer,
} from './helpers';

let srv: TestServer;
let a: { c: TestClient; auth: AuthResult };
let b: { c: TestClient; auth: AuthResult };
let heroA: Hero;
let heroB: Hero;
let x0 = 0;
let y0 = 0;
let MID = 0;
const X = (i: number): number => x0 + i;
let battles: StartBattleParams[] = [];

async function join(prefix: string): Promise<{ c: TestClient; auth: AuthResult }> {
  const c = await TestClient.connect(srv.url);
  const auth = await c.register(uniqueName(prefix));
  return { c, auth };
}

function resources(playerId: string): Record<string, number> {
  return srv.ctx.world.players[playerId].resources;
}

/** Moves hero A onto (x, MID) from the arena start and waits for the server to handle it. */
async function walkTo(x: number, y = MID): Promise<void> {
  await a.c.act({ t: 'move', heroId: heroA.id, x, y });
}

beforeAll(async () => {
  srv = await startTestServer();
  a = await join('itA');
  b = await join('itB');
  heroA = firstHero(srv.ctx, a.auth.playerId);
  heroB = firstHero(srv.ctx, b.auth.playerId);
  const site = findArenaSite(srv.ctx, 14, 9, heroA.x, heroA.y);
  x0 = site.x;
  y0 = site.y;
  MID = y0 + 4;
  battles = stubBattles(srv.ctx, 'b-test');
});

afterAll(async () => {
  await Promise.all([a.c.close(), b.c.close()]);
  await srv.close();
});

beforeEach(async () => {
  paintArena(srv.ctx, x0, y0, 14, 9);
  placeHero(srv.ctx, heroA.id, X(1), MID);
  heroA.movement = 3000;
  heroA.inBattle = null;
  setArmy(srv.ctx, heroA.id, [['militia', 20]]);
  battles.length = 0;
  await sleep(120);
  a.c.drain();
  b.c.drain();
});

describe('pickups', () => {
  it('resource: added to the owner, object removed, pickup event after the sync that removes it', async () => {
    const before = resources(a.auth.playerId).wood;
    const pile = addObject<ResourceObj>(srv.ctx, { kind: 'resource', x: X(3), y: MID, resource: 'wood', amount: 7 });
    await a.c.until((v) => v.objects.has(pile.id), 2000, 'pile visible');
    await walkTo(X(3));
    expect(resources(a.auth.playerId).wood).toBe(before + 7);
    expect(srv.ctx.world.objects[pile.id]).toBeUndefined();
    const ev = await a.c.next('event', (m) => m.event.type === 'pickup');
    expect(ev.event).toMatchObject({ type: 'pickup', heroId: heroA.id, resources: { wood: 7 } });
    const syncIdx = a.c.messages.findIndex((m) => m.t === 'sync' && m.removes.includes(`o:${pile.id}`));
    expect(syncIdx).toBeGreaterThanOrEqual(0);
    expect(syncIdx).toBeLessThan(a.c.messages.indexOf(ev));
    await a.c.until((v) => v.you?.resources.wood === before + 7, 2000, '`you` with the new wood');
  });

  it('chest: gold and experience (with level-up)', async () => {
    const gold = resources(a.auth.playerId).gold;
    heroA.xp = 0;
    heroA.level = 1;
    heroA.levelUps = [];
    const xp = xpForLevel(2) + 50;
    addObject<ChestObj>(srv.ctx, { kind: 'chest', x: X(3), y: MID, gold: 1500, xp });
    await walkTo(X(3));
    expect(resources(a.auth.playerId).gold).toBe(gold + 1500);
    expect(heroA.xp).toBe(xp);
    expect(heroA.level).toBe(2);
    expect(heroA.levelUps.length).toBe(1);
    expect((await a.c.next('event', (m) => m.event.type === 'pickup')).event).toMatchObject({ xp, resources: { gold: 1500 } });
    expect((await a.c.next('event', (m) => m.event.type === 'levelUp')).event).toMatchObject({ heroId: heroA.id });
  });

  it('artifact: equipped into a free slot, else the backpack; a full backpack leaves it with an error', async () => {
    heroA.artifacts = {};
    heroA.backpack = [];
    const first = addObject<ArtifactObj>(srv.ctx, { kind: 'artifact', x: X(3), y: MID, artifact: 'ironbound_blade' });
    await walkTo(X(3));
    expect(heroA.artifacts.weapon).toBe('ironbound_blade');
    expect(srv.ctx.world.objects[first.id]).toBeUndefined();
    expect((await a.c.next('event', (m) => m.event.type === 'pickup')).event).toMatchObject({ artifact: 'ironbound_blade' });

    addObject<ArtifactObj>(srv.ctx, { kind: 'artifact', x: X(5), y: MID, artifact: 'sunforged_saber' });
    await walkTo(X(5));
    expect(heroA.artifacts.weapon).toBe('ironbound_blade');
    expect(heroA.backpack).toEqual(['sunforged_saber']);

    heroA.backpack = new Array<string>(BACKPACK_MAX).fill('ring_of_vigor');
    const third = addObject<ArtifactObj>(srv.ctx, { kind: 'artifact', x: X(7), y: MID, artifact: 'wyrmfang_glaive' });
    await walkTo(X(7));
    expect((await a.c.next('error')).error).toMatch(/backpack is full/);
    expect(srv.ctx.world.objects[third.id]).toBeDefined();
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(7), y: MID });
    expect(heroA.backpack.length).toBe(BACKPACK_MAX);
    expect(ARTIFACTS.wyrmfang_glaive.slot).toBe('weapon');
  });

  it('GameApi.interact runs the visit-tile interaction for a hero standing on it (battle results path)', async () => {
    const pile = addObject<ResourceObj>(srv.ctx, { kind: 'resource', x: X(4), y: MID, resource: 'ore', amount: 3 });
    const ore = resources(a.auth.playerId).ore;
    placeHero(srv.ctx, heroA.id, X(4), MID);
    srv.ctx.game.interact(heroA.id);
    expect(resources(a.auth.playerId).ore).toBe(ore + 3);
    expect(srv.ctx.world.objects[pile.id]).toBeUndefined();
    srv.ctx.game.interact('h-missing'); // unknown heroes are ignored
  });
});

describe('mines and dwellings', () => {
  it('mine: captured with events to the new and the old owner; income goes to the owner', async () => {
    const mine = addObject<MineObj>(srv.ctx, { kind: 'mine', x: X(4), y: MID, resource: 'gold', owner: null });
    await walkTo(X(4));
    expect(mine.owner).toBe(a.auth.playerId);
    expect((await a.c.next('event', (m) => m.event.type === 'mineCaptured')).event).toMatchObject({ mineId: mine.id, by: a.auth.playerId });
    // Mine income on the next day.
    const objects = Object.values(srv.ctx.world.objects);
    const expected = dailyIncome(a.auth.playerId, objects, Object.values(srv.ctx.world.heroes));
    expect(expected.gold).toBeGreaterThanOrEqual(MINE_INCOME.gold);
    const gold = resources(a.auth.playerId).gold;
    rollDay(srv.ctx);
    expect(resources(a.auth.playerId).gold).toBe(gold + expected.gold);

    // B takes it over: both are told.
    placeHero(srv.ctx, heroA.id, X(1), MID);
    const homeB = { x: heroB.x, y: heroB.y };
    placeHero(srv.ctx, heroB.id, X(4), MID + 2);
    heroB.movement = 3000;
    await sleep(120);
    a.c.drain();
    await b.c.act({ t: 'move', heroId: heroB.id, x: X(4), y: MID });
    expect(mine.owner).toBe(b.auth.playerId);
    await b.c.next('event', (m) => m.event.type === 'mineCaptured');
    expect((await a.c.next('event', (m) => m.event.type === 'mineCaptured')).event).toMatchObject({ by: b.auth.playerId });
    placeHero(srv.ctx, heroB.id, homeB.x, homeB.y);
  });

  it('dwelling: claimed with a `dwelling` event; recruitDwelling validates and recruits into the hero army', async () => {
    const d = addObject<DwellingObj>(srv.ctx, { kind: 'dwelling', x: X(4), y: MID, creature: 'brigand', available: 6, owner: null });
    const cost = getCreature('brigand').cost;
    await a.c.act({ t: 'recruitDwelling', heroId: heroA.id, dwellingId: d.id, count: 1 });
    expect((await a.c.next('error')).error).toMatch(/must stand at the dwelling/);
    await walkTo(X(4));
    expect(d.owner).toBe(a.auth.playerId);
    expect((await a.c.next('event', (m) => m.event.type === 'dwelling')).event).toMatchObject({ heroId: heroA.id, objId: d.id });

    for (const [count, re] of [[7, /Only 6/], [0, /Invalid count/], [-3, /Invalid count/]] as const) {
      await a.c.act({ t: 'recruitDwelling', heroId: heroA.id, dwellingId: d.id, count });
      expect((await a.c.next('error')).error).toMatch(re);
    }
    await a.c.act({ t: 'recruitDwelling', heroId: heroA.id, dwellingId: 'o-nope', count: 1 });
    expect((await a.c.next('error')).error).toBe('Unknown dwelling');

    const res = resources(a.auth.playerId);
    const saved = { ...res };
    res.gold = 0;
    await a.c.act({ t: 'recruitDwelling', heroId: heroA.id, dwellingId: d.id, count: 2 });
    expect((await a.c.next('error')).error).toBe('Not enough resources');
    Object.assign(res, saved);

    setArmy(srv.ctx, heroA.id, [['militia', 1], ['longbowman', 1], ['shieldwarden', 1], ['lancer', 1], ['sunpriest', 1], ['skyguard', 1], ['colossus', 1]]);
    await a.c.act({ t: 'recruitDwelling', heroId: heroA.id, dwellingId: d.id, count: 2 });
    expect((await a.c.next('error')).error).toMatch(/no free army slot/);
    expect(d.available).toBe(6);

    setArmy(srv.ctx, heroA.id, [['militia', 20]]);
    await a.c.act({ t: 'recruitDwelling', heroId: heroA.id, dwellingId: d.id, count: 4 });
    expect(heroA.army[1]).toEqual({ creature: 'brigand', count: 4 });
    expect(d.available).toBe(2);
    for (const [r, v] of Object.entries(cost)) expect(resources(a.auth.playerId)[r]).toBe(saved[r as keyof typeof saved] - 4 * (v ?? 0));
    // Moving onto the own tile re-opens the dwelling.
    await walkTo(X(4));
    await a.c.next('event', (m) => m.event.type === 'dwelling');
    // Another player's hero cannot recruit here.
    await b.c.act({ t: 'recruitDwelling', heroId: heroB.id, dwellingId: d.id, count: 1 });
    expect((await b.c.next('error')).error).toMatch(/must stand at the dwelling/);
  });
});

describe('visitable sites', () => {
  it('shrine: teaches its spell once; third-circle spells need Wisdom', async () => {
    heroA.spells = [];
    heroA.skills = [];
    addObject<ShrineObj>(srv.ctx, { kind: 'shrine', x: X(3), y: MID, spell: 'fury' });
    addObject<ShrineObj>(srv.ctx, { kind: 'shrine', x: X(5), y: MID, spell: 'starfall' });
    await walkTo(X(3));
    expect(heroA.spells).toEqual(['fury']);
    expect((await a.c.next('event', (m) => m.event.type === 'visit')).event.text).toMatch(/learned Fury/);
    await walkTo(X(5));
    expect(heroA.spells).toEqual(['fury']);
    expect((await a.c.next('event', (m) => m.event.type === 'visit')).event.text).toMatch(/Wisdom/);
    heroA.skills = [{ id: 'wisdom', level: 1 }];
    placeHero(srv.ctx, heroA.id, X(5), MID + 1);
    await walkTo(X(5));
    expect(heroA.spells).toEqual(['fury', 'starfall']);
    expect(SPELLS.starfall.level).toBe(3);
  });

  it('statue: +1 to its stat, once per hero', async () => {
    const statue = addObject<StatueObj>(srv.ctx, { kind: 'statue', x: X(3), y: MID, stat: 'attack', visitedBy: [] });
    const attack = heroA.attack;
    await walkTo(X(3));
    expect(heroA.attack).toBe(attack + 1);
    expect(statue.visitedBy).toEqual([heroA.id]);
    placeHero(srv.ctx, heroA.id, X(1), MID);
    await walkTo(X(3));
    expect(heroA.attack).toBe(attack + 1);
    expect((await a.c.next('event', (m) => m.event.type === 'visit' && /already/.test(m.event.text))).event).toMatchObject({ heroId: heroA.id });
  });

  it('well: restores mana to max once per day', async () => {
    const well = addObject<WellObj>(srv.ctx, { kind: 'well', x: X(3), y: MID, visitedToday: [] });
    heroA.mana = 0;
    await walkTo(X(3));
    expect(heroA.mana).toBe(heroMaxMana(heroA));
    heroA.mana = 1;
    placeHero(srv.ctx, heroA.id, X(1), MID);
    await walkTo(X(3));
    expect(heroA.mana).toBe(1);
    rollDay(srv.ctx);
    expect(well.visitedToday).toEqual([]);
    heroA.mana = 1;
    placeHero(srv.ctx, heroA.id, X(1), MID);
    await walkTo(X(3));
    expect(heroA.mana).toBe(heroMaxMana(heroA));
  });

  it('portal: teleports to the paired portal, or next to it when a hero stands there', async () => {
    const p1 = addObject<PortalObj>(srv.ctx, { kind: 'portal', x: X(3), y: MID, target: '' });
    const p2 = addObject<PortalObj>(srv.ctx, { kind: 'portal', x: X(11), y: y0 + 1, target: p1.id });
    p1.target = p2.id;
    await walkTo(X(3));
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: p2.x, y: p2.y });
    expect((await a.c.next('event', (m) => m.event.type === 'visit')).event).toMatchObject({ objId: p1.id });

    const homeB = { x: heroB.x, y: heroB.y };
    placeHero(srv.ctx, heroB.id, p2.x, p2.y);
    placeHero(srv.ctx, heroA.id, X(1), MID);
    await walkTo(X(3));
    expect(heroA.x === p2.x && heroA.y === p2.y).toBe(false);
    expect(Math.max(Math.abs(heroA.x - p2.x), Math.abs(heroA.y - p2.y))).toBe(1);
    placeHero(srv.ctx, heroB.id, homeB.x, homeB.y);
  });
});

describe('towns', () => {
  it('own town: learns the guild spells it can, mana restored, townEntered event', async () => {
    const town = homeTown(srv.ctx, a.auth.playerId);
    if (!town.buildings.includes('guild1')) town.buildings.push('guild1');
    heroA.spells = [];
    heroA.skills = [];
    heroA.mana = 0;
    const spot = freeTiles(srv.ctx, town.x, town.y + 2, 4)[0];
    placeHero(srv.ctx, heroA.id, spot.x, spot.y);
    await a.c.act({ t: 'move', heroId: heroA.id, x: town.x, y: town.y });
    const level1 = town.guildSpells.filter((s) => SPELLS[s].level === 1);
    expect([...heroA.spells].sort()).toEqual([...level1].sort());
    expect(heroA.mana).toBe(heroMaxMana(heroA));
    const ev = await a.c.next('event', (m) => m.event.type === 'townEntered');
    expect(ev.event).toMatchObject({ heroId: heroA.id, townId: town.id });
    expect(ev.event.text).toMatch(/Learned/);
  });

  it('enemy town with an empty garrison: captured, both players told, world announcement', async () => {
    const townB = homeTown(srv.ctx, b.auth.playerId);
    makeVeteran(srv.ctx, b.auth.playerId);
    const homeB = { x: heroB.x, y: heroB.y };
    placeHero(srv.ctx, heroB.id, X(1), y0 + 1); // B's hero leaves the gate
    townB.garrison = townB.garrison.map(() => null);
    placeHero(srv.ctx, heroA.id, townB.x, townB.y + 1);
    const captured = srv.ctx.world.players[a.auth.playerId].stats.townsCaptured;
    await a.c.act({ t: 'move', heroId: heroA.id, x: townB.x, y: townB.y });
    expect(townB.owner).toBe(a.auth.playerId);
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: townB.x, y: townB.y });
    expect(srv.ctx.world.players[a.auth.playerId].stats.townsCaptured).toBe(captured + 1);
    expect((await a.c.next('event', (m) => m.event.type === 'townCaptured')).event).toMatchObject({ townId: townB.id, by: a.auth.playerId, from: b.auth.playerId });
    expect((await b.c.next('event', (m) => m.event.type === 'townCaptured')).event).toMatchObject({ townId: townB.id, by: a.auth.playerId });
    const chat = await b.c.next('chat', (m) => m.messages.some((x) => x.channel === 'system' && x.text.includes(townB.name)));
    expect(chat.messages[0].from).toBeNull();
    await a.c.next('event', (m) => m.event.type === 'world');
    // The new owner now sees the full town record, the old owner the sanitized one.
    await a.c.until((v) => (v.objects.get(townB.id) as TownObj | undefined)?.tavernOffers.length === 2, 2000, 'unsanitized for A');
    await b.c.until((v) => (v.objects.get(townB.id) as TownObj | undefined)?.owner === a.auth.playerId, 2000, 'owner change for B');
    expect((b.c.view.objects.get(townB.id) as TownObj).tavernOffers).toEqual([]);
    // Give it back for the following tests.
    townB.owner = b.auth.playerId;
    placeHero(srv.ctx, heroB.id, homeB.x, homeB.y);
  });

  it('neutral town with a garrison: stop before the gate, pay the step, town battle', async () => {
    const neutral = Object.values(srv.ctx.world.objects).find((o): o is TownObj => {
      if (o.kind !== 'town' || o.owner !== null || o.startSite || o.garrison.every((s) => !s)) return false;
      return freeTiles(srv.ctx, o.x, o.y + 1, 0).length === 1;
    });
    if (!neutral) throw new Error('no neutral town with a free tile below its gate');
    placeHero(srv.ctx, heroA.id, neutral.x, neutral.y + 1);
    const movement = heroA.movement;
    await a.c.act({ t: 'move', heroId: heroA.id, x: neutral.x, y: neutral.y });
    expect(battles).toEqual([{ attackerHeroId: heroA.id, defender: { type: 'garrison', townId: neutral.id, playerId: null } }]);
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: neutral.x, y: neutral.y + 1 });
    expect(heroA.movement).toBeLessThan(movement);
    expect(neutral.owner).toBeNull();
    expect(resources(a.auth.playerId).gold).toBeGreaterThan(0);
    expect(START_RESOURCES.gold).toBeGreaterThan(0);
  });
});
