// Server core: per-player views (SPEC 2.4 + 4 "Sync"): fog of war, private data, sanitized towns,
// allied vision, online flags, `you` updates, revealed / exploredFull, no redundant syncs.
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import type { Hero, HeroPublic, TownObj } from '../../shared/types';
import { START_RESOURCES } from '../../shared/constants';
import { bitGet } from '../../shared/grid';
import { isObjectExplored } from '../../shared/visibility';
import {
  TestClient, ally, findFreeArea, firstHero, freeTiles, homeTown, placeHero, sleep, startTestServer, uniqueName,
  viewExplored, type AuthResult, type TestServer,
} from './helpers';

let srv: TestServer;
const clients: TestClient[] = [];

async function join(prefix: string): Promise<{ c: TestClient; auth: AuthResult }> {
  const c = await TestClient.connect(srv.url);
  clients.push(c);
  const auth = await c.register(uniqueName(prefix));
  return { c, auth };
}

/** Ids of the objects the server considers explored for a player. */
function exploredObjectIds(playerId: string): string[] {
  const bits = srv.ctx.core.explored.get(playerId);
  const { width, height } = srv.ctx.world.map;
  return Object.values(srv.ctx.world.objects)
    .filter((o) => isObjectExplored(o, bits, width, height))
    .map((o) => o.id)
    .sort();
}

const PRIVATE_HERO_FIELDS = ['xp', 'attack', 'defense', 'power', 'knowledge', 'mana', 'movement', 'skills', 'spells', 'artifacts', 'backpack', 'levelUps'];

beforeAll(async () => {
  srv = await startTestServer({ mapSize: 128 }); // 21 start sites
});

afterAll(async () => {
  await Promise.all(clients.map((c) => c.close()));
  await srv.close();
});

describe('initial state', () => {
  it('init carries the private record, the map, the explored bitset, the time and the client config', async () => {
    const { auth } = await join('ini');
    const { init } = auth;
    expect(init.you).toMatchObject({ id: auth.playerId, name: auth.name, online: true, resources: START_RESOURCES });
    expect(init.map.width * init.map.height).toBe(init.map.terrain.length);
    expect(init.time.day).toBe(srv.ctx.world.day);
    expect(init.time.dayLengthMs).toBe(srv.ctx.config.dayLengthMs);
    expect(init.config.turnTimeMs).toBe(srv.ctx.config.turnTimeMs);
    // The home town and the hero's surroundings are explored from the start.
    const town = homeTown(srv.ctx, auth.playerId);
    const bits = Buffer.from(init.explored, 'base64');
    expect(bitGet(new Uint8Array(bits), town.y * init.map.width + town.x)).toBe(true);
  });

  it('the first sync holds exactly the explored objects, the own heroes in full and every player', async () => {
    const { c, auth } = await join('fog');
    await sleep(250);
    const pid = auth.playerId;
    expect([...c.view.objects.keys()].sort()).toEqual(exploredObjectIds(pid));
    // Unexplored objects exist (the fog actually hides something).
    expect(exploredObjectIds(pid).length).toBeLessThan(Object.keys(srv.ctx.world.objects).length);
    const hero = firstHero(srv.ctx, pid);
    const mine = c.view.heroes.get(hero.id) as Hero;
    expect(mine.skills).toBeDefined();
    expect(mine.movement).toBe(hero.movement);
    for (const p of Object.values(srv.ctx.world.players)) expect(c.view.players.has(p.id)).toBe(true);
    for (const p of c.view.players.values()) expect(p).not.toHaveProperty('resources');
    // The own town is not sanitized.
    const town = c.view.objects.get(homeTown(srv.ctx, pid).id) as TownObj;
    expect(town.guildSpells.length).toBe(6);
    expect(town.tavernOffers.length).toBe(2);
    expect(Object.keys(town.available).length).toBeGreaterThan(0);
  });
});

describe('foreign entities', () => {
  it('shows other heroes only while visible, and only their public record', async () => {
    const a = await join('seeA');
    const b = await join('seeB');
    const heroA = firstHero(srv.ctx, a.auth.playerId);
    const heroB = firstHero(srv.ctx, b.auth.playerId);
    const homeB = { x: heroB.x, y: heroB.y };
    expect(a.c.view.heroes.has(heroB.id)).toBe(false);

    const spot = freeTiles(srv.ctx, heroA.x, heroA.y, 3).find((t) => t.x !== heroA.x || t.y !== heroA.y);
    if (!spot) throw new Error('no free tile next to hero A');
    placeHero(srv.ctx, heroB.id, spot.x, spot.y);
    await a.c.until((v) => v.heroes.has(heroB.id), 3000, 'hero B visible to A');
    const seen = a.c.view.heroes.get(heroB.id) as HeroPublic;
    for (const f of PRIVATE_HERO_FIELDS) expect(seen).not.toHaveProperty(f);
    expect(seen).toMatchObject({ id: heroB.id, owner: b.auth.playerId, x: spot.x, y: spot.y, army: heroB.army });
    // B still gets its own hero in full.
    await b.c.until((v) => (v.heroes.get(heroB.id) as Hero | undefined)?.x === spot.x);
    expect((b.c.view.heroes.get(heroB.id) as Hero).skills).toBeDefined();

    placeHero(srv.ctx, heroB.id, homeB.x, homeB.y);
    await a.c.until((v) => !v.heroes.has(heroB.id), 3000, 'hero B hidden again');
  });

  it('sanitizes foreign towns (available, guild spells and tavern offers hidden)', async () => {
    const a = await join('snA');
    const b = await join('snB');
    const townB = homeTown(srv.ctx, b.auth.playerId);
    const heroA = firstHero(srv.ctx, a.auth.playerId);
    const spot = freeTiles(srv.ctx, townB.x, townB.y + 2, 3)[0];
    placeHero(srv.ctx, heroA.id, spot.x, spot.y);
    await a.c.until((v) => v.objects.has(townB.id), 3000, 'town B explored by A');
    const seen = a.c.view.objects.get(townB.id) as TownObj;
    expect(seen.owner).toBe(b.auth.playerId);
    expect(seen.available).toEqual({});
    expect(seen.guildSpells).toEqual([]);
    expect(seen.tavernOffers).toEqual([]);
    expect(seen.buildings).toEqual(townB.buildings); // the rest stays public
    const own = b.c.view.objects.get(townB.id) as TownObj;
    expect(own.tavernOffers.length).toBe(2);
    // The object stays known (explored) after the hero leaves, but A's explored set is not cleared.
    const home = homeTown(srv.ctx, a.auth.playerId);
    placeHero(srv.ctx, heroA.id, home.x, home.y);
    await sleep(250);
    expect(a.c.view.objects.has(townB.id)).toBe(true);
    expect(viewExplored(a.c.view, townB.x, townB.y)).toBe(true);
  });

  it('allies share vision and see each other\'s heroes wherever they are', async () => {
    const a = await join('alA');
    const b = await join('alB');
    const heroB = firstHero(srv.ctx, b.auth.playerId);
    const townB = homeTown(srv.ctx, b.auth.playerId);
    expect(a.c.view.heroes.has(heroB.id)).toBe(false);
    expect(viewExplored(a.c.view, townB.x, townB.y)).toBe(false);
    const alliance = ally(srv.ctx, a.auth.playerId, b.auth.playerId);
    await a.c.until((v) => v.heroes.has(heroB.id) && viewExplored(v, townB.x, townB.y), 3000, 'allied vision');
    const seen = a.c.view.heroes.get(heroB.id) as HeroPublic;
    for (const f of PRIVATE_HERO_FIELDS) expect(seen).not.toHaveProperty(f);
    // The allied town is explored but still sanitized for the ally.
    await a.c.until((v) => v.objects.has(townB.id));
    expect((a.c.view.objects.get(townB.id) as TownObj).tavernOffers).toEqual([]);
    // The explored tiles stay after the alliance ends; the allied hero disappears.
    for (const p of [a.auth.playerId, b.auth.playerId]) srv.ctx.world.players[p].allianceId = null;
    delete srv.ctx.world.alliances[alliance.id];
    srv.ctx.markDirty();
    await a.c.until((v) => !v.heroes.has(heroB.id), 3000, 'allied hero hidden after leaving');
    expect(viewExplored(a.c.view, townB.x, townB.y)).toBe(true);
  });

  it('player records carry the online flag and never the resources', async () => {
    const a = await join('onA');
    const b = await join('onB');
    await a.c.until((v) => v.players.get(b.auth.playerId)?.online === true);
    await b.c.close();
    await a.c.until((v) => v.players.get(b.auth.playerId)?.online === false, 3000, 'B offline');
    expect(a.c.view.players.get(b.auth.playerId)).not.toHaveProperty('resources');
  });
});

describe('incremental updates', () => {
  it('pushes `you` when the resources change', async () => {
    const a = await join('you');
    a.c.drain();
    srv.ctx.world.players[a.auth.playerId].resources.gold += 1234;
    srv.ctx.markPlayerDirty(a.auth.playerId);
    const you = await a.c.next('you');
    expect(you.you.resources.gold).toBe(START_RESOURCES.gold + 1234);
  });

  it('sends newly explored tiles as `revealed`, large reveals as `exploredFull`', async () => {
    const a = await join('rev');
    const pid = a.auth.playerId;
    const { width } = srv.ctx.world.map;
    // A small area far away from everything the player knows.
    const area = findFreeArea(srv.ctx, width - 10, width - 10, 1, 1);
    expect(viewExplored(a.c.view, area.x, area.y)).toBe(false);
    a.c.drain();
    srv.ctx.core.explored.reveal(pid, area.x, area.y, 1);
    srv.ctx.markDirty();
    const small = await a.c.next('sync', (m) => (m.revealed ?? []).length > 0);
    expect(small.exploredFull).toBeUndefined();
    expect(small.revealed).toContain(area.y * width + area.x);
    expect(viewExplored(a.c.view, area.x, area.y)).toBe(true);

    srv.ctx.core.explored.reveal(pid, Math.floor(width / 2), Math.floor(width / 2), 60);
    srv.ctx.markDirty();
    const big = await a.c.next('sync', (m) => m.exploredFull !== undefined);
    expect(big.revealed).toBeUndefined();
    await sleep(150);
    // Newly explored objects arrive with the reveal; the view matches the server's explored set again.
    expect([...a.c.view.objects.keys()].sort()).toEqual(exploredObjectIds(pid));
    const bits = srv.ctx.core.explored.get(pid);
    for (let i = 0; i < bits.length; i++) expect(a.c.view.explored?.[i]).toBe(bits[i]);
  });

  it('does not send a sync when nothing in the view changed', async () => {
    const a = await join('idle');
    await sleep(400);
    a.c.drain();
    srv.ctx.markDirty();
    await a.c.expectNone('sync', 400);
    // A change elsewhere that this player cannot see does not reach it either.
    const other = Object.values(srv.ctx.world.objects).find(
      (o) => o.kind === 'monster' && !isObjectExplored(o, srv.ctx.core.explored.get(a.auth.playerId), srv.ctx.world.map.width, srv.ctx.world.map.height),
    );
    if (other && other.kind === 'monster') {
      other.count += 1;
      srv.ctx.markDirty();
      await a.c.expectNone('sync', 400);
    }
  });
});
