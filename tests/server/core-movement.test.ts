// Server core: hero movement (SPEC 2.3 "Moving"): exact step costs (terrain, roads, diagonals, Pathfinding,
// corner rule), stopping rules (own / allied / enemy heroes, monsters, guarded tiles, towns), newcomer
// protection, start-site reservation, facing, explored tiles and heroPath delivery.
import { afterAll, beforeAll, beforeEach, describe, expect, it } from 'vitest';
import type { Hero, MonsterObj, TownObj } from '../../shared/types';
import { TERRAIN_COST, ROAD_COST, DIAGONAL_NUM } from '../../shared/constants';
import { bitGet } from '../../shared/grid';
import { heroVision, newHero } from '../../shared/rules';
import { skillValue } from '../../shared/data/skills';
import type { StartBattleParams } from '../../server/types';
import { playerSources, sourcesSee } from '../../server/game/vision';
import {
  TestClient, addObject, ally, findArenaSite, firstHero, freeTiles, homeTown, makeVeteran, paintArena, placeHero,
  setArmy, setTile, sleep, startTestServer, stubBattles, uniqueName, type AuthResult, type TestServer,
} from './helpers';

let srv: TestServer;
let a: { c: TestClient; auth: AuthResult };
let b: { c: TestClient; auth: AuthResult };
let c3: { c: TestClient; auth: AuthResult };
let heroA: Hero;
let heroB: Hero;
let homeB: { x: number; y: number };
let x0 = 0;
let y0 = 0;
let MID = 0;
const ARENA_W = 14;
const ARENA_H = 9;
const X = (i: number): number => x0 + i;
let battles: StartBattleParams[] = [];
let battleResult: string | null = 'b-test';

async function join(prefix: string): Promise<{ c: TestClient; auth: AuthResult }> {
  const c = await TestClient.connect(srv.url);
  const auth = await c.register(uniqueName(prefix));
  return { c, auth };
}

/** Orthogonal cost of a terrain after Pathfinding (independent re-statement of SPEC 2.3). */
function terrainCost(base: number, pf: number): number {
  return base <= 100 ? base : 100 + Math.round((base - 100) * (1 - pf / 100));
}

beforeAll(async () => {
  srv = await startTestServer();
  a = await join('mvA');
  b = await join('mvB');
  c3 = await join('mvC');
  heroA = firstHero(srv.ctx, a.auth.playerId);
  heroB = firstHero(srv.ctx, b.auth.playerId);
  homeB = { x: heroB.x, y: heroB.y };
  const site = findArenaSite(srv.ctx, ARENA_W, ARENA_H, heroA.x, heroA.y);
  x0 = site.x;
  y0 = site.y;
  MID = y0 + 4;
  // Route every battle start through a recorder (the battle manager is another module); the result of
  // each start (a battle id or null = refused) is controlled per test through `battleResult`.
  stubBattles(srv.ctx, null);
  srv.ctx.battles.start = (p: StartBattleParams): string | null => {
    battles.push(JSON.parse(JSON.stringify(p)) as StartBattleParams);
    return battleResult;
  };
});

afterAll(async () => {
  await Promise.all([a.c.close(), b.c.close(), c3.c.close()]);
  await srv.close();
});

beforeEach(async () => {
  paintArena(srv.ctx, x0, y0, ARENA_W, ARENA_H);
  for (const h of Object.values(srv.ctx.world.heroes)) {
    if (h.owner === a.auth.playerId && h.id !== heroA.id) delete srv.ctx.world.heroes[h.id];
  }
  placeHero(srv.ctx, heroA.id, X(1), MID);
  heroA.movement = 3000;
  heroA.skills = [];
  heroA.artifacts = {};
  heroA.inBattle = null;
  heroA.facing = 1;
  setArmy(srv.ctx, heroA.id, [['militia', 20]]);
  placeHero(srv.ctx, heroB.id, homeB.x, homeB.y);
  heroB.inBattle = null;
  for (const p of Object.values(srv.ctx.world.players)) p.allianceId = null;
  srv.ctx.world.alliances = {};
  srv.ctx.world.players[b.auth.playerId].createdAt = srv.ctx.now();
  battles = [];
  battleResult = 'b-test';
  await sleep(120);
  for (const x of [a, b, c3]) x.c.drain();
});

describe('step costs', () => {
  it('walks a straight grass path paying exactly 100 per step and sends heroPath', async () => {
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(6), y: MID });
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(6), y: MID });
    expect(heroA.movement).toBe(3000 - 5 * TERRAIN_COST.grass);
    expect(heroA.facing).toBe(1);
    const path = await a.c.next('heroPath');
    expect(path.heroId).toBe(heroA.id);
    expect(path.from).toEqual([X(1), MID]);
    expect(path.path).toEqual([2, 3, 4, 5, 6].map((i) => [X(i), MID]));
    await a.c.until((v) => (v.heroes.get(heroA.id) as Hero | undefined)?.x === X(6), 2000, 'sync with the new position');
  });

  it('charges terrain, roads (both tiles) and Pathfinding exactly', async () => {
    // A corridor: rocks above and below row MID, so the path is forced through every tile.
    for (let i = 0; i <= 8; i++) {
      setTile(srv.ctx, X(i), MID - 1, { obstacle: 'rocks' });
      setTile(srv.ctx, X(i), MID + 1, { obstacle: 'rocks' });
    }
    setTile(srv.ctx, X(2), MID, { terrain: 'sand' });
    setTile(srv.ctx, X(3), MID, { terrain: 'swamp' });
    setTile(srv.ctx, X(4), MID, { road: true });
    setTile(srv.ctx, X(5), MID, { road: true });
    const expected = (pf: number): number =>
      terrainCost(TERRAIN_COST.sand, pf) + terrainCost(TERRAIN_COST.swamp, pf) + TERRAIN_COST.grass + ROAD_COST + TERRAIN_COST.grass;

    await a.c.act({ t: 'move', heroId: heroA.id, x: X(6), y: MID });
    expect(heroA.x).toBe(X(6));
    expect(heroA.movement).toBe(3000 - expected(0));
    expect(3000 - heroA.movement).toBe(150 + 175 + 100 + 70 + 100);

    placeHero(srv.ctx, heroA.id, X(1), MID);
    heroA.movement = 3000;
    heroA.skills = [{ id: 'pathfinding', level: 2 }];
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(6), y: MID });
    expect(heroA.x).toBe(X(6));
    expect(heroA.movement).toBe(3000 - expected(skillValue(heroA.skills, 'pathfinding')));
  });

  it('diagonal steps cost round(cost * 1.41); no corner cutting between two blocked tiles', async () => {
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(2), y: MID + 1 });
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(2), y: MID + 1 });
    expect(heroA.movement).toBe(3000 - Math.round((TERRAIN_COST.grass * DIAGONAL_NUM) / 100));

    placeHero(srv.ctx, heroA.id, X(1), MID);
    heroA.movement = 3000;
    setTile(srv.ctx, X(2), MID, { obstacle: 'mountain' });
    setTile(srv.ctx, X(1), MID + 1, { obstacle: 'mountain' });
    a.c.drain();
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(2), y: MID + 1 });
    const path = await a.c.next('heroPath');
    expect(path.path.length).toBeGreaterThan(1); // had to walk around
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(2), y: MID + 1 });
  });

  it('stops when the next step costs more than the remaining points', async () => {
    heroA.movement = 250;
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(6), y: MID });
    expect(heroA.x).toBe(X(3));
    expect(heroA.movement).toBe(50);
    expect((await a.c.next('heroPath')).path.length).toBe(2);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(6), y: MID });
    expect((await a.c.next('error')).error).toBe('Not enough movement points');
    expect(heroA.x).toBe(X(3));
    expect(heroA.movement).toBe(50);
  });
});

describe('stopping rules', () => {
  it('stops before an own hero and sends `meet`', async () => {
    const other = newHero({ id: srv.ctx.newId('h'), owner: a.auth.playerId, name: 'Second', heroClass: heroA.heroClass, portrait: 1, x: X(5), y: MID });
    srv.ctx.world.heroes[other.id] = other;
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(5), y: MID });
    expect(heroA.x).toBe(X(4));
    expect(heroA.movement).toBe(3000 - 300);
    const meet = await a.c.next('event', (m) => m.event.type === 'meet');
    expect(meet.event).toMatchObject({ type: 'meet', heroId: heroA.id, otherHeroId: other.id });
    // Already adjacent: meeting costs nothing.
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(5), y: MID });
    expect(heroA.movement).toBe(2700);
    await a.c.next('event', (m) => m.event.type === 'meet');
  });

  it('stops before an allied hero with a notice and never fights it', async () => {
    ally(srv.ctx, a.auth.playerId, b.auth.playerId);
    makeVeteran(srv.ctx, b.auth.playerId);
    placeHero(srv.ctx, heroB.id, X(5), MID);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(5), y: MID });
    expect(heroA.x).toBe(X(4));
    expect((await a.c.next('notice')).text).toBe('An allied hero blocks the way');
    expect(battles).toEqual([]);
  });

  it('enemy hero: newcomer protection stops the attack; otherwise pay the step and start a PvP battle', async () => {
    placeHero(srv.ctx, heroB.id, X(5), MID);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(5), y: MID });
    expect(heroA.x).toBe(X(4));
    expect((await a.c.next('notice')).text).toMatch(/newcomer protection/);
    expect(battles).toEqual([]);
    expect(heroA.movement).toBe(2700);

    makeVeteran(srv.ctx, b.auth.playerId);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(5), y: MID });
    expect(battles).toEqual([{ attackerHeroId: heroA.id, defender: { type: 'hero', heroId: heroB.id, playerId: b.auth.playerId } }]);
    expect(heroA.x).toBe(X(4));
    expect(heroA.movement).toBe(2600); // the step into the defender is paid

    // A refused battle refunds that step.
    battleResult = null;
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(5), y: MID });
    expect(battles.length).toBe(2);
    expect(heroA.movement).toBe(2600);
  });

  it('a hero without an army cannot attack', async () => {
    makeVeteran(srv.ctx, b.auth.playerId);
    placeHero(srv.ctx, heroB.id, X(5), MID);
    setArmy(srv.ctx, heroA.id, []);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(5), y: MID });
    expect(heroA.x).toBe(X(4));
    expect((await a.c.next('notice')).text).toMatch(/needs an army/);
    expect(battles).toEqual([]);
  });

  it('a monster next to the hero: pay the step and fight it without moving', async () => {
    const m = addObject<MonsterObj>(srv.ctx, { kind: 'monster', x: X(8), y: MID, creature: 'brigand', count: 5 });
    placeHero(srv.ctx, heroA.id, X(7), MID);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(8), y: MID });
    expect(battles).toEqual([{ attackerHeroId: heroA.id, defender: { type: 'monster', objId: m.id } }]);
    expect(heroA.x).toBe(X(7));
    expect(heroA.movement).toBe(2900);
  });

  it('a guarded tile: step onto it, then fight its lowest-id guard; the walk ends there', async () => {
    const low = addObject<MonsterObj>(srv.ctx, { kind: 'monster', x: X(8), y: MID + 1, creature: 'brigand', count: 5 });
    const high = addObject<MonsterObj>(srv.ctx, { kind: 'monster', x: X(8), y: MID - 1, creature: 'brigand', count: 5 });
    expect(Number(low.id.slice(1))).toBeLessThan(Number(high.id.slice(1)));
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(7), y: MID });
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(7), y: MID });
    expect(heroA.movement).toBe(3000 - 600);
    expect(battles).toEqual([{ attackerHeroId: heroA.id, defender: { type: 'monster', objId: low.id } }]);
    const path = await a.c.next('heroPath');
    expect(path.path[path.path.length - 1]).toEqual([X(7), MID]);
  });

  it('paths never pass through guarded tiles: a target beyond the guards is reached around them', async () => {
    addObject<MonsterObj>(srv.ctx, { kind: 'monster', x: X(8), y: MID, creature: 'brigand', count: 5 });
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(12), y: MID });
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(12), y: MID });
    expect(battles).toEqual([]);
    const path = await a.c.next('heroPath');
    for (const [x, y] of path.path) expect(Math.max(Math.abs(x - X(8)), Math.abs(y - MID))).toBeGreaterThan(1);
  });

  it('clicking a monster far away walks to an approach tile guarded by that monster and fights it', async () => {
    const m = addObject<MonsterObj>(srv.ctx, { kind: 'monster', x: X(9), y: MID, creature: 'brigand', count: 5 });
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(9), y: MID });
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(8), y: MID });
    expect(battles).toEqual([{ attackerHeroId: heroA.id, defender: { type: 'monster', objId: m.id } }]);
    expect(heroA.movement).toBe(3000 - 700);
  });

  it('if the guard battle cannot start, the hero steps back and gets the step refunded', async () => {
    addObject<MonsterObj>(srv.ctx, { kind: 'monster', x: X(8), y: MID, creature: 'brigand', count: 5 });
    battleResult = null;
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(7), y: MID });
    expect(battles.length).toBe(1);
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: X(6), y: MID });
    expect(heroA.movement).toBe(3000 - 500);
  });

  it('a hero without an army stops before a guarded tile', async () => {
    addObject<MonsterObj>(srv.ctx, { kind: 'monster', x: X(8), y: MID, creature: 'brigand', count: 5 });
    setArmy(srv.ctx, heroA.id, []);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(7), y: MID });
    expect(heroA.x).toBe(X(6));
    expect((await a.c.next('notice')).text).toMatch(/needs an army/);
    expect(battles).toEqual([]);
  });
});

describe('towns on the way', () => {
  it('unowned start sites are reserved: the hero stops next to the gate', async () => {
    const site = Object.values(srv.ctx.world.objects).find((o): o is TownObj => o.kind === 'town' && o.startSite && o.owner === null);
    if (!site) throw new Error('no free start site');
    const spot = freeTiles(srv.ctx, site.x, site.y + 2, 4)[0];
    placeHero(srv.ctx, heroA.id, spot.x, spot.y);
    await a.c.act({ t: 'move', heroId: heroA.id, x: site.x, y: site.y });
    expect((await a.c.next('notice')).text).toMatch(/reserved for new players/);
    expect(heroA.x === site.x && heroA.y === site.y).toBe(false);
    expect(Math.max(Math.abs(heroA.x - site.x), Math.abs(heroA.y - site.y))).toBe(1);
    expect(site.owner).toBeNull();
    expect(battles).toEqual([]);
  });

  it('allied towns cannot be entered', async () => {
    ally(srv.ctx, a.auth.playerId, b.auth.playerId);
    const townB = homeTown(srv.ctx, b.auth.playerId);
    placeHero(srv.ctx, heroB.id, X(1), y0 + 1); // off the gate
    const spot = freeTiles(srv.ctx, townB.x, townB.y + 2, 4)[0];
    placeHero(srv.ctx, heroA.id, spot.x, spot.y);
    await a.c.act({ t: 'move', heroId: heroA.id, x: townB.x, y: townB.y });
    expect((await a.c.next('notice')).text).toMatch(/allied town/);
    expect(heroA.x === townB.x && heroA.y === townB.y).toBe(false);
    expect(townB.owner).toBe(b.auth.playerId);
  });

  it('clicking a building footprint walks to its entrance (own town: townEntered)', async () => {
    const town = homeTown(srv.ctx, a.auth.playerId);
    const spot = freeTiles(srv.ctx, town.x, town.y + 2, 4)[0];
    placeHero(srv.ctx, heroA.id, spot.x, spot.y);
    await a.c.act({ t: 'move', heroId: heroA.id, x: town.x - 1, y: town.y - 1 });
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: town.x, y: town.y });
    const ev = await a.c.next('event', (m) => m.event.type === 'townEntered');
    expect(ev.event).toMatchObject({ heroId: heroA.id, townId: town.id });
    // Moving onto the own tile re-opens the town.
    await a.c.act({ t: 'move', heroId: heroA.id, x: town.x, y: town.y });
    await a.c.next('event', (m) => m.event.type === 'townEntered');
  });
});

describe('after the walk', () => {
  it('updates facing: right = 1, left = -1, vertical keeps it', async () => {
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(4), y: MID });
    expect(heroA.facing).toBe(1);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(2), y: MID });
    expect(heroA.facing).toBe(-1);
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(2), y: MID + 2 });
    expect(heroA.facing).toBe(-1);
  });

  it('explores the vision disc around every walked tile', async () => {
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(10), y: MID });
    const bits = srv.ctx.core.explored.get(a.auth.playerId);
    const r = heroVision(heroA);
    const w = srv.ctx.world.map.width;
    for (let i = 1; i <= 10; i++) {
      for (const [dx, dy] of [[0, r], [0, -r], [r, 0]]) {
        const x = X(i) + dx;
        const y = MID + dy;
        if (x >= 0 && y >= 0 && x < w && y < srv.ctx.world.map.height) expect(bitGet(bits, y * w + x)).toBe(true);
      }
    }
  });

  it('sends heroPath to players who can see a tile of the path, and not to the others', async () => {
    placeHero(srv.ctx, heroB.id, X(6), MID - 3);
    await sleep(150);
    b.c.drain();
    c3.c.drain();
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(10), y: MID });
    const seen = await b.c.next('heroPath');
    expect(seen.heroId).toBe(heroA.id);
    const tiles = [[X(1), MID], ...[2, 3, 4, 5, 6, 7, 8, 9, 10].map((i) => [X(i), MID])];
    const sourcesC = playerSources(srv.ctx.world, c3.auth.playerId);
    const cSees = tiles.some(([x, y]) => sourcesSee(sourcesC, x, y));
    if (cSees) await c3.c.next('heroPath');
    else await c3.c.expectNone('heroPath', 300);
  });
});

describe('invalid moves', () => {
  it('rejects foreign heroes, heroes in battle, bad targets and unreachable tiles without changes', async () => {
    const before = JSON.stringify(heroA);
    await a.c.act({ t: 'move', heroId: heroB.id, x: X(2), y: MID });
    expect((await a.c.next('error')).error).toBe('Unknown hero');
    await a.c.act({ t: 'move', heroId: heroA.id, x: -1, y: MID });
    expect((await a.c.next('error')).error).toBe('Invalid target tile');
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(1), y: MID });
    expect((await a.c.next('error')).error).toMatch(/already there/);
    // A tile walled in by mountains.
    for (const [dx, dy] of [[-1, -1], [0, -1], [1, -1], [-1, 0], [1, 0], [-1, 1], [0, 1], [1, 1]]) {
      setTile(srv.ctx, X(8) + dx, MID + dy, { obstacle: 'mountain' });
    }
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(8), y: MID });
    expect((await a.c.next('error')).error).toBe('There is no path to that tile');
    heroA.inBattle = 'b-other';
    await a.c.act({ t: 'move', heroId: heroA.id, x: X(3), y: MID });
    expect((await a.c.next('error')).error).toMatch(/in battle/);
    heroA.inBattle = null;
    expect(JSON.stringify(heroA)).toBe(before);
    expect(battles).toEqual([]);
  });
});
