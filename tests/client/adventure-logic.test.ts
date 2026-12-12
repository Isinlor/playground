// Unit tests for the pure adventure-view helpers (agent: client-adventure).
import { describe, expect, it } from 'vitest';
import type { HeroPublic, MonsterObj, TownObj, WorldObject } from '../../shared/types';
import { emptyArmy } from '../../shared/rules';
import {
  classifyTarget, monsterDescriptor, monsterTitle, objectName, stepDays, stepDir, terrainLabel, type ActionWorld,
} from '../../client/views/adventure/logic';
import { Camera } from '../../client/views/adventure/camera';
import { HeroWalks, WALK_MAX_MS, WALK_TILES_PER_SEC } from '../../client/views/adventure/walker';
import { ExploredView, computeVision, forEachInDisc, visionGroup } from '../../client/views/adventure/vision';
import { bitGet, bitSet, newBitset } from '../../shared/grid';

describe('monster descriptors', () => {
  it('maps counts to genre words at the documented boundaries', () => {
    const cases: [number, string][] = [
      [1, 'Few'], [4, 'Few'], [5, 'Several'], [9, 'Several'], [10, 'Pack'], [19, 'Pack'], [20, 'Lots'], [49, 'Lots'],
      [50, 'Horde'], [99, 'Horde'], [100, 'Throng'], [249, 'Throng'], [250, 'Swarm'], [499, 'Swarm'], [500, 'Legion'],
      [999, 'Legion'], [0, 'Few'], [-3, 'Few'], [NaN, 'Few'],
    ];
    for (const [n, word] of cases) expect(monsterDescriptor(n), `count ${n}`).toBe(word);
  });

  it('builds a readable title', () => {
    expect(monsterTitle('militia', 12)).toBe('Pack Militia');
    expect(monsterTitle('longbowman', 3)).toBe('Few Longbowmen');
  });
});

function hero(id: string, owner: string, x: number, y: number): HeroPublic {
  return {
    id, owner, name: id, faction: 'dominion', heroClass: 'knight_captain', portrait: 1, x, y, level: 1,
    army: emptyArmy(), inBattle: null, facing: 1,
  };
}

function town(id: string, owner: string | null, x: number, y: number, extra: Partial<TownObj> = {}): TownObj {
  return {
    id, kind: 'town', x, y, name: 'Testburg', faction: 'dominion', owner, buildings: [], builtToday: false,
    garrison: emptyArmy(), available: {}, guildSpells: [], tavernOffers: [], startSite: false, ...extra,
  };
}

function world(objs: WorldObject[], heroes: HeroPublic[], guarded: [number, number][] = []): ActionWorld {
  return {
    playerId: 'me',
    isAlly: (p) => p === 'me' || p === 'friend',
    heroAt: (x, y) => heroes.find((h) => h.x === x && h.y === y),
    visitObjectAt: (x, y) => objs.find((o) => o.x === x && o.y === y),
    guarded: (x, y) => guarded.some(([gx, gy]) => gx === x && gy === y),
  };
}

describe('classifyTarget', () => {
  const monster: MonsterObj = { id: 'o1', kind: 'monster', x: 5, y: 5, creature: 'militia', count: 7 };
  const garrisoned = emptyArmy();
  garrisoned[0] = { creature: 'militia', count: 10 };
  const objs: WorldObject[] = [
    monster,
    { id: 'o2', kind: 'resource', x: 1, y: 1, resource: 'gold', amount: 500 },
    { id: 'o3', kind: 'chest', x: 2, y: 1, gold: 1000, xp: 500 },
    { id: 'o4', kind: 'mine', x: 3, y: 1, resource: 'ore', owner: null },
    { id: 'o5', kind: 'portal', x: 4, y: 1, target: 'o6' },
    town('t1', 'me', 10, 10),
    town('t2', 'friend', 14, 10),
    town('t3', null, 18, 10, { startSite: true }),
    town('t4', null, 22, 10, { garrison: garrisoned }),
    town('t5', 'enemy', 26, 10),
  ];
  const heroes = [hero('h1', 'me', 0, 0), hero('h2', 'me', 7, 0), hero('h3', 'friend', 8, 0), hero('h4', 'enemy', 9, 0)];
  const w = world(objs, heroes, [[4, 4], [6, 6]]);

  it('recognizes hero targets', () => {
    expect(classifyTarget(w, 'h1', 7, 0)).toBe('meet');
    expect(classifyTarget(w, 'h1', 8, 0)).toBe('blocked');
    expect(classifyTarget(w, 'h1', 9, 0)).toBe('attack');
    expect(classifyTarget(w, 'h1', 0, 0)).toBe('move'); // itself
  });

  it('recognizes object interactions', () => {
    expect(classifyTarget(w, 'h1', 5, 5)).toBe('attack');
    expect(classifyTarget(w, 'h1', 1, 1)).toBe('pickup');
    expect(classifyTarget(w, 'h1', 2, 1)).toBe('pickup');
    expect(classifyTarget(w, 'h1', 3, 1)).toBe('visit');
    expect(classifyTarget(w, 'h1', 4, 1)).toBe('enter');
  });

  it('applies the town rules', () => {
    expect(classifyTarget(w, 'h1', 10, 10)).toBe('enter'); // own
    expect(classifyTarget(w, 'h1', 14, 10)).toBe('blocked'); // allied
    expect(classifyTarget(w, 'h1', 18, 10)).toBe('blocked'); // reserved start site
    expect(classifyTarget(w, 'h1', 22, 10)).toBe('attack'); // garrisoned neutral
    expect(classifyTarget(w, 'h1', 26, 10)).toBe('enter'); // empty enemy town: capture
  });

  it('treats guarded tiles as fights and plain tiles as moves', () => {
    expect(classifyTarget(w, 'h1', 4, 4)).toBe('attack');
    expect(classifyTarget(w, 'h1', 12, 3)).toBe('move');
  });

  it('names objects', () => {
    expect(objectName(monster)).toBe('Several Militia');
    expect(objectName(objs[3])).toBe('Ore Pit');
    expect(objectName(objs[5])).toBe('Testburg');
  });
});

describe('terrain labels and geometry', () => {
  it('describes tiles', () => {
    const map = { width: 2, height: 1, terrain: new Uint8Array([0, 2]), obstacles: new Uint8Array([1, 0]), roads: new Uint8Array([0, 1]) };
    expect(terrainLabel(map, 0, 0)).toBe('Forest (Grassland)');
    expect(terrainLabel(map, 1, 0)).toBe('Road (Sand Dunes)');
    expect(terrainLabel(map, 5, 0)).toBe('The edge of the world');
  });

  it('computes step directions clockwise from east', () => {
    expect([stepDir(1, 0), stepDir(1, 1), stepDir(0, 1), stepDir(-1, 1), stepDir(-1, 0), stepDir(-1, -1), stepDir(0, -1), stepDir(1, -1)])
      .toEqual([0, 1, 2, 3, 4, 5, 6, 7]);
  });

  it('splits path costs into days', () => {
    expect(stepDays([100, 200, 1500, 2900, Infinity], 1000, 1400)).toEqual([0, 0, 1, 2, -1]);
  });
});

describe('Camera', () => {
  it('clamps to the map plus margin and centres small maps', () => {
    const c = new Camera();
    c.margin = 1;
    c.setMap(64, 64);
    c.setView(20, 10);
    c.jump(0, 0);
    expect(c.x).toBe(9);
    expect(c.y).toBe(4);
    c.jump(100, 100);
    expect(c.x).toBe(55);
    expect(c.y).toBe(60);
    c.setView(80, 10);
    expect(c.x).toBe(32);
  });

  it('glides towards a target and arrives', () => {
    const c = new Camera();
    c.setMap(64, 64);
    c.setView(20, 12);
    c.jump(20, 20);
    c.glide(24, 22);
    expect(c.isGliding()).toBe(true);
    for (let i = 0; i < 200 && c.isGliding(); i++) c.update(1 / 60);
    expect(c.isGliding()).toBe(false);
    expect(c.x).toBeCloseTo(24, 5);
    expect(c.y).toBeCloseTo(22, 5);
  });

  it('jumps instead of gliding across the world', () => {
    const c = new Camera();
    c.setMap(192, 192);
    c.setView(20, 12);
    c.jump(20, 20);
    c.glide(150, 150);
    expect(c.isGliding()).toBe(false);
    expect(c.x).toBe(150);
  });

  it('panning cancels a glide', () => {
    const c = new Camera();
    c.setMap(64, 64);
    c.setView(20, 12);
    c.jump(30, 30);
    c.glide(34, 30);
    c.panBy(-1, 0);
    expect(c.isGliding()).toBe(false);
    expect(c.x).toBe(29);
  });

  it('accumulates smooth pans and clamps the target', () => {
    const c = new Camera();
    c.setMap(64, 64);
    c.setView(20, 12);
    c.jump(30, 30);
    c.glideBy(2, 0);
    c.glideBy(2, 1);
    for (let i = 0; i < 200; i++) c.update(1 / 60);
    expect(c.x).toBeCloseTo(34, 3);
    expect(c.y).toBeCloseTo(31, 3);
    c.glideBy(500, 0);
    for (let i = 0; i < 300; i++) c.update(1 / 60);
    expect(c.x).toBeCloseTo(64 + 1.5 - 10, 3);
  });
});

describe('HeroWalks', () => {
  const step = Math.min(1000 / WALK_TILES_PER_SEC, WALK_MAX_MS / 3);

  it('interpolates along the path with facing per step', () => {
    const w = new HeroWalks();
    w.enqueue('h1', [5, 5], [[6, 5], [6, 6], [5, 7]], 0, null);
    expect(w.isWalking('h1')).toBe(true);
    w.update(step / 2);
    const p = w.pose('h1')!;
    expect(p.x).toBeCloseTo(5.5);
    expect(p.y).toBeCloseTo(5);
    expect(p.facing).toBe(1);
    expect([p.tileX, p.tileY]).toEqual([6, 5]);
    w.update(step * 2.5);
    expect(w.pose('h1')!.facing).toBe(-1);
    expect(w.pose('h1')!.x).toBeCloseTo(5.5);
    w.update(step * 3 + 1);
    expect(w.isWalking('h1')).toBe(false);
    expect(w.finished).toEqual(['h1']);
  });

  it('appends a path that continues from the queued end', () => {
    const w = new HeroWalks();
    w.enqueue('h1', [0, 0], [[1, 0]], 0, null);
    w.enqueue('h1', [1, 0], [[2, 0]], 10, null);
    expect(w.destination('h1')).toEqual([2, 0]);
    expect(w.remainingMs('h1', 0)).toBeCloseTo(2 * (1000 / WALK_TILES_PER_SEC));
  });

  it('restarts from a different start tile', () => {
    const w = new HeroWalks();
    w.enqueue('h1', [0, 0], [[1, 0]], 0, null);
    w.enqueue('h1', [9, 9], [[9, 8]], 50, null);
    expect(w.pose('h1')!.x).toBe(9);
    expect(w.destination('h1')).toEqual([9, 8]);
  });

  it('caps the duration of long walks', () => {
    const w = new HeroWalks();
    const path: [number, number][] = [];
    for (let i = 1; i <= 40; i++) path.push([i, 0]);
    w.enqueue('h1', [0, 0], path, 0, null);
    expect(w.remainingMs('h1', 0)).toBeCloseTo(WALK_MAX_MS);
  });
});

describe('vision helpers', () => {
  it('builds the alliance group', () => {
    const players = [
      { id: 'a', name: 'A', faction: 'dominion' as const, color: 0, allianceId: 'x', online: true, score: 0 },
      { id: 'b', name: 'B', faction: 'dominion' as const, color: 1, allianceId: 'x', online: true, score: 0 },
      { id: 'c', name: 'C', faction: 'dominion' as const, color: 2, allianceId: null, online: true, score: 0 },
    ];
    expect([...visionGroup('a', 'x', players)].sort()).toEqual(['a', 'b']);
    expect([...visionGroup('c', null, players)]).toEqual(['c']);
  });

  it('computes visible tiles for the group only', () => {
    const vis = computeVision(20, 20, new Set(['me']), [], [{ owner: 'me', x: 5, y: 5, r: 2 }, { owner: 'other', x: 15, y: 15, r: 3 }]);
    expect(vis[5 * 20 + 5]).toBe(1);
    expect(vis[5 * 20 + 7]).toBe(1);
    expect(vis[5 * 20 + 8]).toBe(0);
    expect(vis[15 * 20 + 15]).toBe(0);
  });

  it('enumerates disc tiles like the shared rule', () => {
    const tiles: number[] = [];
    forEachInDisc(10, 10, 0, 0, 1, (i) => tiles.push(i));
    expect(tiles.sort((a, b) => a - b)).toEqual([0, 1, 10, 11]);
  });
});

describe('ExploredView', () => {
  it('reveals immediately when not deferring', () => {
    const v = new ExploredView();
    const bits = newBitset(100);
    v.reset(10, 10, bits);
    bitSet(bits, 12);
    v.sync(bits, false, 0);
    expect(v.isShown(12)).toBe(true);
    expect(v.pendingCount).toBe(0);
  });

  it('defers new tiles and reveals them around the walking hero', () => {
    const v = new ExploredView();
    const bits = newBitset(100);
    v.reset(10, 10, bits);
    bitSet(bits, 0);
    bitSet(bits, 99);
    v.sync(bits, true, 0);
    expect(v.isShown(0)).toBe(false);
    expect(v.pendingCount).toBe(2);
    expect(v.revealDisc(1, 1, 2)).toBe(true);
    expect(v.isShown(0)).toBe(true);
    expect(v.isShown(99)).toBe(false);
    v.flush();
    expect(v.isShown(99)).toBe(true);
    expect(v.pendingCount).toBe(0);
  });

  it('hides tiles that vanish from the store', () => {
    const v = new ExploredView();
    const bits = newBitset(16);
    bitSet(bits, 3);
    v.reset(4, 4, bits);
    expect(v.isShown(3)).toBe(true);
    const none = newBitset(16);
    v.sync(none, false, 0);
    expect(v.isShown(3)).toBe(false);
    expect(bitGet(v.shown, 3)).toBe(false);
  });
});
