// Adventure-map pathfinding (SPEC 2.3, API 3.2): costs identical to rules.stepCost, road preference,
// diagonals and the corner rule, blocked / terminal / guarded tiles, the attack approach onto monsters,
// optimality against a reference Dijkstra, determinism and performance.
import { describe, expect, it } from 'vitest';
import { decodeMap } from '../../shared/grid';
import {
  affordableSteps, buildNavGrid, compareObjectIds, findPath, guardsOf, isGuarded, nearestFreeTile, pathCosts,
} from '../../shared/pathfinding';
import type { NavGrid, Point } from '../../shared/pathfinding';
import { Rng } from '../../shared/rng';
import { stepCost } from '../../shared/rules';
import type { DecodedMap, MonsterObj, TerrainId, WorldObject } from '../../shared/types';
import { OBSTACLE_IDS, TERRAIN_IDS } from '../../shared/types';
import { generateWorld } from '../../shared/worldgen';

// ----- fixtures ------------------------------------------------------------------------------

const T = (t: TerrainId): number => TERRAIN_IDS.indexOf(t);
const MOUNTAIN = OBSTACLE_IDS.indexOf('mountain');

function blankMap(w: number, h: number, terrain: TerrainId = 'grass'): DecodedMap {
  return {
    width: w, height: h,
    terrain: new Uint8Array(w * h).fill(T(terrain)),
    obstacles: new Uint8Array(w * h),
    roads: new Uint8Array(w * h),
  };
}

/** Builds a map from rows of characters: '.' grass, 's' sand, 'w' water, '#' mountain, '=' grass road. */
function mapFrom(rows: string[]): DecodedMap {
  const m = blankMap(rows[0].length, rows.length);
  rows.forEach((row, y) => {
    for (let x = 0; x < row.length; x++) {
      const i = y * m.width + x;
      const c = row[x];
      if (c === 's') m.terrain[i] = T('sand');
      else if (c === 'w') m.terrain[i] = T('water');
      else if (c === '#') m.obstacles[i] = MOUNTAIN;
      else if (c === '=') m.roads[i] = 1;
    }
  });
  return m;
}

function nav(map: DecodedMap, objects: WorldObject[] = [], heroes: { id: string; x: number; y: number }[] = [], pf = 0, self: string | null = null): NavGrid {
  return buildNavGrid(map, objects, heroes, { selfHeroId: self, pathfindingPct: pf });
}

function monster(id: string, x: number, y: number): MonsterObj {
  return { id, kind: 'monster', x, y, creature: 'brigand', count: 10 };
}

function total(n: NavGrid, from: Point, path: Point[]): number {
  const c = pathCosts(n, from, path);
  return c.length === 0 ? 0 : c[c.length - 1];
}

/** Reference Dijkstra with the SPEC rules (terminal tiles are never expanded, except the start). */
function dijkstra(n: NavGrid, from: Point, to: Point): number {
  const w = n.width;
  const size = w * n.height;
  const dist = new Float64Array(size).fill(Infinity);
  const done = new Uint8Array(size);
  const start = from.y * w + from.x;
  const goal = to.y * w + to.x;
  if (n.blocked[goal]) return Infinity;
  dist[start] = 0;
  for (;;) {
    let u = -1;
    let best = Infinity;
    for (let i = 0; i < size; i++) {
      if (!done[i] && dist[i] < best) {
        best = dist[i];
        u = i;
      }
    }
    if (u < 0) return Infinity;
    if (u === goal) return dist[u];
    done[u] = 1;
    if (u !== start && n.terminal[u]) continue;
    const ux = u % w;
    const uy = (u - ux) / w;
    for (let dy = -1; dy <= 1; dy++) {
      for (let dx = -1; dx <= 1; dx++) {
        if (dx === 0 && dy === 0) continue;
        const vx = ux + dx;
        const vy = uy + dy;
        if (vx < 0 || vy < 0 || vx >= w || vy >= n.height) continue;
        const v = vy * w + vx;
        if (n.blocked[v]) continue;
        const c = stepCost(n.map, u, v, n.pathfindingPct);
        if (c > 0 && dist[u] + c < dist[v]) dist[v] = dist[u] + c;
      }
    }
  }
}

function randomMap(rng: Rng, w: number, h: number): DecodedMap {
  const m = blankMap(w, h);
  const land: TerrainId[] = ['grass', 'dirt', 'sand', 'snow', 'swamp', 'rough', 'lava'];
  for (let i = 0; i < w * h; i++) {
    m.terrain[i] = T(rng.pick(land));
    const r = rng.next();
    if (r < 0.2) m.obstacles[i] = 1 + rng.int(0, 2);
    else if (r < 0.24) m.terrain[i] = T('water');
    if (rng.chance(0.15)) m.roads[i] = 1;
  }
  return m;
}

function median(xs: number[]): number {
  const s = [...xs].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

// ----- nav grid ------------------------------------------------------------------------------------

describe('buildNavGrid', () => {
  it('marks blocked, terminal and guarded tiles (SPEC 2.3)', () => {
    const map = mapFrom([
      '..........',
      '..#.......',
      '......w...',
      '..........',
      '..........',
      '..........',
    ]);
    const objects: WorldObject[] = [
      { id: 'o1', kind: 'mine', x: 8, y: 4, resource: 'gold', owner: null },
      monster('o2', 4, 4),
      { id: 'o3', kind: 'chest', x: 1, y: 4, gold: 500, xp: 500 },
    ];
    const n = nav(map, objects, [{ id: 'h1', x: 0, y: 0 }, { id: 'h2', x: 9, y: 0 }], 0, 'h1');
    const at = (x: number, y: number): number => y * 10 + x;
    expect(n.blocked[at(2, 1)]).toBe(1); // obstacle
    expect(n.blocked[at(6, 2)]).toBe(1); // water
    expect([n.blocked[at(7, 4)], n.blocked[at(7, 3)], n.blocked[at(8, 3)]]).toEqual([1, 1, 1]); // mine footprint
    expect(n.blocked[at(8, 4)]).toBe(0);
    expect(n.terminal[at(8, 4)]).toBe(1); // visit tile
    expect(n.terminal[at(1, 4)]).toBe(1);
    expect(n.terminal[at(4, 4)]).toBe(1); // monster
    for (const [x, y] of [[3, 3], [4, 3], [5, 3], [3, 4], [5, 4], [3, 5], [4, 5], [5, 5]]) {
      expect(n.terminal[at(x, y)]).toBe(1);
      expect(isGuarded(n, x, y)).toBe(true);
    }
    expect(isGuarded(n, 4, 4)).toBe(false); // the monster tile itself is not "guarded"
    expect(isGuarded(n, 6, 4)).toBe(false);
    expect(isGuarded(n, -1, 0)).toBe(false);
    expect(n.terminal[at(9, 0)]).toBe(1); // other hero
    expect(n.terminal[at(0, 0)]).toBe(0); // the moving hero itself
  });
});

// ----- findPath ------------------------------------------------------------------------------------

describe('findPath', () => {
  it('returns [] for the start tile and null for blocked or unreachable targets', () => {
    const map = mapFrom([
      '.....',
      '.###.',
      '.#.#.',
      '.###.',
      '....w',
    ]);
    const n = nav(map);
    expect(findPath(n, { x: 0, y: 0 }, { x: 0, y: 0 })).toEqual([]);
    expect(findPath(n, { x: 0, y: 0 }, { x: 1, y: 1 })).toBeNull(); // obstacle
    expect(findPath(n, { x: 0, y: 0 }, { x: 4, y: 4 })).toBeNull(); // water
    expect(findPath(n, { x: 0, y: 0 }, { x: 2, y: 2 })).toBeNull(); // enclosed
    expect(findPath(n, { x: 0, y: 0 }, { x: 9, y: 9 })).toBeNull(); // out of bounds
    expect(findPath(n, { x: 0, y: 0 }, { x: 1.5, y: 0 })).toBeNull();
  });

  it('excludes the start, includes the target and charges stepCost', () => {
    const n = nav(blankMap(8, 8));
    const p = findPath(n, { x: 0, y: 0 }, { x: 3, y: 0 });
    expect(p).toEqual([{ x: 1, y: 0 }, { x: 2, y: 0 }, { x: 3, y: 0 }]);
    expect(pathCosts(n, { x: 0, y: 0 }, p as Point[])).toEqual([100, 200, 300]);
    const d = findPath(n, { x: 0, y: 0 }, { x: 3, y: 3 }) as Point[];
    expect(d).toHaveLength(3);
    expect(total(n, { x: 0, y: 0 }, d)).toBe(3 * 141);
    // Knight-move: one diagonal + one straight step.
    expect(total(n, { x: 0, y: 0 }, findPath(n, { x: 0, y: 0 }, { x: 2, y: 1 }) as Point[])).toBe(241);
  });

  it('prefers a longer road over rough ground when it is cheaper', () => {
    const map = mapFrom([
      '=======',
      '=sssss=',
      '=sssss=',
    ]);
    const n = nav(map);
    const p = findPath(n, { x: 0, y: 2 }, { x: 6, y: 2 }) as Point[];
    // Straight across the sand: 5 * 150 + 100 = 850. Along the road (two diagonal road steps): 618.
    expect(total(n, { x: 0, y: 2 }, p)).toBe(70 + 99 + 4 * 70 + 99 + 70);
    expect(total(n, { x: 0, y: 2 }, p)).toBe(dijkstra(n, { x: 0, y: 2 }, { x: 6, y: 2 }));
    expect(p.some((q) => q.y === 0)).toBe(true);
  });

  it('applies the pathfinding percentage', () => {
    const map = mapFrom(['ssss']);
    expect(total(nav(map, [], [], 0), { x: 0, y: 0 }, findPath(nav(map, [], [], 0), { x: 0, y: 0 }, { x: 3, y: 0 }) as Point[])).toBe(450);
    const n50 = nav(map, [], [], 50);
    expect(total(n50, { x: 0, y: 0 }, findPath(n50, { x: 0, y: 0 }, { x: 3, y: 0 }) as Point[])).toBe(375);
  });

  it('never cuts a corner between two impassable tiles', () => {
    const map = mapFrom([
      '.#...',
      '#....',
      '.....',
    ]);
    const n = nav(map);
    // (0,0) is sealed: its only diagonal exit passes between (1,0) and (0,1).
    expect(findPath(n, { x: 0, y: 0 }, { x: 2, y: 2 })).toBeNull();
    expect(findPath(n, { x: 2, y: 2 }, { x: 0, y: 0 })).toBeNull();
    const open = mapFrom([
      '.#...',
      '.....',
    ]);
    const p = findPath(nav(open), { x: 0, y: 0 }, { x: 1, y: 1 });
    expect(p).toEqual([{ x: 1, y: 1 }]); // one blocked neighbor allows the diagonal
  });

  it('ends paths on terminal tiles but never passes through them', () => {
    const map = mapFrom([
      '#####',
      '.....',
      '#####',
    ]);
    const chest: WorldObject = { id: 'o1', kind: 'chest', x: 2, y: 1, gold: 1, xp: 1 };
    const n = nav(map, [chest]);
    expect(findPath(n, { x: 0, y: 1 }, { x: 2, y: 1 })).toEqual([{ x: 1, y: 1 }, { x: 2, y: 1 }]);
    expect(findPath(n, { x: 0, y: 1 }, { x: 4, y: 1 })).toBeNull();
    const withHero = nav(map, [], [{ id: 'h2', x: 2, y: 1 }]);
    expect(findPath(withHero, { x: 0, y: 1 }, { x: 4, y: 1 })).toBeNull();
    expect(findPath(withHero, { x: 0, y: 1 }, { x: 2, y: 1 })).not.toBeNull();
  });

  it('treats guarded tiles as terminal, with the attack approach onto the monster', () => {
    const map = mapFrom([
      '#######',
      '.......',
      '#######',
    ]);
    const n = nav(map, [monster('o1', 4, 1)]);
    // Into the zone of control: allowed as the last tile.
    expect(findPath(n, { x: 0, y: 1 }, { x: 3, y: 1 })).toEqual([{ x: 1, y: 1 }, { x: 2, y: 1 }, { x: 3, y: 1 }]);
    // Attack: the monster tile is reachable through its own guarded tile.
    expect(findPath(n, { x: 0, y: 1 }, { x: 4, y: 1 })).toEqual([{ x: 1, y: 1 }, { x: 2, y: 1 }, { x: 3, y: 1 }, { x: 4, y: 1 }]);
    // Beyond the monster: blocked by its zone of control.
    expect(findPath(n, { x: 0, y: 1 }, { x: 6, y: 1 })).toBeNull();
    // The start tile is always expandable, even inside a zone of control.
    expect(findPath(n, { x: 3, y: 1 }, { x: 0, y: 1 })).toEqual([{ x: 2, y: 1 }, { x: 1, y: 1 }, { x: 0, y: 1 }]);
  });

  it('does not use the attack approach through occupied tiles or toward other targets', () => {
    const map = mapFrom([
      '#########',
      '.........',
      '#########',
    ]);
    // Two monsters: the second sits behind the first one's zone of control.
    const n = nav(map, [monster('o1', 3, 1), monster('o2', 6, 1)]);
    expect(findPath(n, { x: 0, y: 1 }, { x: 6, y: 1 })).toBeNull();
    // A chest on the approach tile blocks the attack.
    const chest: WorldObject = { id: 'o3', kind: 'chest', x: 2, y: 1, gold: 1, xp: 1 };
    const n2 = nav(map, [monster('o1', 3, 1), chest]);
    expect(findPath(n2, { x: 0, y: 1 }, { x: 3, y: 1 })).toBeNull();
  });

  it('matches a reference Dijkstra on random maps', () => {
    const rng = new Rng(2024);
    for (let k = 0; k < 6; k++) {
      const map = randomMap(rng, 24, 24);
      const objects: WorldObject[] = [];
      for (let m = 0; m < 6; m++) objects.push(monster(`o${m + 1}`, rng.int(0, 23), rng.int(0, 23)));
      for (const pf of [0, 50]) {
        const n = nav(map, objects, [], pf);
        for (let q = 0; q < 12; q++) {
          const from = { x: rng.int(0, 23), y: rng.int(0, 23) };
          const to = { x: rng.int(0, 23), y: rng.int(0, 23) };
          if (n.blocked[from.y * 24 + from.x] || (from.x === to.x && from.y === to.y)) continue;
          const ref = dijkstra(n, from, to);
          const p = findPath(n, from, to);
          if (n.monster[to.y * 24 + to.x]) continue; // the attack approach is an intentional extension
          if (ref === Infinity) {
            expect(p).toBeNull();
          } else {
            expect(p).not.toBeNull();
            const costs = pathCosts(n, from, p as Point[]);
            expect(costs[costs.length - 1]).toBe(ref);
            // Never passes through a terminal tile.
            for (const s of (p as Point[]).slice(0, -1)) expect(n.terminal[s.y * 24 + s.x]).toBe(0);
          }
        }
      }
    }
  });

  it('is deterministic', () => {
    const rng = new Rng(7);
    const map = randomMap(rng, 40, 40);
    for (let i = 0; i < map.obstacles.length; i++) if (map.obstacles[i] && rng.chance(0.5)) map.obstacles[i] = 0;
    for (const i of [1 * 40 + 1, 37 * 40 + 38]) {
      map.obstacles[i] = 0;
      map.terrain[i] = T('grass');
    }
    const a = findPath(nav(map), { x: 1, y: 1 }, { x: 38, y: 37 });
    expect(a).not.toBeNull();
    findPath(nav(map), { x: 30, y: 2 }, { x: 3, y: 30 }); // unrelated search in between (shared scratch buffers)
    const b = findPath(nav(map), { x: 1, y: 1 }, { x: 38, y: 37 });
    expect(a).toEqual(b);
  });
});

// ----- cost helpers --------------------------------------------------------------------------------------

describe('pathCosts and affordableSteps', () => {
  it('accumulates step costs and marks impossible steps as Infinity', () => {
    const map = mapFrom(['.=.', '.=#']);
    const n = nav(map);
    const costs = pathCosts(n, { x: 0, y: 0 }, [{ x: 1, y: 0 }, { x: 1, y: 1 }, { x: 2, y: 1 }, { x: 2, y: 0 }]);
    expect(costs).toEqual([100, 170, Infinity, Infinity]);
    expect(pathCosts(n, { x: 0, y: 0 }, [{ x: 2, y: 0 }])).toEqual([Infinity]); // not adjacent
    expect(pathCosts(n, { x: 0, y: 0 }, [])).toEqual([]);
    expect(affordableSteps([100, 170, 320], 169)).toBe(1);
    expect(affordableSteps([100, 170, 320], 170)).toBe(2);
    expect(affordableSteps([100, 170, 320], 5000)).toBe(3);
    expect(affordableSteps([100, Infinity], 5000)).toBe(1);
    expect(affordableSteps([], 10)).toBe(0);
  });
});

// ----- guards and free tiles ---------------------------------------------------------------------------------

describe('guards and free tiles', () => {
  it('lists the guarding monsters of a tile, lowest id first', () => {
    const objects: WorldObject[] = [monster('o10', 5, 5), monster('o2', 6, 6), monster('o3', 8, 8), { id: 'o4', kind: 'chest', x: 5, y: 6, gold: 1, xp: 1 }];
    expect(guardsOf(objects, 5, 6).map((m) => m.id)).toEqual(['o2', 'o10']);
    expect(guardsOf(objects, 5, 5).map((m) => m.id)).toEqual(['o2']); // a monster does not guard its own tile
    expect(guardsOf(objects, 0, 0)).toEqual([]);
    expect(['o10', 'o2', 'o1'].sort(compareObjectIds)).toEqual(['o1', 'o2', 'o10']);
  });

  it('finds the nearest free tile deterministically', () => {
    const map = mapFrom([
      '.....',
      '.#...',
      '.....',
    ]);
    const n = nav(map, [{ id: 'o1', kind: 'chest', x: 2, y: 1, gold: 1, xp: 1 }, monster('o2', 4, 0)], [{ id: 'h9', x: 2, y: 2 }]);
    expect(nearestFreeTile(n, 0, 0, 2)).toEqual({ x: 0, y: 0 });
    expect(nearestFreeTile(n, 2, 1, 2)).toEqual({ x: 2, y: 0 }); // ring 1, Euclidean 1, lowest index
    expect(nearestFreeTile(n, 4, 0, 0)).toBeNull(); // the monster's own tile is occupied
    expect(nearestFreeTile(n, 4, 0, 1)).toBeNull(); // neighbors are guarded
    expect(nearestFreeTile(n, 4, 0, 1, { allowGuarded: true })).toEqual({ x: 3, y: 0 });
    expect(nearestFreeTile(n, 4, 0, 2)).toEqual({ x: 2, y: 0 });
  });
});

// ----- performance ---------------------------------------------------------------------------------------------

describe('performance', () => {
  function longestPathTime(size: number): { ms: number; length: number } {
    const world = generateWorld({ seed: 4242, size });
    const map = decodeMap(world.map);
    // Monsters are left out so the search crosses the whole map (worst case for the open set).
    const objects = world.objects.filter((o) => o.kind !== 'monster');
    const n = nav(map, objects);
    const starts = world.startTownIds.map((id) => world.objects.find((o) => o.id === id) as WorldObject);
    let best: [Point, Point] = [starts[0], starts[1]];
    let bd = -1;
    for (const a of starts) {
      for (const b of starts) {
        const d = Math.abs(a.x - b.x) + Math.abs(a.y - b.y);
        if (d > bd) {
          bd = d;
          best = [a, b];
        }
      }
    }
    const from = { x: best[0].x, y: best[0].y };
    const to = { x: best[1].x, y: best[1].y };
    let path: Point[] | null = null;
    for (let i = 0; i < 3; i++) path = findPath(n, from, to); // warm-up
    const times: number[] = [];
    for (let i = 0; i < 7; i++) {
      const t0 = performance.now();
      path = findPath(n, from, to);
      times.push(performance.now() - t0);
    }
    expect(path).not.toBeNull();
    return { ms: median(times), length: (path as Point[]).length };
  }

  it('finds a long path on a 96x96 world in < 5 ms', () => {
    const r = longestPathTime(96);
    expect(r.length).toBeGreaterThan(60);
    expect(r.ms).toBeLessThan(5);
  });

  it('finds a long path on a 192x192 world in < 25 ms', () => {
    const r = longestPathTime(192);
    expect(r.length).toBeGreaterThan(120);
    expect(r.ms).toBeLessThan(25);
  });
});

// ----- review hardening ---------------------------------------------------------------------------------------

describe('attack approach targets exactly the clicked monster (review hardening)', () => {
  /** The monster a hero stepping onto (x,y) would fight (SPEC 2.3: lowest object id among the guards). */
  const fightAt = (objects: WorldObject[], p: Point): string | null => guardsOf(objects, p.x, p.y)[0]?.id ?? null;

  it('never approaches through a tile whose lowest-id guard is another monster', () => {
    // L (o1) and T (o2) share the zone-of-control column x = 5. Approaching T through (5,1) is cheaper,
    // but stepping there starts a fight with L (lower id). The path must use an approach tile of T only.
    const objects: WorldObject[] = [monster('o1', 4, 2), monster('o2', 6, 2)];
    const n = nav(blankMap(9, 5), objects);
    const p = findPath(n, { x: 0, y: 2 }, { x: 6, y: 2 }) as Point[];
    expect(p).not.toBeNull();
    expect(p[p.length - 1]).toEqual({ x: 6, y: 2 });
    expect(fightAt(objects, p[p.length - 2])).toBe('o2');
    for (const s of p.slice(0, -2)) expect(n.terminal[s.y * 9 + s.x]).toBe(0);
    // When the target has the lower id, the shared tiles are legitimate approaches.
    const swapped: WorldObject[] = [monster('o2', 4, 2), monster('o1', 6, 2)];
    const q = findPath(nav(blankMap(9, 5), swapped), { x: 0, y: 2 }, { x: 6, y: 2 }) as Point[];
    expect(fightAt(swapped, q[q.length - 2])).toBe('o1');
    expect(total(nav(blankMap(9, 5), swapped), { x: 0, y: 2 }, q)).toBeLessThan(total(n, { x: 0, y: 2 }, p));
  });

  it('reports the target unreachable when its only approach is owned by a lower-id guard', () => {
    const map = mapFrom([
      '.......',
      '##.####',
      '##.####',
    ]);
    // T sits in a dead end below (2,1); L (lower id) also guards (2,1).
    const blocked: WorldObject[] = [monster('o1', 3, 0), monster('o2', 2, 2)];
    expect(findPath(nav(map, blocked), { x: 0, y: 0 }, { x: 2, y: 2 })).toBeNull();
    // Ids compare numerically ('o9' < 'o10'), exactly like guardsOf.
    const numeric: WorldObject[] = [monster('o10', 3, 0), monster('o9', 2, 2)];
    expect(findPath(nav(map, numeric), { x: 0, y: 0 }, { x: 2, y: 2 })).toEqual([{ x: 1, y: 0 }, { x: 2, y: 1 }, { x: 2, y: 2 }]);
    // The guard L itself stays attackable.
    expect(findPath(nav(map, blocked), { x: 0, y: 0 }, { x: 3, y: 0 })).not.toBeNull();
  });
});

describe('attack approach against a reference Dijkstra (review hardening)', () => {
  /** Reference with the approach rule derived from guardsOf (independent of NavGrid.primaryGuard). */
  function dijkstraAttack(n: NavGrid, objects: WorldObject[], from: Point, to: Point): number {
    const w = n.width;
    const size = w * n.height;
    const dist = new Float64Array(size).fill(Infinity);
    const done = new Uint8Array(size);
    const start = from.y * w + from.x;
    const goal = to.y * w + to.x;
    dist[start] = 0;
    for (;;) {
      let u = -1;
      let best = Infinity;
      for (let i = 0; i < size; i++) {
        if (!done[i] && dist[i] < best) {
          best = dist[i];
          u = i;
        }
      }
      if (u < 0) return Infinity;
      if (u === goal) return dist[u];
      done[u] = 1;
      const ux = u % w;
      const uy = (u - ux) / w;
      let onlyGoal = false;
      if (u !== start && n.terminal[u]) {
        const fight = guardsOf(objects, ux, uy)[0];
        if (n.occupied[u] || !fight || fight.x !== to.x || fight.y !== to.y) continue;
        onlyGoal = true;
      }
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const vx = ux + dx;
          const vy = uy + dy;
          if (vx < 0 || vy < 0 || vx >= w || vy >= n.height) continue;
          const v = vy * w + vx;
          if (n.blocked[v] || (onlyGoal && v !== goal)) continue;
          // Corner rule as in the nav grid: object footprints count as impassable.
          if (dx !== 0 && dy !== 0 && n.blocked[uy * w + vx] && n.blocked[vy * w + ux]) continue;
          const c = stepCost(n.map, u, v, n.pathfindingPct);
          if (c > 0 && dist[u] + c < dist[v]) dist[v] = dist[u] + c;
        }
      }
    }
  }

  it('finds optimal attack paths that always end in a fight with the target', () => {
    const rng = new Rng(4040);
    let compared = 0;
    for (let k = 0; k < 8; k++) {
      const map = randomMap(rng, 22, 22);
      const objects: WorldObject[] = [];
      const used = new Set<number>();
      // Ids deliberately out of spatial order and crossing the o9/o10 boundary; objects never share a tile.
      for (const id of [12, 3, 9, 10, 1, 7, 14, 2, 11, 5, 8, 13, 4, 6]) {
        let x = rng.int(0, 21);
        let y = rng.int(0, 21);
        while (used.has(y * 22 + x)) {
          x = rng.int(0, 21);
          y = rng.int(0, 21);
        }
        used.add(y * 22 + x);
        objects.push(monster(`o${id}`, x, y));
      }
      const n = nav(map, objects);
      for (let q = 0; q < 20; q++) {
        const from = { x: rng.int(0, 21), y: rng.int(0, 21) };
        const target = rng.pick(objects) as MonsterObj;
        if (n.blocked[from.y * 22 + from.x] || (from.x === target.x && from.y === target.y)) continue;
        const ref = dijkstraAttack(n, objects, from, target);
        const p = findPath(n, from, target);
        if (ref === Infinity) {
          expect(p).toBeNull();
          continue;
        }
        compared++;
        expect(p).not.toBeNull();
        const path = p as Point[];
        expect(total(n, from, path)).toBe(ref);
        if (path.length >= 2) {
          const approach = path[path.length - 2];
          expect(guardsOf(objects, approach.x, approach.y)[0]?.id).toBe(target.id);
          for (const s of path.slice(0, -2)) expect(n.terminal[s.y * 22 + s.x]).toBe(0);
        }
      }
    }
    expect(compared).toBeGreaterThan(20);
  });
});

describe('nearestFreeTile bounds (review hardening)', () => {
  /** Reference: scan every tile, order by Chebyshev ring, then Euclidean distance, then index. */
  function reference(n: NavGrid, x: number, y: number, maxRadius: number, allowGuarded: boolean): Point | null {
    let best: [number, number, number] | null = null;
    for (let i = 0; i < n.width * n.height; i++) {
      if (n.blocked[i] || n.occupied[i] || (!allowGuarded && n.guarded[i])) continue;
      const dx = (i % n.width) - x;
      const dy = Math.floor(i / n.width) - y;
      const ring = Math.max(Math.abs(dx), Math.abs(dy));
      if (ring > maxRadius) continue;
      const key: [number, number, number] = [ring, dx * dx + dy * dy, i];
      if (!best || key[0] < best[0] || (key[0] === best[0] && (key[1] < best[1] || (key[1] === best[1] && key[2] < best[2])))) best = key;
    }
    return best ? { x: best[2] % n.width, y: Math.floor(best[2] / n.width) } : null;
  }

  it('returns null promptly for an unbounded radius when nothing is free', () => {
    const n = nav(blankMap(30, 30, 'water'));
    const t0 = performance.now();
    expect(nearestFreeTile(n, 5, 5, Number.POSITIVE_INFINITY)).toBeNull();
    expect(nearestFreeTile(n, 5, 5, Number.NaN)).toBeNull();
    expect(performance.now() - t0).toBeLessThan(500);
  });

  it('finds a far tile with an unbounded radius and respects finite radii', () => {
    const m = blankMap(120, 120, 'water');
    m.terrain[119 * 120 + 119] = T('grass');
    const n = nav(m);
    expect(nearestFreeTile(n, 0, 0, Number.POSITIVE_INFINITY)).toEqual({ x: 119, y: 119 });
    expect(nearestFreeTile(n, 0, 0, 118)).toBeNull();
    expect(nearestFreeTile(n, -5, -5, Number.POSITIVE_INFINITY)).toEqual({ x: 119, y: 119 });
  });

  it('matches a brute-force reference on random maps', () => {
    const rng = new Rng(99);
    for (let k = 0; k < 8; k++) {
      const map = randomMap(rng, 20, 16);
      const objects: WorldObject[] = [];
      for (let m = 0; m < 5; m++) objects.push(monster(`o${m + 1}`, rng.int(0, 19), rng.int(0, 15)));
      const heroes = [{ id: 'h1', x: rng.int(0, 19), y: rng.int(0, 15) }];
      const n = nav(map, objects, heroes);
      for (let q = 0; q < 25; q++) {
        const x = rng.int(-3, 22);
        const y = rng.int(-3, 18);
        const r = rng.int(0, 6);
        const allow = rng.chance(0.5);
        expect(nearestFreeTile(n, x, y, r, { allowGuarded: allow })).toEqual(reference(n, x, y, r, allow));
      }
    }
  });
});
