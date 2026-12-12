// =============================================================================
// Banners of Aethra — adventure-map pathfinding (agent: world-rules).
//
// A* over the 8-neighborhood with exactly the step costs of rules.stepCost (roads, terrain,
// Pathfinding skill, diagonal factor, corner rule). Used by the client for path previews and by the
// server to validate/execute moves, so both always agree.
//
// Passability (SPEC 2.3):
//   blocked  — water, obstacles, object footprint tiles (and everything outside the map);
//   terminal — may be the LAST tile of a path but is never passed through: object visit tiles, tiles
//              with other heroes, monster tiles, and guarded tiles (8-neighborhood of a monster);
//   the start tile is always expandable.
// Attack approach: when the target is a monster tile, the path may step onto it from an adjacent tile
// that is terminal only because it is guarded (the server walk stops on that guarded tile and starts
// the battle there anyway). Without this, distant monsters could never be targeted. The approach tile
// must be one whose battle is against the target itself — the target is its lowest-id guard (SPEC 2.3)
// — so clicking a monster never leads into a fight with a different one.
// =============================================================================
import type { DecodedMap, MonsterObj, WorldObject } from './types';
import { TERRAIN_IDS } from './types';
import { ROAD_COST } from './constants';
import { footprintTiles } from './grid';
import { diagonalCost, stepCost, terrainStepCost } from './rules';

export interface NavGrid {
  width: number;
  height: number;
  map: DecodedMap;
  /** 1 = impassable: water, obstacles, object footprint tiles. */
  blocked: Uint8Array;
  /** 1 = may only end a path: visit tiles, other heroes, monsters, guarded tiles. */
  terminal: Uint8Array;
  pathfindingPct: number;
  /** 1 = in a monster's zone of control (8-neighborhood of a monster object, the monster tile excluded). */
  guarded: Uint8Array;
  /** Tile index of the monster a hero entering this tile must fight — the lowest object id among the
   *  monsters on its 8 neighbors (same order as guardsOf) — or -1 when the tile is not guarded. */
  primaryGuard: Int32Array;
  /** 1 = visit tile of a monster object. */
  monster: Uint8Array;
  /** 1 = object visit tile or tile holding another hero (terminal regardless of guards). */
  occupied: Uint8Array;
  /** Road-less orthogonal cost of entering each tile (0 = impassable terrain or obstacle). */
  orthoCost: Uint16Array;
  /** Road-less diagonal cost of entering each tile. */
  diagCost: Uint16Array;
}

export interface Point {
  x: number;
  y: number;
}

const DX = [1, -1, 0, 0, 1, 1, -1, -1];
const DY = [0, 0, 1, -1, 1, -1, 1, -1];

/** Builds the navigation grid for one moving hero (`selfHeroId` is not an obstacle for itself). */
export function buildNavGrid(
  map: DecodedMap,
  objects: Iterable<WorldObject>,
  heroes: Iterable<{ id: string; x: number; y: number }>,
  opts: { selfHeroId: string | null; pathfindingPct: number },
): NavGrid {
  const w = map.width;
  const h = map.height;
  const n = w * h;
  const blocked = new Uint8Array(n);
  const terminal = new Uint8Array(n);
  const guarded = new Uint8Array(n);
  const monster = new Uint8Array(n);
  const occupied = new Uint8Array(n);
  const primaryGuard = new Int32Array(n).fill(-1);
  const orthoCost = new Uint16Array(n);
  const diagCost = new Uint16Array(n);
  const monsters: MonsterObj[] = [];

  const terrainCost = TERRAIN_IDS.map((t) => terrainStepCost(t, opts.pathfindingPct));
  for (let i = 0; i < n; i++) {
    const c = map.obstacles[i] === 0 ? terrainCost[map.terrain[i]] ?? 0 : 0;
    orthoCost[i] = c;
    diagCost[i] = diagonalCost(c);
    if (c === 0) blocked[i] = 1;
  }

  for (const o of objects) {
    for (const [fx, fy] of footprintTiles(o)) {
      if (fx >= 0 && fy >= 0 && fx < w && fy < h) blocked[fy * w + fx] = 1;
    }
    if (o.x < 0 || o.y < 0 || o.x >= w || o.y >= h) continue;
    occupied[o.y * w + o.x] = 1;
    if (o.kind !== 'monster') continue;
    monster[o.y * w + o.x] = 1;
    monsters.push(o);
  }
  // Highest id first, so on shared tiles the lowest id is written last and wins.
  monsters.sort((a, b) => compareObjectIds(b.id, a.id));
  for (const m of monsters) {
    for (let dy = -1; dy <= 1; dy++) {
      for (let dx = -1; dx <= 1; dx++) {
        if (dx === 0 && dy === 0) continue;
        const x = m.x + dx;
        const y = m.y + dy;
        if (x < 0 || y < 0 || x >= w || y >= h) continue;
        guarded[y * w + x] = 1;
        primaryGuard[y * w + x] = m.y * w + m.x;
      }
    }
  }
  for (const hero of heroes) {
    if (hero.id === opts.selfHeroId) continue;
    if (hero.x >= 0 && hero.y >= 0 && hero.x < w && hero.y < h) occupied[hero.y * w + hero.x] = 1;
  }
  for (let i = 0; i < n; i++) terminal[i] = occupied[i] | guarded[i];

  return {
    width: w, height: h, map, blocked, terminal, pathfindingPct: opts.pathfindingPct,
    guarded, primaryGuard, monster, occupied, orthoCost, diagCost,
  };
}

// ----- Scratch buffers (module level, reused between searches; searches are not re-entrant) -----

let scratchSize = 0;
let gScore = new Int32Array(0);
let parent = new Int32Array(0);
let seenStamp = new Uint32Array(0);
let closedStamp = new Uint32Array(0);
let stampCounter = 0;
let heapNodes = new Int32Array(1024);
let heapKeys = new Float64Array(1024);
let heapLen = 0;

function prepareScratch(n: number): number {
  if (n > scratchSize) {
    scratchSize = n;
    gScore = new Int32Array(n);
    parent = new Int32Array(n);
    seenStamp = new Uint32Array(n);
    closedStamp = new Uint32Array(n);
    stampCounter = 0;
  }
  stampCounter++;
  if (stampCounter >= 0xffffffff) {
    seenStamp.fill(0);
    closedStamp.fill(0);
    stampCounter = 1;
  }
  heapLen = 0;
  return stampCounter;
}

// Binary min-heap ordered by (key, node). key = f * 65536 + h (h < 65536 for maps up to 256 tiles),
// so ties on f prefer the node closer to the goal, then the lower tile index: a total, deterministic order.
function heapPush(node: number, key: number): void {
  if (heapLen === heapNodes.length) {
    const nn = new Int32Array(heapLen * 2);
    nn.set(heapNodes);
    heapNodes = nn;
    const nk = new Float64Array(heapLen * 2);
    nk.set(heapKeys);
    heapKeys = nk;
  }
  let i = heapLen++;
  while (i > 0) {
    const p = (i - 1) >> 1;
    const pk = heapKeys[p];
    if (pk < key || (pk === key && heapNodes[p] < node)) break;
    heapNodes[i] = heapNodes[p];
    heapKeys[i] = pk;
    i = p;
  }
  heapNodes[i] = node;
  heapKeys[i] = key;
}

function heapPop(): number {
  const top = heapNodes[0];
  heapLen--;
  if (heapLen === 0) return top;
  const node = heapNodes[heapLen];
  const key = heapKeys[heapLen];
  let i = 0;
  for (;;) {
    let c = 2 * i + 1;
    if (c >= heapLen) break;
    let ck = heapKeys[c];
    let cn = heapNodes[c];
    const r = c + 1;
    if (r < heapLen) {
      const rk = heapKeys[r];
      const rn = heapNodes[r];
      if (rk < ck || (rk === ck && rn < cn)) {
        c = r;
        ck = rk;
        cn = rn;
      }
    }
    if (key < ck || (key === ck && node < cn)) break;
    heapNodes[i] = cn;
    heapKeys[i] = ck;
    i = c;
  }
  heapNodes[i] = node;
  heapKeys[i] = key;
  return top;
}

/** Diagonal road step cost (round(70 * 1.41) = 99): the cheapest possible diagonal step. */
const ROAD_DIAG_COST = diagonalCost(ROAD_COST);
/** Octile heuristic scaled to the cheapest steps: 70 per straight step + 29 extra per diagonal step.
 *  Consistent (never decreases faster than the cheapest step costs), hence A* stays optimal. */
const HEUR_DIAG_EXTRA = ROAD_DIAG_COST - ROAD_COST;

function heuristic(ax: number, ay: number, bx: number, by: number): number {
  const dx = ax > bx ? ax - bx : bx - ax;
  const dy = ay > by ? ay - by : by - ay;
  return dx > dy ? ROAD_COST * dx + HEUR_DIAG_EXTRA * dy : ROAD_COST * dy + HEUR_DIAG_EXTRA * dx;
}

/**
 * Cheapest path from `from` to `to` (excluding the start tile, including the target), or null when
 * unreachable. `from === to` gives []. Deterministic for identical inputs.
 */
export function findPath(nav: NavGrid, from: Point, to: Point): Point[] | null {
  const w = nav.width;
  const h = nav.height;
  if (!inGrid(nav, from.x, from.y) || !inGrid(nav, to.x, to.y)) return null;
  const start = from.y * w + from.x;
  const goal = to.y * w + to.x;
  if (start === goal) return [];
  if (nav.blocked[goal]) return null;

  const stamp = prepareScratch(w * h);
  const { blocked, terminal, occupied, primaryGuard, orthoCost, diagCost } = nav;
  const roads = nav.map.roads;
  const gx = to.x;
  const gy = to.y;
  const goalIsMonster = nav.monster[goal] === 1;

  seenStamp[start] = stamp;
  gScore[start] = 0;
  parent[start] = -1;
  const h0 = heuristic(from.x, from.y, gx, gy);
  heapPush(start, h0 * 65537); // f = h0, key = f*65536 + h

  while (heapLen > 0) {
    const u = heapPop();
    if (closedStamp[u] === stamp) continue;
    closedStamp[u] = stamp;
    if (u === goal) return reconstruct(goal, w);

    const ux = u % w;
    const uy = (u - ux) / w;
    let dFrom = 0;
    let dTo = 8;
    if (u !== start && terminal[u] === 1) {
      // Terminal tiles end paths. Exception: the attack approach onto the target monster, from a tile that
      // is terminal only because it is guarded and whose battle is against the target (its lowest-id
      // guard). Such a tile is always adjacent to the target, so only that one direction is expanded.
      if (!goalIsMonster || occupied[u] === 1 || primaryGuard[u] !== goal) continue;
      const ddx = gx - ux;
      const ddy = gy - uy;
      dTo = 0; // expand nothing unless the goal direction is found
      for (let d = 0; d < 8; d++) {
        if (DX[d] === ddx && DY[d] === ddy) {
          dFrom = d;
          dTo = d + 1;
          break;
        }
      }
    }
    const gu = gScore[u];
    const roadU = roads[u] === 1;
    for (let d = dFrom; d < dTo; d++) {
      const vx = ux + DX[d];
      const vy = uy + DY[d];
      if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
      const v = vy * w + vx;
      if (blocked[v] === 1 || closedStamp[v] === stamp) continue;
      let cost: number;
      if (d < 4) {
        cost = roadU && roads[v] === 1 ? ROAD_COST : orthoCost[v];
      } else {
        // Corner rule: no diagonal step between two impassable orthogonal tiles.
        if (blocked[uy * w + vx] === 1 && blocked[vy * w + ux] === 1) continue;
        cost = roadU && roads[v] === 1 ? ROAD_DIAG_COST : diagCost[v];
      }
      if (cost <= 0) continue;
      const g = gu + cost;
      if (seenStamp[v] === stamp && g >= gScore[v]) continue;
      seenStamp[v] = stamp;
      gScore[v] = g;
      parent[v] = u;
      const hv = heuristic(vx, vy, gx, gy);
      heapPush(v, (g + hv) * 65536 + hv);
    }
  }
  return null;
}

function reconstruct(goal: number, w: number): Point[] {
  const out: Point[] = [];
  for (let i = goal; parent[i] !== -1; i = parent[i]) {
    const x = i % w;
    out.push({ x, y: (i - x) / w });
  }
  out.reverse();
  return out;
}

function inGrid(nav: { width: number; height: number }, x: number, y: number): boolean {
  return Number.isInteger(x) && Number.isInteger(y) && x >= 0 && y >= 0 && x < nav.width && y < nav.height;
}

/**
 * Cumulative movement cost after each step of `path` (as charged by rules.stepCost). An impossible step
 * (not adjacent, impassable, out of bounds) yields Infinity for it and every later entry.
 */
export function pathCosts(nav: NavGrid, from: Point, path: Point[]): number[] {
  const out: number[] = [];
  let total = 0;
  let px = from.x;
  let py = from.y;
  for (const p of path) {
    let c = 0;
    if (total !== Infinity && inGrid(nav, px, py) && inGrid(nav, p.x, p.y)) {
      c = stepCost(nav.map, py * nav.width + px, p.y * nav.width + p.x, nav.pathfindingPct);
    }
    total = c > 0 && total !== Infinity ? total + c : Infinity;
    out.push(total);
    px = p.x;
    py = p.y;
  }
  return out;
}

/** Number of leading steps affordable with `movement` points, given cumulative costs from pathCosts. */
export function affordableSteps(costs: readonly number[], movement: number): number {
  let n = 0;
  while (n < costs.length && costs[n] <= movement) n++;
  return n;
}

/** True if (x,y) is in the zone of control of a monster. */
export function isGuarded(nav: NavGrid, x: number, y: number): boolean {
  return inGrid(nav, x, y) && nav.guarded[y * nav.width + x] === 1;
}

/** Numeric part of an object id ('o12' -> 12) for "lowest id" ordering; NaN-safe. */
function idOrder(id: string): number {
  const m = /(\d+)$/.exec(id);
  return m ? Number(m[1]) : Number.MAX_SAFE_INTEGER;
}

/** Compares object ids by their numeric suffix ('o2' < 'o10'), then lexically. */
export function compareObjectIds(a: string, b: string): number {
  const d = idOrder(a) - idOrder(b);
  return d !== 0 ? d : a < b ? -1 : a > b ? 1 : 0;
}

/**
 * Monsters whose zone of control contains (x,y) — i.e. monsters on the 8 neighboring tiles — sorted by
 * object id (lowest first: the one a hero entering the tile must fight).
 */
export function guardsOf(objects: Iterable<WorldObject>, x: number, y: number): MonsterObj[] {
  const out: MonsterObj[] = [];
  for (const o of objects) {
    if (o.kind !== 'monster') continue;
    const dx = o.x - x;
    const dy = o.y - y;
    if (dx >= -1 && dx <= 1 && dy >= -1 && dy <= 1 && (dx !== 0 || dy !== 0)) out.push(o);
  }
  return out.sort((a, b) => compareObjectIds(a.id, b.id));
}

/** Query points farther than this from the origin (in tiles) are rejected by nearestFreeTile. */
const MAX_QUERY_COORD = 1 << 20;

/**
 * Nearest tile to (x,y) within Chebyshev `maxRadius` that is passable and free (no object visit tile — so
 * never an object's own tile —, no other hero; not guarded unless `allowGuarded`). Search order: ring by
 * ring, then Euclidean distance, then tile index — deterministic. Returns null if none. Any radius
 * (Infinity included) is safe: only rings that intersect the map are scanned, and only their perimeter.
 */
export function nearestFreeTile(nav: NavGrid, x: number, y: number, maxRadius: number, opts: { allowGuarded?: boolean } = {}): Point | null {
  const w = nav.width;
  const h = nav.height;
  if (!Number.isInteger(x) || !Number.isInteger(y) || !(maxRadius >= 0) || w <= 0 || h <= 0) return null;
  if (Math.abs(x) > MAX_QUERY_COORD || Math.abs(y) > MAX_QUERY_COORD) return null;
  // Rings closer than the map rectangle are empty; rings past the farthest map tile add nothing.
  const rMin = Math.max(0, -x, x - (w - 1), -y, y - (h - 1));
  const rMax = Math.min(Math.floor(maxRadius), Math.max(x, w - 1 - x, y, h - 1 - y, rMin));
  const { blocked, occupied, guarded } = nav;
  const allowGuarded = opts.allowGuarded === true;
  let best = -1;
  let bestD = Infinity;
  const consider = (tx: number, ty: number): void => {
    const i = ty * w + tx;
    if (blocked[i] || occupied[i] || (!allowGuarded && guarded[i])) return;
    const d = (tx - x) * (tx - x) + (ty - y) * (ty - y);
    if (d < bestD || (d === bestD && i < best)) {
      bestD = d;
      best = i;
    }
  };
  for (let r = rMin; r <= rMax; r++) {
    // Perimeter of the ring, clipped to the map: top and bottom rows, then the side columns.
    const xa = Math.max(0, x - r);
    const xb = Math.min(w - 1, x + r);
    for (const ty of r === 0 ? [y] : [y - r, y + r]) {
      if (ty < 0 || ty >= h) continue;
      for (let tx = xa; tx <= xb; tx++) consider(tx, ty);
    }
    if (r > 0) {
      const ya = Math.max(0, y - r + 1);
      const yb = Math.min(h - 1, y + r - 1);
      for (const tx of [x - r, x + r]) {
        if (tx < 0 || tx >= w) continue;
        for (let ty = ya; ty <= yb; ty++) consider(tx, ty);
      }
    }
    if (best >= 0) return { x: best % w, y: (best - (best % w)) / w };
  }
  return null;
}
