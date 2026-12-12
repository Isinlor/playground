// =============================================================================
// Banners of Aethra — procedural world generation (agent: world-rules). SPEC 3.4.
//
// Pipeline (flat typed arrays, row-major, index = y * size + x):
//  1. Zone sites: start sites on a rounded-square ring around the center (a staggered double ring on
//     big maps), one center site, neutral sites by best-candidate sampling + Lloyd relaxation.
//  2. Zones: additively weighted Voronoi on noise-warped coordinates; stray fragments are merged.
//  3. Danger levels (start 0 .. center 4; neutral zones by graph distance from the center), a few small
//     weak zones become lakes, terrain themes; terrain is painted with patches and noisy transitions
//     near zone borders.
//  4. Walls: every tile with an 8-neighbor in another land zone becomes mountain ridge / forest belt.
//     Each zone owns its side of the wall, so two zones only touch where BOTH sides are carved. Shores
//     facing a lake stay open (water is impassable). The map edge gets a noisy frame.
//  5. Passes: 1-3 gaps per adjacent zone pair. All carved tiles of a gap lie inside the 3x3 zone of
//     control of the guard standing in it, so no hero slips past a guard.
//  6. Walls are thickened with noise; connectivity is verified and repaired.
//  7. Towns, lakes, roads (A* preferring existing roads), objects per zone plan, shrines, portals, pass
//     guards and finally decorative forest/rock clumps.
// Every obstacle / object tile is added through a "simple point" test (blocking a tile never splits the
// walkable area — reachability with the corner rule equals 4-connectivity), so connectivity holds by
// construction.
// =============================================================================
import type {
  ArtifactObj, ChestObj, DwellingObj, FactionId, MapStatic, MineObj, MonsterObj, ObjKind, PortalObj,
  PrimaryStat, ResourceId, ResourceObj, ShrineObj, SpellId, StatueObj, TerrainId, TownObj, WellObj,
  WorldObject,
} from './types';
import { FACTION_IDS, OBSTACLE_IDS, PRIMARY_STATS, TERRAIN_IDS } from './types';
import { Rng, hashSeed } from './rng';
import { OBJECT_FOOTPRINTS, encodeMap } from './grid';
import { CREATURE_LIST, creatureValue, getCreature } from './data/creatures';
import { FACTIONS } from './data/factions';
import { NEUTRAL_TOWN_BUILDINGS } from './data/buildings';
import { SPELL_LIST } from './data/spells';
import { ARTIFACT_LIST } from './data/artifacts';
import { applyWeeklyGrowth, emptyArmy, factionCreature, rollGuildSpells, rollTavernOffers } from './rules';

export interface WorldGenOptions {
  seed: number;
  /** width = height; clamped to 64..192. */
  size: number;
  name?: string;
}

export interface GeneratedWorld {
  map: MapStatic;
  objects: WorldObject[];
  startTownIds: string[];
}

/** 'lake' zones are open water: no passes, objects or roads; their land neighbors get open shores. */
export type ZoneRole = 'start' | 'neutral' | 'center' | 'lake';

/** Diagnostics for tools and tests (scripts/map-preview.ts). */
export interface WorldGenDebug {
  attempts: number;
  zoneOf: Int16Array;
  zones: { id: number; role: ZoneRole; level: number; theme: TerrainId; area: number; x: number; y: number; neighbors: number[] }[];
  passes: { a: number; b: number; x: number; y: number; level: number; forced: boolean }[];
  /** 4-adjacent walkable tile pairs crossing a zone border outside every pass guard's zone of control. */
  leaks: number;
  timings: Record<string, number>;
}

// ----- Terrain / obstacle indices ------------------------------------------------------------

const TI = (t: TerrainId): number => TERRAIN_IDS.indexOf(t);
const GRASS = TI('grass');
const DIRT = TI('dirt');
const SAND = TI('sand');
const SNOW = TI('snow');
const SWAMP = TI('swamp');
const ROUGH = TI('rough');
const LAVA = TI('lava');
const WATER = TI('water');
const FOREST = OBSTACLE_IDS.indexOf('forest');
const MOUNTAIN = OBSTACLE_IDS.indexOf('mountain');
const ROCKS = OBSTACLE_IDS.indexOf('rocks');

// ----- Tunables --------------------------------------------------------------------------------

const MIN_SIZE = 64;
const MAX_SIZE = 192;
/** Average map area per zone (start + neutral + center), in tiles. */
const AREA_PER_ZONE = 400;
/** Additive Voronoi weights (tiles) — start and center zones grow a bit larger than neutral ones. */
const START_WEIGHT = 2.5;
const CENTER_WEIGHT = 3.5;
const WARP_AMPLITUDE = 5;
const WARP_SCALE = 11;
/** Shorter shared borders (in 4-adjacent tile pairs) stay closed. */
const MIN_BORDER = 6;
const MIN_ZONE_AREA = 60;
/** Monster strength (sum of creatureValue) per danger level: weak, low, medium, strong, center. */
const STRENGTH: readonly [number, number][] = [[1500, 3000], [3000, 6000], [5000, 12000], [15000, 35000], [40000, 80000]];
const START_PASS_STRENGTH: [number, number] = [5000, 8000];
/** Monsters stay at least this far (Chebyshev) from start town gates: gate + 3 tiles never guarded. */
const START_GATE_MONSTER_DIST = 5;

// Reservation flags (per tile).
const R_ROAD = 1; // road tile: no objects, no decor
const R_PASS = 2; // carved pass tile: never re-blocked
const R_ACCESS = 4; // must stay walkable (town fronts, object access tiles, hubs)
const R_NODECOR = 8; // no decor / water (around objects, hubs, passes)
const R_NOOBJ = 16; // no objects (around pass guards)

interface ThemeInfo {
  base: number;
  patch: number;
  /** fbm threshold above which the patch terrain appears (higher = fewer patches). */
  patchAt: number;
  /** Share of zone interior covered by decor obstacles. */
  decor: number;
  /** Share of decor that is forest (the rest rocks / small mountains). */
  forest: number;
  /** Chance that a border involving this theme is a forest belt rather than a mountain ridge. */
  borderForest: number;
  lakes: boolean;
}

const THEMES: Record<Exclude<TerrainId, 'water'>, ThemeInfo> = {
  grass: { base: GRASS, patch: DIRT, patchAt: 0.42, decor: 0.13, forest: 0.9, borderForest: 0.6, lakes: true },
  dirt: { base: DIRT, patch: GRASS, patchAt: 0.3, decor: 0.09, forest: 0.55, borderForest: 0.35, lakes: true },
  sand: { base: SAND, patch: DIRT, patchAt: 0.45, decor: 0.05, forest: 0, borderForest: 0, lakes: true },
  snow: { base: SNOW, patch: ROUGH, patchAt: 0.45, decor: 0.1, forest: 0.65, borderForest: 0.35, lakes: true },
  swamp: { base: SWAMP, patch: GRASS, patchAt: 0.35, decor: 0.13, forest: 0.85, borderForest: 0.65, lakes: true },
  rough: { base: ROUGH, patch: DIRT, patchAt: 0.35, decor: 0.08, forest: 0.15, borderForest: 0.1, lakes: true },
  lava: { base: LAVA, patch: ROUGH, patchAt: 0.4, decor: 0.06, forest: 0, borderForest: 0, lakes: false },
};

type LandTheme = keyof typeof THEMES;

// ----- Names --------------------------------------------------------------------------------------

const MAP_ADJ = [
  'Ember', 'Gilded', 'Sundered', 'Whispering', 'Hollow', 'Shattered', 'Verdant', 'Frostbound', 'Ashen',
  'Thornbound', 'Starlit', 'Silver', 'Twilight', 'Iron', 'Amber', 'Moonlit', 'Crimson', 'Emerald', 'Sunken',
  'Windswept', 'Forgotten', 'Burning', 'Golden', 'Misty', 'Wandering', 'Broken', 'Radiant', 'Howling',
];
const MAP_NOUN = [
  'Marches', 'Reaches', 'Expanse', 'Dominions', 'Wilds', 'Vales', 'Frontier', 'Realms', 'Highlands',
  'Heartlands', 'Borderlands', 'Steppes', 'Downs', 'Fells', 'Holds', 'Shires', 'Wastes', 'Kingdoms',
  'Hinterlands', 'Crownlands', 'Glades', 'Moors',
];
const MAP_PLACE = [
  'Aethra', 'Valdren', 'Corrowind', 'Mirethorn', 'Ostmere', 'Thalor', 'Duskfall', 'Elderreach', 'Kaelmoor',
  'Brannoch', 'Sel Varin', 'Hollowmere', 'Vyrnwold', 'Caer Ondel',
];
const SITE_PREFIX = [
  'Amber', 'Raven', 'Stone', 'Elder', 'Silver', 'Oak', 'Hollow', 'Red', 'Fair', 'Wolf', 'Frost', 'Iron',
  'Mill', 'Gold', 'High', 'Kings', 'Lark', 'Wren', 'Heron', 'Stag', 'Bram', 'Marsh', 'Glen', 'Rose', 'Elm',
  'Birch', 'Hawk', 'Fox', 'Copper', 'Willow', 'Clear', 'Swan', 'Dun', 'Cold', 'Long', 'Ember', 'Barrow',
  'Thistle', 'Hazel', 'Otter',
];
const SITE_SUFFIX = [
  'ford', 'brook', 'haven', 'wick', 'stead', 'mere', 'field', 'gate', 'watch', 'bridge', 'ton', 'bury',
  'dale', 'crest', 'reach', 'fall', 'moor', 'rest', 'vale', 'holm', 'well', 'combe', 'ridge', 'march',
];

// ----- Noise ----------------------------------------------------------------------------------------

/** Seeded 2D gradient (Perlin) noise. */
class Noise {
  private readonly p = new Uint8Array(512);

  constructor(seed: number) {
    const rng = new Rng(seed);
    const perm = Array.from({ length: 256 }, (_, i) => i);
    rng.shuffle(perm);
    for (let i = 0; i < 512; i++) this.p[i] = perm[i & 255];
  }

  /** Gradient noise, roughly in [-1, 1]. */
  noise(x: number, y: number): number {
    const xi = Math.floor(x);
    const yi = Math.floor(y);
    const xf = x - xi;
    const yf = y - yi;
    const X = xi & 255;
    const Y = yi & 255;
    const p = this.p;
    const u = xf * xf * xf * (xf * (xf * 6 - 15) + 10);
    const v = yf * yf * yf * (yf * (yf * 6 - 15) + 10);
    const aa = p[p[X] + Y];
    const ab = p[p[X] + Y + 1];
    const ba = p[p[X + 1] + Y];
    const bb = p[p[X + 1] + Y + 1];
    const x1 = grad(aa, xf, yf) + (grad(ba, xf - 1, yf) - grad(aa, xf, yf)) * u;
    const x2 = grad(ab, xf, yf - 1) + (grad(bb, xf - 1, yf - 1) - grad(ab, xf, yf - 1)) * u;
    return (x1 + (x2 - x1) * v) * 1.2;
  }

  /** Fractal sum of `octaves` noise layers, normalized to about [-1, 1]. */
  fbm(x: number, y: number, octaves: number): number {
    let sum = 0;
    let amp = 1;
    let freq = 1;
    let norm = 0;
    for (let o = 0; o < octaves; o++) {
      sum += amp * this.noise(x * freq + o * 17.3, y * freq - o * 9.1);
      norm += amp;
      amp *= 0.5;
      freq *= 2.03;
    }
    return sum / norm;
  }
}

function grad(hash: number, x: number, y: number): number {
  switch (hash & 7) {
    case 0: return x + y;
    case 1: return -x + y;
    case 2: return x - y;
    case 3: return -x - y;
    case 4: return x;
    case 5: return -x;
    case 6: return y;
    default: return -y;
  }
}

// ----- Geometry helpers ----------------------------------------------------------------------------

const SQUIRCLE_P = 4;

/** "Rounded square" radius: (|dx|^4 + |dy|^4)^(1/4). */
function squircleRadius(dx: number, dy: number): number {
  return Math.pow(Math.pow(Math.abs(dx), SQUIRCLE_P) + Math.pow(Math.abs(dy), SQUIRCLE_P), 1 / SQUIRCLE_P);
}

function squircleSamples(rho: number): { px: number[]; py: number[]; cum: number[] } {
  const M = 2048;
  const px: number[] = [];
  const py: number[] = [];
  const cum: number[] = [0];
  for (let k = 0; k <= M; k++) {
    const t = (k / M) * Math.PI * 2;
    const c = Math.cos(t);
    const s = Math.sin(t);
    const r = rho / squircleRadius(c, s);
    px.push(c * r);
    py.push(s * r);
    if (k > 0) cum.push(cum[k - 1] + Math.hypot(px[k] - px[k - 1], py[k] - py[k - 1]));
  }
  return { px, py, cum };
}

/** n points spaced evenly by arc length on a squircle of radius rho (unit: half map size). */
function squircleRing(n: number, rho: number, phase: number): [number, number][] {
  const { px, py, cum } = squircleSamples(rho);
  const M = px.length - 1;
  const L = cum[M];
  const out: [number, number][] = [];
  let j = 0;
  for (let i = 0; i < n; i++) {
    const target = ((i + phase) / n) * L;
    while (j < M - 1 && cum[j + 1] < target) j++;
    const seg = cum[j + 1] - cum[j];
    const f = seg > 0 ? Math.min(1, Math.max(0, (target - cum[j]) / seg)) : 0;
    out.push([px[j] + (px[j + 1] - px[j]) * f, py[j] + (py[j + 1] - py[j]) * f]);
  }
  return out;
}

/** Number of start sites for a map size: (size/96)^2 x 12, at least 6. */
export function startSiteCount(size: number): number {
  return Math.max(6, Math.round((size / 96) ** 2 * 12));
}

function chebyshevIdx(a: number, b: number, w: number): number {
  const ax = a % w;
  const bx = b % w;
  return Math.max(Math.abs(ax - bx), Math.abs((a - ax) / w - (b - bx) / w));
}

/** Simple binary min-heap on (key, value) used by the road A*. */
class MinHeap {
  private keys: number[] = [];
  private vals: number[] = [];

  get size(): number {
    return this.vals.length;
  }

  push(val: number, key: number): void {
    const keys = this.keys;
    const vals = this.vals;
    let i = vals.length;
    keys.push(key);
    vals.push(val);
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (keys[p] < key || (keys[p] === key && vals[p] <= val)) break;
      keys[i] = keys[p];
      vals[i] = vals[p];
      i = p;
    }
    keys[i] = key;
    vals[i] = val;
  }

  pop(): number {
    const keys = this.keys;
    const vals = this.vals;
    const top = vals[0];
    const lastK = keys.pop() as number;
    const lastV = vals.pop() as number;
    const n = vals.length;
    if (n === 0) return top;
    let i = 0;
    for (;;) {
      let c = 2 * i + 1;
      if (c >= n) break;
      if (c + 1 < n && (keys[c + 1] < keys[c] || (keys[c + 1] === keys[c] && vals[c + 1] < vals[c]))) c++;
      if (lastK < keys[c] || (lastK === keys[c] && lastV <= vals[c])) break;
      keys[i] = keys[c];
      vals[i] = vals[c];
      i = c;
    }
    keys[i] = lastK;
    vals[i] = lastV;
    return top;
  }
}

// ----- Generator ------------------------------------------------------------------------------------

interface Zone {
  id: number;
  role: ZoneRole;
  sx: number;
  sy: number;
  weight: number;
  alive: boolean;
  level: number;
  theme: LandTheme;
  tiles: number[];
  cx: number;
  cy: number;
  neighbors: number[];
  passes: Pass[];
  hub: number;
  town: TownObj | null;
}

interface Pass {
  a: number;
  b: number;
  monster: number;
  tiles: number[];
  /** Ordered walkable tiles from the inner tile of zone a, through the gap, to the inner tile of zone b. */
  route: number[];
  level: number;
  forced: boolean;
}

interface SideCarve {
  tiles: number[];
  inner: number;
}

interface PlaceSpec {
  kind: ObjKind;
  /** Preferred walking distance band from the zone hub. */
  band: [number, number];
  /** 0..1 preference for being next to a road. */
  road?: number;
  /** Strict band: only candidates within band +-1 are accepted (falls back to soft scoring if none). */
  strict?: boolean;
  /** Danger level of a monster guarding the object (omit for no guard). */
  guard?: number;
  make: (x: number, y: number) => WorldObject;
}

const DX4 = [1, -1, 0, 0];
const DY4 = [0, 0, 1, -1];
const DX8 = [1, -1, 0, 0, 1, 1, -1, -1];
const DY8 = [0, 0, 1, -1, 1, -1, 1, -1];

class WorldBuilder {
  readonly size: number;
  readonly w: number;
  readonly h: number;
  readonly n: number;
  readonly seed: number;
  readonly attempt: number;

  readonly terrain: Uint8Array;
  readonly obstacles: Uint8Array;
  readonly roads: Uint8Array;
  readonly zoneOf: Int16Array;
  /** 1 = zone border wall, 2 = map frame, 3 = thickened wall. 0 = interior / carved. */
  readonly wall: Uint8Array;
  readonly reserved: Uint8Array;
  /** Object index + 1 on visit and footprint tiles. */
  readonly objAt: Int32Array;
  /** 1 = footprint or non-monster visit tile (not walkable for transit). */
  readonly objBlock: Uint8Array;
  /** Number of object tiles within Chebyshev 3 (placement crowding). */
  readonly crowd: Uint8Array;
  /** Chebyshev distance to the nearest road (capped at 9). */
  readonly roadDist: Uint8Array;
  /** Chebyshev distance to the nearest blocked tile (capped). */
  readonly clear: Uint8Array;
  /** Scratch BFS distances for the current zone. */
  readonly dist: Int32Array;
  readonly queue: Int32Array;

  zones: Zone[] = [];
  passes: Pass[] = [];
  objects: WorldObject[] = [];
  startTowns: TownObj[] = [];
  startGates: number[] = [];
  pairEdges = new Map<number, number[]>();
  usedTownNames = new Set<string>();
  artifactUse = new Map<string, number>();
  timings: Record<string, number> = {};
  /** Zones whose theme is already decided (neighbors avoid repeating it). */
  private themed = new Set<number>();

  private readonly warpX: Noise;
  private readonly warpY: Noise;
  private readonly detail: Noise;
  private readonly patchNoise: Noise;
  private readonly styleNoise: Noise;
  private readonly decorNoise: Noise;
  private readonly roadNoise: Noise;

  constructor(seed: number, size: number, attempt: number) {
    this.seed = seed;
    this.size = size;
    this.attempt = attempt;
    this.w = size;
    this.h = size;
    this.n = size * size;
    const n = this.n;
    this.terrain = new Uint8Array(n);
    this.obstacles = new Uint8Array(n);
    this.roads = new Uint8Array(n);
    this.zoneOf = new Int16Array(n);
    this.wall = new Uint8Array(n);
    this.reserved = new Uint8Array(n);
    this.objAt = new Int32Array(n);
    this.objBlock = new Uint8Array(n);
    this.crowd = new Uint8Array(n);
    this.roadDist = new Uint8Array(n).fill(9);
    this.clear = new Uint8Array(n);
    this.dist = new Int32Array(n);
    this.queue = new Int32Array(n * 2);
    const ns = (tag: string): Noise => new Noise(hashSeed('aethra-noise', tag, seed, size, attempt));
    this.warpX = ns('warp-x');
    this.warpY = ns('warp-y');
    this.detail = ns('detail');
    this.patchNoise = ns('patch');
    this.styleNoise = ns('style');
    this.decorNoise = ns('decor');
    this.roadNoise = ns('road');
  }

  private rng(tag: string): Rng {
    return new Rng(hashSeed('aethra-rng', tag, this.seed, this.size, this.attempt));
  }

  time<T>(label: string, fn: () => T): T {
    const t0 = typeof performance !== 'undefined' ? performance.now() : Date.now();
    const r = fn();
    const t1 = typeof performance !== 'undefined' ? performance.now() : Date.now();
    this.timings[label] = Math.round((t1 - t0) * 10) / 10;
    return r;
  }

  // ===== Basic tile predicates ===================================================================

  private inMargin(x: number, y: number, m: number): boolean {
    return x >= m && y >= m && x < this.w - m && y < this.h - m;
  }

  /** Terrain/obstacle walkable (objects ignored). */
  private isOpen(i: number): boolean {
    return this.obstacles[i] === 0 && this.terrain[i] !== WATER;
  }

  /** Walkable and not blocked by an object (monsters do not block). */
  private transit(x: number, y: number): boolean {
    if (x < 0 || y < 0 || x >= this.w || y >= this.h) return false;
    const i = y * this.w + x;
    return this.obstacles[i] === 0 && this.terrain[i] !== WATER && this.objBlock[i] === 0;
  }

  /**
   * Simple-point test: true if making tile i non-walkable cannot disconnect any two walkable tiles
   * (its walkable 4-neighbors are all connected through its ring of 8 neighbors).
   */
  private canBlock(i: number): boolean {
    const w = this.w;
    const x = i % w;
    const y = (i - x) / w;
    if (!this.transit(x, y)) return true;
    // Ring order: N, NE, E, SE, S, SW, W, NW (even indices are 4-neighbors).
    const r0 = this.transit(x, y - 1);
    const r1 = this.transit(x + 1, y - 1);
    const r2 = this.transit(x + 1, y);
    const r3 = this.transit(x + 1, y + 1);
    const r4 = this.transit(x, y + 1);
    const r5 = this.transit(x - 1, y + 1);
    const r6 = this.transit(x - 1, y);
    const r7 = this.transit(x - 1, y - 1);
    const ring = [r0, r1, r2, r3, r4, r5, r6, r7];
    let runsWith4 = 0;
    for (let k = 0; k < 8; k++) {
      if (!ring[k] || ring[(k + 7) & 7]) continue; // not the start of a run
      let has4 = false;
      let j = k;
      do {
        if ((j & 1) === 0) has4 = true;
        j = (j + 1) & 7;
      } while (ring[j] && j !== k);
      if (has4) runsWith4++;
    }
    return runsWith4 <= 1;
  }

  private nearPassMonster(i: number, radius: number): boolean {
    for (const p of this.passes) if (chebyshevIdx(i, p.monster, this.w) <= radius) return true;
    return false;
  }

  private minPassDist(i: number): number {
    let best = 99;
    for (const p of this.passes) best = Math.min(best, chebyshevIdx(i, p.monster, this.w));
    return best;
  }

  private reserveArea(cx: number, cy: number, r: number, flag: number): void {
    for (let y = cy - r; y <= cy + r; y++) {
      for (let x = cx - r; x <= cx + r; x++) {
        if (x >= 0 && y >= 0 && x < this.w && y < this.h) this.reserved[y * this.w + x] |= flag;
      }
    }
  }

  // ===== 1. Zone sites ==============================================================================

  placeSites(): void {
    const rng = this.rng('sites');
    const S = startSiteCount(this.size);
    const H = this.size / 2;
    const c = (this.size - 1) / 2;
    const sites: { x: number; y: number; role: ZoneRole; weight: number }[] = [];
    const perimeter = squircleSamples(1).cum[2048];
    const phase = rng.next();
    const addStart = (px: number, py: number): void => {
      sites.push({ x: c + px * H + rng.range(-1.2, 1.2), y: c + py * H + rng.range(-1.2, 1.2), role: 'start', weight: START_WEIGHT });
    };
    if ((perimeter * 0.7 * H) / S >= 17) {
      for (const [px, py] of squircleRing(S, 0.7, phase)) addStart(px, py);
    } else {
      // Staggered double ring: outer and inner starts alternate around the center.
      const nOut = Math.ceil(S / 2);
      const nIn = S - nOut;
      for (const [px, py] of squircleRing(nOut, 0.8, phase)) addStart(px, py);
      for (const [px, py] of squircleRing(nIn, 0.555, (phase + 0.5 * (nIn / nOut)) % 1)) addStart(px, py);
    }
    sites.push({ x: c + rng.range(-1.5, 1.5), y: c + rng.range(-1.5, 1.5), role: 'center', weight: CENTER_WEIGHT });

    // Neutral sites: best-candidate sampling, keeping clear of start/center sites and the map edge.
    const nNeutral = Math.max(Math.ceil(S / 2), Math.round((this.size * this.size) / AREA_PER_ZONE) - S - 1);
    const margin = 5;
    for (let k = 0; k < nNeutral; k++) {
      let bx = c;
      let by = c;
      let best = -Infinity;
      for (let t = 0; t < 32; t++) {
        const x = rng.range(margin, this.size - 1 - margin);
        const y = rng.range(margin, this.size - 1 - margin);
        const edge = Math.min(x, y, this.size - 1 - x, this.size - 1 - y);
        let score = edge * 1.8 + 3;
        for (const s of sites) score = Math.min(score, Math.hypot(x - s.x, y - s.y) - s.weight * 1.5);
        if (score > best) {
          best = score;
          bx = x;
          by = y;
        }
      }
      sites.push({ x: bx, y: by, role: 'neutral', weight: 0 });
    }

    this.zones = sites.map((s, id) => ({
      id, role: s.role, sx: s.x, sy: s.y, weight: s.weight, alive: true, level: 0, theme: 'grass',
      tiles: [], cx: s.x, cy: s.y, neighbors: [], passes: [], hub: -1, town: null,
    }));
    this.relaxNeutralSites(3);
  }

  /** Lloyd relaxation of the neutral sites only (start ring and center stay fixed). */
  private relaxNeutralSites(iterations: number): void {
    const zones = this.zones;
    const m = 5;
    for (let it = 0; it < iterations; it++) {
      const sx = new Float64Array(zones.length);
      const sy = new Float64Array(zones.length);
      const cnt = new Float64Array(zones.length);
      for (let y = 0; y < this.h; y += 2) {
        for (let x = 0; x < this.w; x += 2) {
          let best = 0;
          let bd = Infinity;
          for (const z of zones) {
            const d = Math.hypot(x - z.sx, y - z.sy) - z.weight;
            if (d < bd) {
              bd = d;
              best = z.id;
            }
          }
          sx[best] += x;
          sy[best] += y;
          cnt[best]++;
        }
      }
      for (const z of zones) {
        if (z.role !== 'neutral' || cnt[z.id] === 0) continue;
        z.sx = Math.min(this.w - 1 - m, Math.max(m, sx[z.id] / cnt[z.id]));
        z.sy = Math.min(this.h - 1 - m, Math.max(m, sy[z.id] / cnt[z.id]));
      }
    }
  }

  // ===== 2. Zone assignment ==========================================================================

  assignZones(): void {
    const { w, h, zoneOf, zones } = this;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const wx = x + WARP_AMPLITUDE * this.warpX.fbm(x / WARP_SCALE, y / WARP_SCALE, 3);
        const wy = y + WARP_AMPLITUDE * this.warpY.fbm(x / WARP_SCALE, y / WARP_SCALE, 3);
        let best = 0;
        let bd = Infinity;
        for (const z of zones) {
          const d = Math.hypot(wx - z.sx, wy - z.sy) - z.weight;
          if (d < bd) {
            bd = d;
            best = z.id;
          }
        }
        zoneOf[y * w + x] = best;
      }
    }
    this.fixFragments();
    this.mergeTinyZones();
    this.fixFragments();
    this.computeZoneStats();
  }

  /** Every zone keeps only its largest 4-connected piece; other pieces join the neighbor they touch most. */
  private fixFragments(): void {
    const { n, w, h, zoneOf, queue } = this;
    const comp = new Int32Array(n);
    for (let pass = 0; pass < 4; pass++) {
      comp.fill(-1);
      const compZone: number[] = [];
      const compTiles: number[][] = [];
      for (let i = 0; i < n; i++) {
        if (comp[i] >= 0) continue;
        const id = compZone.length;
        const z = zoneOf[i];
        const tiles: number[] = [];
        let qh = 0;
        let qt = 0;
        queue[qt++] = i;
        comp[i] = id;
        while (qh < qt) {
          const u = queue[qh++];
          tiles.push(u);
          const ux = u % w;
          const uy = (u - ux) / w;
          for (let d = 0; d < 4; d++) {
            const vx = ux + DX4[d];
            const vy = uy + DY4[d];
            if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
            const v = vy * w + vx;
            if (comp[v] < 0 && zoneOf[v] === z) {
              comp[v] = id;
              queue[qt++] = v;
            }
          }
        }
        compZone.push(z);
        compTiles.push(tiles);
      }
      const largest = new Map<number, number>();
      for (let c = 0; c < compZone.length; c++) {
        const m = largest.get(compZone[c]);
        if (m === undefined || compTiles[c].length > compTiles[m].length) largest.set(compZone[c], c);
      }
      let changed = false;
      for (let c = 0; c < compZone.length; c++) {
        if (largest.get(compZone[c]) === c) continue;
        const target = this.mostTouchedZone(compTiles[c], compZone[c]);
        if (target < 0) continue;
        for (const t of compTiles[c]) zoneOf[t] = target;
        changed = true;
      }
      if (!changed) break;
    }
  }

  private mostTouchedZone(tiles: number[], self: number): number {
    const { w, h, zoneOf } = this;
    const contact = new Map<number, number>();
    for (const u of tiles) {
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 4; d++) {
        const vx = ux + DX4[d];
        const vy = uy + DY4[d];
        if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
        const z = zoneOf[vy * w + vx];
        if (z !== self) contact.set(z, (contact.get(z) ?? 0) + 1);
      }
    }
    let best = -1;
    let bc = 0;
    for (const [z, cnt] of contact) {
      if (cnt > bc || (cnt === bc && z < best)) {
        bc = cnt;
        best = z;
      }
    }
    return best;
  }

  private mergeTinyZones(): void {
    const area = new Int32Array(this.zones.length);
    for (let i = 0; i < this.n; i++) area[this.zoneOf[i]]++;
    for (const z of this.zones) {
      if (area[z.id] === 0) z.alive = false;
      if (!z.alive || z.role !== 'neutral' || area[z.id] >= MIN_ZONE_AREA) continue;
      const tiles: number[] = [];
      for (let i = 0; i < this.n; i++) if (this.zoneOf[i] === z.id) tiles.push(i);
      const target = this.mostTouchedZone(tiles, z.id);
      if (target < 0) continue;
      for (const t of tiles) this.zoneOf[t] = target;
      area[target] += tiles.length;
      area[z.id] = 0;
      z.alive = false;
    }
  }

  private computeZoneStats(): void {
    const { w, h, n, zoneOf } = this;
    for (const z of this.zones) {
      z.tiles = [];
      z.neighbors = [];
    }
    for (let i = 0; i < n; i++) this.zones[zoneOf[i]].tiles.push(i);
    for (const z of this.zones) {
      if (z.tiles.length === 0) {
        z.alive = false;
        continue;
      }
      let sx = 0;
      let sy = 0;
      for (const t of z.tiles) {
        sx += t % w;
        sy += Math.floor(t / w);
      }
      z.cx = sx / z.tiles.length;
      z.cy = sy / z.tiles.length;
    }
    this.pairEdges.clear();
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const i = y * w + x;
        const a = zoneOf[i];
        for (const j of [x + 1 < w ? i + 1 : -1, y + 1 < h ? i + w : -1]) {
          if (j < 0) continue;
          const b = zoneOf[j];
          if (a === b) continue;
          const key = a < b ? a * 4096 + b : b * 4096 + a;
          let list = this.pairEdges.get(key);
          if (!list) this.pairEdges.set(key, (list = []));
          if (a < b) list.push(i, j);
          else list.push(j, i);
        }
      }
    }
    for (const [key, list] of this.pairEdges) {
      if (list.length / 2 < MIN_BORDER) continue;
      const a = Math.floor(key / 4096);
      const b = key % 4096;
      this.zones[a].neighbors.push(b);
      this.zones[b].neighbors.push(a);
    }
  }

  /** Layout sanity: start zones and the center must be roomy enough. */
  layoutOk(): boolean {
    for (const z of this.zones) {
      if (z.role === 'start' && (!z.alive || z.tiles.length < 230)) return false;
      if (z.role === 'center' && (!z.alive || z.tiles.length < 160)) return false;
    }
    return true;
  }

  // ===== 3. Levels, themes and terrain ==================================================================

  assignLevelsAndThemes(): void {
    const H = this.size / 2;
    const c = (this.size - 1) / 2;
    const starts = this.zones.filter((z) => z.role === 'start');
    const ringRho = starts.reduce((s, z) => s + squircleRadius((z.sx - c) / H, (z.sy - c) / H), 0) / Math.max(1, starts.length);
    // Danger grows toward the center. Graph distance from the center zone is counted through neutral zones
    // only (the ring of start zones must not act as a shortcut): neutral zones touching the center are
    // level 3, the next layer level 2, everything farther out level 1. Zones well inside the start ring
    // are at least level 2.
    const center = this.zones.find((z) => z.alive && z.role === 'center');
    const depth = new Map<number, number>();
    if (center) {
      depth.set(center.id, 0);
      const queue = [center];
      for (let qh = 0; qh < queue.length; qh++) {
        const u = queue[qh];
        const du = depth.get(u.id) as number;
        for (const nb of u.neighbors) {
          const v = this.zones[nb];
          if (!v.alive || v.role === 'start' || depth.has(v.id)) continue;
          depth.set(v.id, du + 1);
          queue.push(v);
        }
      }
    }
    for (const z of this.zones) {
      if (!z.alive) continue;
      if (z.role === 'start') z.level = 0;
      else if (z.role === 'center') z.level = 4;
      else {
        const d = depth.get(z.id) ?? 99;
        const rel = squircleRadius((z.cx - c) / H, (z.cy - c) / H) / ringRho;
        z.level = d <= 1 ? 3 : d === 2 ? 2 : 1;
        if (z.level < 2 && rel < 0.8) z.level = 2;
      }
    }
    // Around the center, strong and medium zones alternate (by angle), so a start zone that borders the
    // inner ring tends to face one of each instead of only strong guards.
    const inner = this.zones
      .filter((z) => z.alive && z.role === 'neutral' && depth.get(z.id) === 1)
      .map((z) => ({ z, a: Math.atan2(z.cy - c, z.cx - c) }))
      .sort((p, q) => p.a - q.a || p.z.id - q.z.id)
      .map((e) => e.z);
    if (inner.length >= 4) {
      inner.forEach((z, k) => {
        if (k % 2 === 1 && z.neighbors.some((nb) => this.zones[nb].role === 'start')) z.level = 2;
      });
    }
    this.chooseLakeZones(center ?? null);

    const rng = this.rng('themes');
    const pickTheme = (z: Zone, weights: Partial<Record<LandTheme, number>>): LandTheme => {
      const items = Object.keys(weights) as LandTheme[];
      const ws = items.map((t) => {
        let wgt = weights[t] ?? 0;
        for (const nb of z.neighbors) if (this.zones[nb].alive && this.zones[nb].theme === t && this.themed.has(nb)) wgt *= 0.15;
        return wgt;
      });
      return rng.weighted(items, ws);
    };
    const order = [
      ...this.zones.filter((z) => z.alive && z.role === 'start'),
      ...this.zones.filter((z) => z.alive && z.role === 'center'),
      ...this.zones.filter((z) => z.alive && z.role === 'neutral'),
    ];
    for (const z of this.zones) if (z.alive && z.role === 'lake') z.theme = 'sand'; // beaches bleed from it
    for (const z of order) {
      if (z.role === 'start') z.theme = pickTheme(z, { grass: 6, dirt: 4 });
      else if (z.role === 'center') z.theme = rng.chance(0.7) ? 'lava' : 'rough';
      else if (z.level <= 1) z.theme = pickTheme(z, { grass: 3, dirt: 3, sand: 2, snow: 2, swamp: 2, rough: 2 });
      else if (z.level === 2) z.theme = pickTheme(z, { sand: 3, snow: 3, swamp: 3, rough: 3, dirt: 1, grass: 1, lava: 1 });
      else z.theme = pickTheme(z, { lava: 3, rough: 3, snow: 2, swamp: 2, sand: 2 });
      this.themed.add(z.id);
    }
  }

  /**
   * Turns a few small, weak neutral zones into lakes. A lake never touches the center or another lake,
   * every neighbor keeps at least two land neighbors, and the land zones stay connected.
   */
  private chooseLakeZones(center: Zone | null): void {
    const rng = this.rng('lake-zones');
    const target = this.size < 80 ? (rng.chance(0.5) ? 1 : 0)
      : this.size < 130 ? rng.int(1, 2)
        : this.size < 170 ? rng.int(2, 3) : rng.int(2, 4);
    const cands = rng.shuffle(this.zones.filter((z) =>
      z.alive && z.role === 'neutral' && z.level <= 2 && z.tiles.length >= 150 && z.tiles.length <= 480 &&
      !(center && z.neighbors.includes(center.id))));
    const landNeighbors = (z: Zone): number => z.neighbors.filter((nb) => this.zones[nb].alive && this.zones[nb].role !== 'lake').length;
    let made = 0;
    for (const z of cands) {
      if (made >= target) break;
      if (z.neighbors.some((nb) => this.zones[nb].role === 'lake')) continue;
      z.role = 'lake';
      if (z.neighbors.some((nb) => landNeighbors(this.zones[nb]) < 2) || !this.landConnected()) {
        z.role = 'neutral';
        continue;
      }
      made++;
    }
  }

  /** Whether all alive land zones form one connected graph. */
  private landConnected(): boolean {
    const land = this.zones.filter((z) => z.alive && z.role !== 'lake');
    if (land.length === 0) return true;
    const seen = new Set<number>([land[0].id]);
    const queue = [land[0]];
    for (let qh = 0; qh < queue.length; qh++) {
      for (const nb of queue[qh].neighbors) {
        const v = this.zones[nb];
        if (!v.alive || v.role === 'lake' || seen.has(nb)) continue;
        seen.add(nb);
        queue.push(v);
      }
    }
    return seen.size === land.length;
  }

  paintTerrain(): void {
    const { w, h, zoneOf, terrain, zones } = this;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const i = y * w + x;
        const z = zones[zoneOf[i]];
        if (z.role === 'lake') {
          terrain[i] = WATER;
          continue;
        }
        const theme = THEMES[z.theme];
        let t = theme.base;
        if (this.patchNoise.fbm(x / 7, y / 7, 3) > theme.patchAt) t = theme.patch;
        // Organic transitions: near another zone, its terrain bleeds in following a noise pattern.
        let otherZone = -1;
        let od = 9;
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            const nx = x + dx;
            const ny = y + dy;
            if (nx < 0 || ny < 0 || nx >= w || ny >= h) continue;
            const oz = zoneOf[ny * w + nx];
            if (oz === z.id) continue;
            const d = Math.max(Math.abs(dx), Math.abs(dy));
            if (d < od) {
              od = d;
              otherZone = oz;
            }
          }
        }
        if (otherZone >= 0) {
          const mix = this.detail.fbm(x / 3.2, y / 3.2, 2);
          if (mix > 0.12 + 0.28 * (od - 1)) t = THEMES[zones[otherZone].theme].base;
        }
        terrain[i] = t;
      }
    }
  }

  // ===== 4. Walls ========================================================================================

  buildWalls(): void {
    const { w, h, zoneOf, wall, obstacles } = this;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const i = y * w + x;
        const edge = Math.min(x, y, w - 1 - x, h - 1 - y);
        const depth = 1 + Math.round(2 * (0.5 + 0.5 * this.styleNoise.fbm(x / 6 + 40, y / 6 - 40, 2)));
        const a = zoneOf[i];
        if (this.zones[a].role === 'lake') continue; // open water, no walls
        // Only land zones get walls between them: a tile whose foreign neighbors all belong to a lake is
        // an open shore (water cannot be crossed, so this never connects two zones).
        let other = -1;
        for (let d = 0; d < 8 && other < 0; d++) {
          const nx = x + DX8[d];
          const ny = y + DY8[d];
          if (nx < 0 || ny < 0 || nx >= w || ny >= h) continue;
          const oz = zoneOf[ny * w + nx];
          if (oz !== a && this.zones[oz].role !== 'lake') other = oz;
        }
        if (other >= 0) {
          wall[i] = 1;
          obstacles[i] = this.wallObstacle(x, y, this.pairForest(a, other));
        } else if (edge < depth) {
          wall[i] = 2;
          obstacles[i] = this.wallObstacle(x, y, THEMES[this.zones[a].theme].borderForest >= 0.5);
        }
        if (edge === 0 && wall[i] === 0) {
          wall[i] = 2;
          obstacles[i] = this.wallObstacle(x, y, false);
        }
      }
    }
  }

  /** Whether the border between two zones is a forest belt (deterministic per pair). */
  private pairForest(a: number, b: number): boolean {
    const ta = THEMES[this.zones[a].theme];
    const tb = THEMES[this.zones[b].theme];
    const p = Math.min(ta.borderForest, tb.borderForest) * 0.5 + Math.max(ta.borderForest, tb.borderForest) * 0.5;
    const key = a < b ? a * 4096 + b : b * 4096 + a;
    return hashSeed('pair-style', this.seed, this.attempt, key) / 4294967296 < p * Math.min(1, ta.borderForest + tb.borderForest);
  }

  private wallObstacle(x: number, y: number, forest: boolean): number {
    const v = this.styleNoise.fbm(x / 4.5, y / 4.5, 2);
    if (forest) return v > 0.42 ? MOUNTAIN : FOREST;
    return v < -0.42 ? ROCKS : MOUNTAIN;
  }

  // ===== 5. Passes ==========================================================================================

  choosePasses(): void {
    const rng = this.rng('passes');
    const keys = [...this.pairEdges.keys()].sort((p, q) => p - q);
    for (const key of keys) {
      const edges = this.pairEdges.get(key) as number[];
      const L = edges.length / 2;
      if (L < MIN_BORDER) continue;
      const za = this.zones[Math.floor(key / 4096)];
      const zb = this.zones[key % 4096];
      if (!za.alive || !zb.alive || za.role === 'lake' || zb.role === 'lake') continue;
      let gaps = 1 + (L >= 24 ? 1 : 0) + (L >= 48 ? 1 : 0);
      if (za.role === 'start' && zb.role === 'start') gaps = 1;
      if (gaps > 1 && rng.chance(0.3)) gaps--;

      const cands: { ta: number; tb: number; m: number; tiles: number[]; route: number[]; score: number }[] = [];
      for (let k = 0; k < L; k++) {
        const ta = edges[2 * k];
        const tb = edges[2 * k + 1];
        const plan = this.planPass(ta, tb, za, zb);
        if (!plan) continue;
        const score = Math.min(this.junctionDistance(ta, za.id, zb.id), 10) + rng.next() * 2.5;
        cands.push({ ta, tb, ...plan, score });
      }
      cands.sort((p, q) => q.score - p.score || p.ta - q.ta);
      const chosen: typeof cands = [];
      for (const cand of cands) {
        if (chosen.length >= gaps) break;
        if (chosen.some((o) => chebyshevIdx(o.m, cand.m, this.w) < 10)) continue;
        if (this.passes.some((p) => chebyshevIdx(p.monster, cand.m, this.w) < 7)) continue;
        chosen.push(cand);
        this.carvePass(za, zb, cand.m, cand.tiles, cand.route, rng, false);
      }
    }
  }

  /** Chebyshev distance (up to 12) from tile i to the nearest tile of a third zone. */
  private junctionDistance(i: number, a: number, b: number): number {
    const { w, h, zoneOf } = this;
    const x = i % w;
    const y = (i - x) / w;
    for (let r = 1; r <= 12; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.max(Math.abs(dx), Math.abs(dy)) !== r) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (nx < 0 || ny < 0 || nx >= w || ny >= h) return r; // map edge counts as a junction
          const z = zoneOf[ny * w + nx];
          if (z !== a && z !== b) return r;
        }
      }
    }
    return 12;
  }

  /**
   * Plans a gap through the wall between border tiles ta (zone a) and tb (zone b). The guard tile is ta
   * or tb, and every carved tile must lie within Chebyshev 1 of it.
   */
  private planPass(ta: number, tb: number, za: Zone, zb: Zone): { m: number; tiles: number[]; route: number[] } | null {
    const w = this.w;
    for (const t of [ta, tb]) {
      const x = t % w;
      const y = (t - x) / w;
      if (!this.inMargin(x, y, 4) || this.wall[t] !== 1) return null;
      // No third zone within the gap's surroundings.
      for (let dy = -2; dy <= 2; dy++) {
        for (let dx = -2; dx <= 2; dx++) {
          const z = this.zoneOf[(y + dy) * w + x + dx];
          if (z !== za.id && z !== zb.id) return null;
        }
      }
    }
    const ca = this.sideCarve(ta, za.id);
    const cb = this.sideCarve(tb, zb.id);
    if (!ca || !cb) return null;
    const tiles = [...ca.tiles, ...cb.tiles];
    const order = zb.level > za.level ? [tb, ta] : [ta, tb];
    for (const m of order) {
      if (tiles.every((t) => chebyshevIdx(t, m, w) <= 1)) {
        const route = [ca.inner, ...[...ca.tiles].reverse(), ...cb.tiles, cb.inner];
        return { m, tiles, route };
      }
    }
    return null;
  }

  /** Wall tiles to open from border tile t into the interior of zone z (at most 2), plus the interior tile reached. */
  private sideCarve(t: number, z: number): SideCarve | null {
    const w = this.w;
    const x = t % w;
    const y = (t - x) / w;
    for (let d = 0; d < 4; d++) {
      const u = (y + DY4[d]) * w + x + DX4[d];
      if (this.zoneOf[u] === z && this.wall[u] === 0 && this.isOpen(u)) return { tiles: [t], inner: u };
    }
    for (let d = 0; d < 4; d++) {
      const ux = x + DX4[d];
      const uy = y + DY4[d];
      const u = uy * w + ux;
      if (this.zoneOf[u] !== z || this.wall[u] !== 1) continue;
      for (let e = 0; e < 4; e++) {
        const v = (uy + DY4[e]) * w + ux + DX4[e];
        if (v === t) continue;
        if (this.zoneOf[v] === z && this.wall[v] === 0 && this.isOpen(v)) return { tiles: [t, u], inner: v };
      }
    }
    return null;
  }

  private carvePass(za: Zone, zb: Zone, m: number, tiles: number[], route: number[], rng: Rng, forced: boolean): void {
    const w = this.w;
    const carved = [...tiles];
    for (const t of tiles) this.openTile(t);
    if (!forced) {
      // Cosmetic widening, still strictly inside the guard's 3x3 zone of control.
      const mx = m % w;
      const my = (m - mx) / w;
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          const q = (my + dy) * w + mx + dx;
          if (this.wall[q] !== 1 || (this.zoneOf[q] !== za.id && this.zoneOf[q] !== zb.id)) continue;
          const touches = carved.some((c) => Math.abs((c % w) - (q % w)) + Math.abs(Math.floor(c / w) - Math.floor(q / w)) === 1);
          if (touches && rng.chance(0.4)) {
            this.openTile(q);
            carved.push(q);
          }
        }
      }
    }
    for (const t of carved) this.reserved[t] |= R_PASS | R_NODECOR;
    for (const t of route) this.reserved[t] |= R_ACCESS;
    const mx = m % w;
    const my = (m - mx) / w;
    this.reserveArea(mx, my, 3, R_NOOBJ);
    this.reserveArea(mx, my, 2, R_NODECOR);
    const level = za.role === 'start' && zb.role === 'start' ? 2 : Math.max(1, za.level, zb.level);
    const pass: Pass = { a: za.id, b: zb.id, monster: m, tiles: carved, route, level, forced };
    this.passes.push(pass);
    za.passes.push(pass);
    zb.passes.push(pass);
  }

  private openTile(t: number): void {
    this.obstacles[t] = 0;
    this.wall[t] = 0;
    if (this.terrain[t] === WATER) this.terrain[t] = THEMES[this.zones[this.zoneOf[t]].theme].base;
  }

  // ===== 6. Thicker walls and connectivity ====================================================================

  thickenWalls(): void {
    const { w, h, wall, obstacles } = this;
    for (const [threshold, minWall] of [[0.22, 1], [0.55, 3]] as const) {
      for (let y = 1; y < h - 1; y++) {
        for (let x = 1; x < w - 1; x++) {
          const i = y * w + x;
          if (wall[i] !== 0 || !this.isOpen(i) || this.reserved[i] !== 0) continue;
          let src = -1;
          for (let d = 0; d < 4; d++) {
            const j = (y + DY4[d]) * w + x + DX4[d];
            if (wall[j] !== 0 && (minWall === 1 || wall[j] === 3) && obstacles[j] !== 0) {
              src = j;
              break;
            }
          }
          if (src < 0) continue;
          if (this.detail.fbm(x / 5 + 100, y / 5, 2) <= threshold) continue;
          if (this.nearPassMonster(i, 3) || !this.canBlock(i)) continue;
          obstacles[i] = obstacles[src];
          wall[i] = 3;
        }
      }
    }
  }

  /** Makes all walkable tiles one 4-connected area: tiny pockets are filled, larger ones get connected. */
  ensureConnectivity(): void {
    const { n, w } = this;
    const comp = new Int32Array(n);
    for (let iter = 0; iter < 12; iter++) {
      comp.fill(-1);
      const sizes: number[] = [];
      const tilesOf: number[][] = [];
      for (let i = 0; i < n; i++) {
        if (comp[i] >= 0 || !this.isOpen(i)) continue;
        const id = sizes.length;
        const tiles = this.floodOpen(i, comp, id);
        sizes.push(tiles.length);
        tilesOf.push(tiles);
      }
      if (sizes.length <= 1) return;
      // Main component: the one holding the most start-zone sites (ties: largest).
      const votes = new Array<number>(sizes.length).fill(0);
      for (const z of this.zones) {
        if (z.role !== 'start' || !z.alive) continue;
        const a = this.nearestOpenInZone(z, Math.round(z.sx), Math.round(z.sy));
        if (a >= 0) votes[comp[a]]++;
      }
      let main = 0;
      for (let c = 1; c < sizes.length; c++) {
        if (votes[c] > votes[main] || (votes[c] === votes[main] && sizes[c] > sizes[main])) main = c;
      }
      let progress = false;
      for (let c = 0; c < sizes.length; c++) {
        if (c === main) continue;
        const tiles = tilesOf[c];
        const hasPass = tiles.some((t) => (this.reserved[t] & R_PASS) !== 0);
        if (tiles.length < 30 && !hasPass) {
          for (const t of tiles) {
            const x = t % w;
            const y = (t - x) / w;
            this.obstacles[t] = this.decorObstacle(this.zones[this.zoneOf[t]], x, y);
            this.wall[t] = 3;
          }
          progress = true;
        } else if (this.connectComponent(tiles, comp, main, false) || this.connectComponent(tiles, comp, main, true)) {
          progress = true;
        }
      }
      if (!progress) return;
    }
  }

  private floodOpen(start: number, comp: Int32Array, id: number): number[] {
    const { w, h, queue } = this;
    const tiles: number[] = [];
    let qh = 0;
    let qt = 0;
    queue[qt++] = start;
    comp[start] = id;
    while (qh < qt) {
      const u = queue[qh++];
      tiles.push(u);
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 4; d++) {
        const vx = ux + DX4[d];
        const vy = uy + DY4[d];
        if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
        const v = vy * w + vx;
        if (comp[v] < 0 && this.isOpen(v)) {
          comp[v] = id;
          queue[qt++] = v;
        }
      }
    }
    return tiles;
  }

  /**
   * Carves the cheapest tunnel from a component to the main component. Without `crossZones` only walls of
   * the zone being tunneled through are opened (one-sided carving never links two zones). With
   * `crossZones` (last resort) a guarded pass is created where the tunnel changes zone.
   */
  private connectComponent(tiles: number[], comp: Int32Array, main: number, crossZones: boolean): boolean {
    const { n, w, h } = this;
    const cost = new Int32Array(n).fill(-1);
    const prev = new Int32Array(n).fill(-1);
    // 0-1 BFS: walking open tiles costs 0, carving a wall costs 1.
    const dq = new Int32Array(n * 2);
    let head = n;
    let tail = n;
    for (const t of tiles) {
      cost[t] = 0;
      dq[tail++] = t;
    }
    let found = -1;
    while (head < tail) {
      const u = dq[head++];
      if (comp[u] === main) {
        found = u;
        break;
      }
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 4; d++) {
        const vx = ux + DX4[d];
        const vy = uy + DY4[d];
        if (vx < 1 || vy < 1 || vx >= w - 1 || vy >= h - 1) continue;
        const v = vy * w + vx;
        const open = this.isOpen(v);
        if (!open) {
          if (this.zones[this.zoneOf[v]].role === 'lake') continue; // lakes are never filled in
          if (this.wall[v] === 2 && !this.inMargin(vx, vy, 2)) continue;
          if (!crossZones && this.zoneOf[v] !== this.zoneOf[u]) continue;
          if (this.nearPassMonster(v, 2)) continue;
        }
        const c = cost[u] + (open ? 0 : 1);
        if (cost[v] >= 0 && cost[v] <= c) continue;
        cost[v] = c;
        prev[v] = u;
        if (open) dq[--head] = v;
        else dq[tail++] = v;
      }
    }
    if (found < 0) return false;
    const path: number[] = [];
    for (let t = found; t >= 0; t = prev[t]) path.push(t);
    let guard = -1;
    for (let k = 0; k < path.length; k++) {
      const t = path[k];
      if (!this.isOpen(t)) {
        this.openTile(t);
        this.reserved[t] |= R_NODECOR;
        if (crossZones && guard < 0 && k > 0 && this.zoneOf[path[k - 1]] !== this.zoneOf[t]) guard = t;
      }
    }
    if (crossZones && guard >= 0) {
      const za = this.zones[this.zoneOf[guard]];
      const other = path.find((t) => this.zoneOf[t] !== za.id);
      const zb = this.zones[other !== undefined ? this.zoneOf[other] : za.id];
      this.carvePass(za, zb, guard, [guard], [], this.rng('forced'), true);
    }
    return true;
  }

  private nearestOpenInZone(z: Zone, x0: number, y0: number): number {
    let best = -1;
    let bd = Infinity;
    for (const t of z.tiles) {
      if (!this.isOpen(t) || this.wall[t] !== 0) continue;
      const d = Math.hypot((t % this.w) - x0, Math.floor(t / this.w) - y0);
      if (d < bd) {
        bd = d;
        best = t;
      }
    }
    return best;
  }

  private computeClearance(): void {
    const { n, w, h, clear, queue } = this;
    clear.fill(255);
    let qt = 0;
    for (let i = 0; i < n; i++) {
      const x = i % w;
      const y = (i - x) / w;
      if (!this.isOpen(i) || this.objBlock[i] || x === 0 || y === 0 || x === w - 1 || y === h - 1) {
        clear[i] = 0;
        queue[qt++] = i;
      }
    }
    let qh = 0;
    while (qh < qt) {
      const u = queue[qh++];
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 8; d++) {
        const vx = ux + DX8[d];
        const vy = uy + DY8[d];
        if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
        const v = vy * w + vx;
        if (clear[v] === 255) {
          clear[v] = Math.min(254, clear[u] + 1);
          queue[qt++] = v;
        }
      }
    }
  }

  // ===== 7a. Towns and hubs =======================================================================================

  placeTowns(): void {
    const rng = this.rng('towns');
    this.computeClearance();
    const siteNames = new Set<string>();
    let k = 0;
    for (const z of this.zones) {
      if (z.role !== 'start' || !z.alive) continue;
      let spot = -1;
      for (const minPass of [8, 7, 6, 5]) {
        spot = this.findTownSpot(z, minPass, rng);
        if (spot >= 0) break;
      }
      if (spot < 0) continue;
      const faction = FACTION_IDS[k++ % FACTION_IDS.length];
      const town = this.makeTown(spot, faction, this.siteName(rng, siteNames), true, rng);
      this.addTown(z, town);
      this.startTowns.push(town);
      this.startGates.push(spot);
    }

    // Neutral towns: roomy neutral zones first, preferably not next to each other; small maps fall back to
    // smaller neutral zones and finally the center.
    const S = this.startTowns.length;
    const want = Math.max(2, Math.round(S * 0.45));
    const byRoom = (zs: Zone[]): Zone[] => zs
      .map((z) => ({ z, s: z.tiles.length * (0.75 + 0.5 * rng.next()) }))
      .sort((p, q) => q.s - p.s || p.z.id - q.z.id)
      .map((cand) => cand.z);
    const neutral = this.zones.filter((z) => z.alive && z.role === 'neutral');
    const roomy = byRoom(neutral.filter((z) => z.tiles.length >= 250));
    const small = byRoom(neutral.filter((z) => z.tiles.length >= 150 && z.tiles.length < 250));
    const central = this.zones.filter((z) => z.alive && z.role === 'center');
    const rounds: [Zone[], boolean, number][] = [
      [roomy, true, 4], [roomy, false, 4], [small, true, 4], [small, false, 3], [central, false, 4], [neutral, false, 3],
    ];
    const chosen: Zone[] = [];
    for (const [pool, strict, minPass] of rounds) {
      for (const z of pool) {
        if (chosen.length >= want) break;
        if (chosen.includes(z)) continue;
        if (strict && chosen.some((o) => o.neighbors.includes(z.id))) continue;
        const spot = this.findTownSpot(z, minPass, rng);
        if (spot < 0) continue;
        const faction = rng.pick(FACTION_IDS);
        this.addTown(z, this.makeTown(spot, faction, this.townName(faction, rng), false, rng));
        chosen.push(z);
      }
    }

    for (const z of this.zones) {
      if (!z.alive || z.hub >= 0) continue;
      z.hub = this.chooseHub(z);
      if (z.hub >= 0) {
        const hx = z.hub % this.w;
        const hy = (z.hub - hx) / this.w;
        this.reserved[z.hub] |= R_ACCESS;
        this.reserveArea(hx, hy, 1, R_NODECOR);
      }
    }
  }

  private findTownSpot(z: Zone, minPassDist: number, rng: Rng): number {
    const { w } = this;
    const tx = (z.sx + z.cx) / 2;
    const ty = (z.sy + z.cy) / 2;
    let best = -1;
    let bs = -Infinity;
    for (const i of z.tiles) {
      const x = i % w;
      const y = (i - x) / w;
      if (!this.inMargin(x, y, 3)) continue;
      // The 5x5 block around the gate must be open interior. Normally it must also be untouched by pass
      // reservations; the relaxed mode (small zones) only keeps the town's own tiles out of them.
      const relaxed = minPassDist < 4;
      let ok = true;
      for (let dy = -2; dy <= 2 && ok; dy++) {
        for (let dx = -2; dx <= 2 && ok; dx++) {
          const j = (y + dy) * w + x + dx;
          if (this.zoneOf[j] !== z.id || this.wall[j] !== 0 || !this.isOpen(j) || this.objAt[j] !== 0) ok = false;
          else if (!relaxed && this.reserved[j] !== 0) ok = false;
          else if (relaxed && (this.reserved[j] & (R_PASS | R_ACCESS)) !== 0) ok = false;
          else if (relaxed && Math.abs(dx) <= 1 && dy >= -1 && dy <= 1 && (this.reserved[j] & R_NOOBJ) !== 0) ok = false;
        }
      }
      if (!ok) continue;
      const pd = this.minPassDist(i);
      if (pd < minPassDist) continue;
      const s = -Math.hypot(x - tx, y - ty) + Math.min(pd, 14) * 0.5 + Math.min(this.clear[i], 6) * 0.6 + rng.next();
      if (s > bs) {
        bs = s;
        best = i;
      }
    }
    return best;
  }

  private addTown(z: Zone, town: TownObj): void {
    const w = this.w;
    this.commit(town);
    z.town = town;
    z.hub = (town.y + 1) * w + town.x;
    for (let dx = -1; dx <= 1; dx++) this.reserved[(town.y + 1) * w + town.x + dx] |= R_ACCESS;
    this.reserveArea(town.x, town.y, 2, R_NODECOR);
    this.reserveArea(town.x, town.y + 1, 2, R_NODECOR);
  }

  private chooseHub(z: Zone): number {
    let best = -1;
    let bs = -Infinity;
    for (const i of z.tiles) {
      if (this.wall[i] !== 0 || !this.isOpen(i) || this.reserved[i] !== 0 || this.objAt[i] !== 0) continue;
      const x = i % this.w;
      const y = (i - x) / this.w;
      const s = Math.min(this.clear[i], 4) * 2 - Math.hypot(x - z.cx, y - z.cy) * 0.6 - (this.minPassDist(i) < 4 ? 8 : 0);
      if (s > bs) {
        bs = s;
        best = i;
      }
    }
    return best;
  }

  private makeTown(i: number, faction: FactionId, name: string, startSite: boolean, rng: Rng): TownObj {
    const x = i % this.w;
    const y = (i - x) / this.w;
    const town: TownObj = {
      id: '', kind: 'town', x, y, name, faction, owner: null,
      buildings: [...NEUTRAL_TOWN_BUILDINGS], builtToday: false, garrison: emptyArmy(), available: {},
      guildSpells: rollGuildSpells(rng), tavernOffers: rollTavernOffers(rng, faction, new Set()), startSite,
    };
    if (!startSite) {
      town.garrison = this.townGarrison(faction, rng);
      applyWeeklyGrowth(town);
    }
    return town;
  }

  /** Neutral town garrison: the faction's tiers 1-4 sized to medium strength. */
  private townGarrison(faction: FactionId, rng: Rng): TownObj['garrison'] {
    const army = emptyArmy();
    const total = rng.range(STRENGTH[2][0], STRENGTH[2][1]);
    const shares = [0.15, 0.2, 0.3, 0.35];
    for (let t = 1; t <= 4; t++) {
      const creature = factionCreature(faction, t);
      const count = Math.max(1, Math.round((total * shares[t - 1]) / creatureValue(getCreature(creature))));
      army[t - 1] = { creature, count };
    }
    return army;
  }

  private siteName(rng: Rng, used: Set<string>): string {
    for (let tries = 0; tries < 200; tries++) {
      const pre = rng.pick(SITE_PREFIX);
      const suf = rng.pick(SITE_SUFFIX);
      if (pre.toLowerCase().endsWith(suf) || pre.toLowerCase() === suf) continue;
      const name = pre + suf;
      if (!used.has(name) && !this.usedTownNames.has(name)) {
        used.add(name);
        this.usedTownNames.add(name);
        return name;
      }
    }
    const name = `Haven ${used.size + 1}`;
    used.add(name);
    return name;
  }

  private townName(faction: FactionId, rng: Rng): string {
    const free = FACTIONS[faction].townNames.filter((t) => !this.usedTownNames.has(t));
    const name = free.length > 0 ? rng.pick(free) : this.siteName(rng, new Set());
    this.usedTownNames.add(name);
    return name;
  }

  // ===== 7b. Lakes ==================================================================================================

  placeLakes(): void {
    const rng = this.rng('lakes');
    this.computeClearance();
    const alive = this.zones.filter((z) => z.alive && z.role !== 'lake');
    const target = Math.max(2, Math.round(alive.length * 0.35));
    const cands = alive.filter((z) => THEMES[z.theme].lakes && (z.role === 'neutral' || (z.role === 'start' && rng.chance(0.3))));
    rng.shuffle(cands);
    let made = 0;
    for (const z of cands) {
      if (made >= target) break;
      if (this.makeLake(z, rng)) made++;
    }
    // Every map gets at least two lakes: fall back to the remaining lake-friendly zones.
    if (made < 2) {
      const rest = rng.shuffle(alive.filter((z) => THEMES[z.theme].lakes && (z.role === 'neutral' || z.role === 'start') && !cands.includes(z)));
      for (const z of rest) {
        if (made >= 2) break;
        if (this.makeLake(z, rng)) made++;
      }
    }
    // Swamps get scattered ponds.
    for (const z of alive) {
      if (z.theme !== 'swamp') continue;
      for (const i of z.tiles) {
        const x = i % this.w;
        const y = (i - x) / this.w;
        if (this.patchNoise.fbm(x / 3 + 50, y / 3 + 50, 2) < 0.38) continue;
        if (this.lakeTileOk(i, z)) this.setWater(i);
      }
    }
    this.paintShores();
  }

  private lakeTileOk(i: number, z: Zone): boolean {
    if (this.zoneOf[i] !== z.id || this.wall[i] !== 0 || !this.isOpen(i) || this.reserved[i] !== 0 || this.objAt[i] !== 0) return false;
    if (z.hub >= 0 && chebyshevIdx(i, z.hub, this.w) <= 3) return false;
    if (this.nearPassMonster(i, 4)) return false;
    return this.canBlock(i);
  }

  private setWater(i: number): void {
    this.terrain[i] = WATER;
    this.obstacles[i] = 0;
  }

  private makeLake(z: Zone, rng: Rng): boolean {
    const w = this.w;
    let center = -1;
    let bs = -Infinity;
    for (const i of z.tiles) {
      if (this.clear[i] < 3 || this.wall[i] !== 0 || this.reserved[i] !== 0) continue;
      if (z.hub >= 0 && chebyshevIdx(i, z.hub, w) < 6) continue;
      if (this.minPassDist(i) < 6) continue;
      const s = Math.min(this.clear[i], 7) + rng.next() * 2;
      if (s > bs) {
        bs = s;
        center = i;
      }
    }
    if (center < 0) return false;
    const cx = center % w;
    const cy = (center - cx) / w;
    const radius = Math.min(this.clear[center] - 1, rng.int(2, 4) + (this.size >= 128 ? 1 : 0));
    const tiles: { i: number; d: number }[] = [];
    for (let dy = -radius - 2; dy <= radius + 2; dy++) {
      for (let dx = -radius - 2; dx <= radius + 2; dx++) {
        const x = cx + dx;
        const y = cy + dy;
        if (!this.inMargin(x, y, 2)) continue;
        const wobble = 1.6 * this.detail.fbm(x / 2.5 + 300, y / 2.5, 2);
        const d = Math.hypot(dx, dy);
        if (d <= radius + wobble) tiles.push({ i: y * w + x, d });
      }
    }
    tiles.sort((p, q) => p.d - q.d || p.i - q.i);
    let placed = 0;
    for (const t of tiles) {
      if (this.lakeTileOk(t.i, z)) {
        this.setWater(t.i);
        placed++;
      }
    }
    return placed >= 5;
  }

  private paintShores(): void {
    const { w, h, terrain } = this;
    for (let y = 1; y < h - 1; y++) {
      for (let x = 1; x < w - 1; x++) {
        const i = y * w + x;
        if (terrain[i] === WATER) continue;
        const theme = this.zones[this.zoneOf[i]].theme;
        if (theme !== 'grass' && theme !== 'dirt') continue;
        let wet = false;
        for (let d = 0; d < 8 && !wet; d++) if (terrain[(y + DY8[d]) * w + x + DX8[d]] === WATER) wet = true;
        if (wet && this.detail.fbm(x / 2 + 70, y / 2, 1) > -0.25) terrain[i] = SAND;
      }
    }
  }

  // ===== 7c. Roads ==================================================================================================

  buildRoads(): void {
    const w = this.w;
    const order = [
      ...this.zones.filter((z) => z.alive && z.town),
      ...this.zones.filter((z) => z.alive && !z.town),
    ];
    for (const z of order) {
      if (z.hub < 0) continue;
      if (z.town) {
        this.roads[z.town.y * w + z.town.x] = 1;
        this.roads[z.hub] = 1;
      }
      const ends = z.passes
        .map((p) => (p.a === z.id ? p.route[0] : p.route[p.route.length - 1]))
        .filter((t) => t !== undefined)
        .map((t) => ({ t, d: chebyshevIdx(t, z.hub, w) }))
        .sort((p, q) => p.d - q.d || p.t - q.t);
      for (const { t } of ends) {
        const path = this.roadPath(z.hub, t, z.id);
        if (path) for (const p of path) this.roads[p] = 1;
      }
    }
    for (const p of this.passes) for (const t of p.route) this.roads[t] = 1;
    for (let i = 0; i < this.n; i++) if (this.roads[i]) this.reserved[i] |= R_ROAD;
    this.computeRoadDistance();
  }

  /** A* for road carving inside one zone: prefers existing roads, meanders with noise, avoids hugging walls. */
  private roadPath(from: number, to: number, zone: number): number[] | null {
    const { n, w, h } = this;
    if (from === to) return [from];
    const g = new Float64Array(n).fill(Infinity);
    const prev = new Int32Array(n).fill(-1);
    const closed = new Uint8Array(n);
    const heap = new MinHeap();
    const tx = to % w;
    const ty = (to - tx) / w;
    const heur = (i: number): number => {
      const x = i % w;
      const y = (i - x) / w;
      const dx = Math.abs(x - tx);
      const dy = Math.abs(y - ty);
      return 2.5 * (Math.max(dx, dy) + 0.414 * Math.min(dx, dy));
    };
    const walkable = (i: number): boolean =>
      this.isOpen(i) && this.objBlock[i] === 0 && (this.zoneOf[i] === zone || (this.reserved[i] & R_PASS) !== 0);
    g[from] = 0;
    heap.push(from, heur(from));
    while (heap.size > 0) {
      const u = heap.pop();
      if (closed[u]) continue;
      closed[u] = 1;
      if (u === to) {
        const path: number[] = [];
        for (let t = to; t >= 0; t = prev[t]) path.push(t);
        return path.reverse();
      }
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 8; d++) {
        const vx = ux + DX8[d];
        const vy = uy + DY8[d];
        if (vx < 1 || vy < 1 || vx >= w - 1 || vy >= h - 1) continue;
        const v = vy * w + vx;
        if (closed[v] || !walkable(v)) continue;
        if (d >= 4 && (!walkable(uy * w + vx) || !walkable(vy * w + ux))) continue; // roads never cut corners
        let step: number;
        if (this.roads[v]) step = 2.5;
        else {
          let nearWall = 0;
          for (let e = 0; e < 4; e++) if (!this.isOpen((vy + DY4[e]) * w + vx + DX4[e])) nearWall = 4;
          step = 6 + 5 * (0.5 + 0.5 * this.roadNoise.fbm(vx / 6, vy / 6, 2)) + nearWall;
        }
        const ng = g[u] + (d >= 4 ? step * 1.414 : step);
        if (ng < g[v]) {
          g[v] = ng;
          prev[v] = u;
          heap.push(v, ng + heur(v));
        }
      }
    }
    return null;
  }

  private computeRoadDistance(): void {
    const { n, w, h, roadDist, queue } = this;
    roadDist.fill(9);
    let qt = 0;
    for (let i = 0; i < n; i++) {
      if (this.roads[i]) {
        roadDist[i] = 0;
        queue[qt++] = i;
      }
    }
    let qh = 0;
    while (qh < qt) {
      const u = queue[qh++];
      if (roadDist[u] >= 8) continue;
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 8; d++) {
        const vx = ux + DX8[d];
        const vy = uy + DY8[d];
        if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
        const v = vy * w + vx;
        if (roadDist[v] > roadDist[u] + 1) {
          roadDist[v] = roadDist[u] + 1;
          queue[qt++] = v;
        }
      }
    }
  }

  // ===== 7d. Objects =================================================================================================

  /** Assigns the next id ('o1', 'o2', ...) and registers the object's tiles. */
  private commit<T extends WorldObject>(obj: T): T {
    const w = this.w;
    obj.id = `o${this.objects.length + 1}`;
    this.objects.push(obj);
    const idx = this.objects.length;
    const tiles: [number, number][] = [[obj.x, obj.y], ...OBJECT_FOOTPRINTS[obj.kind].map(([dx, dy]) => [obj.x + dx, obj.y + dy] as [number, number])];
    for (const [x, y] of tiles) {
      const t = y * w + x;
      this.objAt[t] = idx;
      if (obj.kind !== 'monster') this.objBlock[t] = 1; // monsters stay walkable (they can be defeated)
      for (let dy = -3; dy <= 3; dy++) {
        for (let dx = -3; dx <= 3; dx++) {
          const nx = x + dx;
          const ny = y + dy;
          if (nx >= 0 && ny >= 0 && nx < w && ny < this.h) this.crowd[ny * w + nx] = Math.min(255, this.crowd[ny * w + nx] + 1);
        }
      }
    }
    // Keep the immediate surroundings of every visit tile free of decor and water.
    this.reserveArea(obj.x, obj.y, 1, R_NODECOR);
    return obj;
  }

  /** Visit-tile access tiles (walkable neighbors from which the object can be entered). */
  private accessTiles(kind: ObjKind, x: number, y: number): number[] {
    const w = this.w;
    if (kind === 'town') return [(y + 1) * w + x];
    if (kind === 'mine' || kind === 'dwelling') return [y * w + x + 1, (y + 1) * w + x];
    return [y * w + x + 1, y * w + x - 1, (y + 1) * w + x, (y - 1) * w + x];
  }

  /**
   * Whether a non-monster object fits with its visit tile at i: every tile inside the 1-tile map margin,
   * walkable, in the zone, unreserved, spaced from other objects, with a free access tile, and blocking
   * none of its tiles may disconnect the walkable area.
   */
  private canPlaceAt(kind: ObjKind, i: number, z: Zone): boolean {
    const w = this.w;
    const x = i % w;
    const y = (i - x) / w;
    const tiles = [i, ...OBJECT_FOOTPRINTS[kind].map(([dx, dy]) => (y + dy) * w + x + dx)];
    for (const t of tiles) {
      const tx = t % w;
      const ty = (t - tx) / w;
      if (!this.inMargin(tx, ty, 1)) return false;
      if (this.zoneOf[t] !== z.id || this.wall[t] !== 0 || !this.isOpen(t)) return false;
      if ((this.reserved[t] & (R_ROAD | R_PASS | R_ACCESS | R_NOOBJ)) !== 0 || this.objAt[t] !== 0) return false;
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) if (this.objAt[(ty + dy) * w + tx + dx] !== 0) return false;
      }
    }
    const access = this.accessTiles(kind, x, y).filter((a) => this.transit(a % w, Math.floor(a / w)) && !tiles.includes(a));
    if (access.length === 0) return false;
    if (kind === 'town' && access[0] !== (y + 1) * w + x) return false;
    // Tentatively block tile by tile; every step must keep the walkable area connected.
    const done: number[] = [];
    let ok = true;
    for (const t of tiles) {
      if (!this.canBlock(t)) {
        ok = false;
        break;
      }
      this.objBlock[t] = 1;
      done.push(t);
    }
    for (const t of done) this.objBlock[t] = 0;
    return ok;
  }

  /** Whether a monster may stand on tile i (guarding `target`, or free-standing when target is null). */
  private canPlaceMonster(i: number, z: Zone, target: WorldObject | null): boolean {
    const w = this.w;
    const x = i % w;
    const y = (i - x) / w;
    if (!this.inMargin(x, y, 1) || this.zoneOf[i] !== z.id || this.wall[i] !== 0 || !this.isOpen(i)) return false;
    if (this.objAt[i] !== 0 || (this.reserved[i] & (R_ROAD | R_PASS | R_NOOBJ)) !== 0) return false;
    if ((this.reserved[i] & R_ACCESS) !== 0 && !target) return false;
    const targetIdx = target ? this.objects.indexOf(target) + 1 : -1;
    for (let dy = -1; dy <= 1; dy++) {
      for (let dx = -1; dx <= 1; dx++) {
        const q = (y + dy) * w + x + dx;
        if (this.objAt[q] !== 0 && this.objAt[q] !== targetIdx) return false;
        // The zone of control must not cover access tiles of other objects (town fronts, hubs...).
        if ((this.reserved[q] & R_ACCESS) !== 0) {
          if (!target || Math.max(Math.abs((q % w) - target.x), Math.abs(Math.floor(q / w) - target.y)) > 1) return false;
        }
        if (!target && this.roads[q]) return false;
      }
    }
    for (const g of this.startGates) if (chebyshevIdx(i, g, w) < START_GATE_MONSTER_DIST) return false;
    return true;
  }

  /** BFS walking distances (8-dir, corner rule) from the zone hub over walkable tiles of the zone. */
  private computeZoneDistances(z: Zone): void {
    const { w, h, dist, queue } = this;
    dist.fill(-1);
    if (z.hub < 0) return;
    let qh = 0;
    let qt = 0;
    dist[z.hub] = 0;
    queue[qt++] = z.hub;
    while (qh < qt) {
      const u = queue[qh++];
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 8; d++) {
        const vx = ux + DX8[d];
        const vy = uy + DY8[d];
        if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
        const v = vy * w + vx;
        if (dist[v] >= 0 || this.zoneOf[v] !== z.id || !this.transit(vx, vy)) continue;
        if (d >= 4 && !this.transit(vx, uy) && !this.transit(ux, vy)) continue;
        dist[v] = dist[u] + 1;
        queue[qt++] = v;
      }
    }
  }

  private findSpot(z: Zone, spec: PlaceSpec, rng: Rng): number {
    const cands: { i: number; s: number; inBand: boolean }[] = [];
    const [b0, b1] = spec.band;
    const roadPref = spec.road ?? 0;
    for (const i of z.tiles) {
      const d = this.dist[i];
      if (d < 0 || this.objAt[i] !== 0 || this.wall[i] !== 0) continue;
      if ((this.reserved[i] & (R_ROAD | R_PASS | R_ACCESS | R_NOOBJ)) !== 0) continue;
      let s = 0;
      if (d < b0) s -= (b0 - d) * 3;
      else if (d > b1) s -= (d - b1) * 2;
      const rd = this.roadDist[i];
      if (roadPref > 0) s += roadPref * (rd === 1 ? 4 : rd === 2 ? 2 : 0);
      s -= this.crowd[i] * 0.35;
      s += rng.next() * 2.5;
      cands.push({ i, s, inBand: d >= b0 - 1 && d <= b1 + 1 });
    }
    cands.sort((p, q) => q.s - p.s || p.i - q.i);
    if (spec.strict) {
      for (const c of cands) if (c.inBand && this.canPlaceAt(spec.kind, c.i, z)) return c.i;
    }
    for (const c of cands) if (this.canPlaceAt(spec.kind, c.i, z)) return c.i;
    return -1;
  }

  private place(z: Zone, spec: PlaceSpec, rng: Rng): WorldObject | null {
    const spot = this.findSpot(z, spec, rng);
    if (spot < 0) return null;
    const obj = this.commit(spec.make(spot % this.w, Math.floor(spot / this.w)));
    if (spec.guard !== undefined) this.placeGuard(obj, z, spec.guard, rng);
    return obj;
  }

  /** Puts a monster next to the object's visit tile (so the visit tile is in its zone of control). */
  private placeGuard(obj: WorldObject, z: Zone, level: number, rng: Rng): MonsterObj | null {
    const w = this.w;
    let best = -1;
    let bs = -Infinity;
    for (let d = 0; d < 8; d++) {
      const x = obj.x + DX8[d];
      const y = obj.y + DY8[d];
      const i = y * w + x;
      if (!this.canPlaceMonster(i, z, obj)) continue;
      let roadsInZoc = 0;
      for (let e = 0; e < 8; e++) if (this.roads[(y + DY8[e]) * w + x + DX8[e]]) roadsInZoc++;
      const s = -(this.dist[i] >= 0 ? this.dist[i] : 50) - roadsInZoc * 3 + rng.next() * 0.5;
      if (s > bs) {
        bs = s;
        best = i;
      }
    }
    if (best < 0) return null;
    return this.commit(this.makeMonster(best % w, Math.floor(best / w), level, rng));
  }

  private placeFreeMonster(z: Zone, level: number, band: [number, number], rng: Rng): MonsterObj | null {
    const cands: { i: number; s: number }[] = [];
    for (const i of z.tiles) {
      const d = this.dist[i];
      if (d < 0) continue;
      let s = 0;
      if (d < band[0]) s -= (band[0] - d) * 3;
      else if (d > band[1]) s -= (d - band[1]) * 2;
      s -= this.crowd[i] * 0.3;
      s += (this.roadDist[i] === 2 ? 2 : 0) + rng.next() * 3;
      cands.push({ i, s });
    }
    cands.sort((p, q) => q.s - p.s || p.i - q.i);
    for (const c of cands) {
      if (this.canPlaceMonster(c.i, z, null)) return this.commit(this.makeMonster(c.i % this.w, Math.floor(c.i / this.w), level, rng));
    }
    return null;
  }

  private makeMonster(x: number, y: number, level: number, rng: Rng, range?: [number, number]): MonsterObj {
    const [lo, hi] = range ?? STRENGTH[Math.max(0, Math.min(4, level))];
    const target = rng.range(lo, hi);
    const cands = CREATURE_LIST.map((c) => ({ c, v: creatureValue(c) })).filter(({ v }) => {
      const cnt = Math.round(target / v);
      return cnt >= 4 && cnt <= 60;
    });
    const pool = cands.length > 0 ? cands : CREATURE_LIST.map((c) => ({ c, v: creatureValue(c) }));
    const weights = pool.map(({ c, v }) => {
      const cnt = target / v;
      let wgt = cnt >= 8 && cnt <= 35 ? 3 : 1;
      if (c.faction === 'neutral') wgt *= 1.4;
      return wgt;
    });
    const pick = rng.weighted(pool, weights);
    const count = Math.max(1, Math.min(999, Math.round(target / pick.v)));
    return { id: '', kind: 'monster', x, y, creature: pick.c.id, count };
  }

  // ----- Object factories -----

  private mine(resource: ResourceId): (x: number, y: number) => MineObj {
    return (x, y) => ({ id: '', kind: 'mine', x, y, resource, owner: null });
  }

  private resourcePile(resource: ResourceId, level: number, rng: Rng): (x: number, y: number) => ResourceObj {
    const L = Math.max(0, Math.min(4, level));
    let amount: number;
    if (resource === 'gold') amount = 100 * rng.int([3, 4, 5, 7, 10][L], [7, 8, 10, 12, 15][L]);
    else if (resource === 'wood' || resource === 'ore') amount = rng.int([4, 5, 5, 6, 8][L], [7, 8, 10, 10, 12][L]);
    else amount = rng.int([2, 2, 3, 3, 4][L], [3, 4, 5, 6, 8][L]);
    return (x, y) => ({ id: '', kind: 'resource', x, y, resource, amount });
  }

  private chest(level: number, rng: Rng): (x: number, y: number) => ChestObj {
    const L = Math.max(0, Math.min(4, level));
    const gold = 250 * rng.int([2, 3, 4, 6, 8][L], [4, 5, 6, 8, 12][L]);
    const xp = 50 * rng.int([5, 8, 12, 20, 30][L], [10, 15, 20, 30, 50][L]);
    return (x, y) => ({ id: '', kind: 'chest', x, y, gold, xp });
  }

  private artifact(rarity: 'minor' | 'major' | 'relic', rng: Rng): (x: number, y: number) => ArtifactObj {
    const pool = ARTIFACT_LIST.filter((a) => a.rarity === rarity);
    const minUse = Math.min(...pool.map((a) => this.artifactUse.get(a.id) ?? 0));
    const fresh = pool.filter((a) => (this.artifactUse.get(a.id) ?? 0) === minUse);
    const art = rng.pick(fresh);
    this.artifactUse.set(art.id, (this.artifactUse.get(art.id) ?? 0) + 1);
    return (x, y) => ({ id: '', kind: 'artifact', x, y, artifact: art.id });
  }

  private dwelling(tier: number, rng: Rng): (x: number, y: number) => DwellingObj {
    const pool = CREATURE_LIST.filter((c) => c.tier === tier);
    const c = rng.pick(pool.length > 0 ? pool : CREATURE_LIST.filter((d) => d.tier === 1));
    return (x, y) => ({ id: '', kind: 'dwelling', x, y, creature: c.id, available: c.growth, owner: null });
  }

  private shrine(spell: SpellId): (x: number, y: number) => ShrineObj {
    return (x, y) => ({ id: '', kind: 'shrine', x, y, spell });
  }

  private statue(stat: PrimaryStat): (x: number, y: number) => StatueObj {
    return (x, y) => ({ id: '', kind: 'statue', x, y, stat, visitedBy: [] });
  }

  private well(): (x: number, y: number) => WellObj {
    return (x, y) => ({ id: '', kind: 'well', x, y, visitedToday: [] });
  }

  // ----- Zone plans -----

  populate(): void {
    const rng = this.rng('objects');
    const zonesInOrder = [
      ...this.zones.filter((z) => z.alive && z.role === 'start'),
      ...this.zones.filter((z) => z.alive && z.role === 'neutral'),
      ...this.zones.filter((z) => z.alive && z.role === 'center'),
    ];
    for (const z of zonesInOrder) {
      this.computeZoneDistances(z);
      if (z.role === 'start') this.populateStart(z, rng);
      else if (z.role === 'center') this.populateCenter(z, rng);
      else this.populateNeutral(z, rng);
    }
    this.ensureAllMineTypes(rng);
    this.placeShrines(rng);
    this.placeExtras(rng);
    this.placePortals(rng);
    this.placePassGuards(rng);
  }

  private populateStart(z: Zone, rng: Rng): void {
    this.place(z, { kind: 'mine', band: [6, 10], road: 1, strict: true, make: this.mine('wood') }, rng);
    this.place(z, { kind: 'mine', band: [6, 10], road: 1, strict: true, make: this.mine('ore') }, rng);
    for (const r of ['wood', 'ore', 'gold'] as const) {
      this.place(z, { kind: 'resource', band: [3, 9], road: 0.3, make: this.resourcePile(r, 0, rng) }, rng);
    }
    this.place(z, { kind: 'resource', band: [8, 14], make: this.resourcePile(rng.pick(['gold', 'aether', 'moonstone'] as const), 0, rng), guard: 0 }, rng);
    this.place(z, { kind: 'chest', band: [8, 15], make: this.chest(0, rng), guard: 0 }, rng);
    if (rng.chance(0.75)) this.place(z, { kind: 'dwelling', band: [7, 14], road: 1, make: this.dwelling(rng.int(1, 2), rng) }, rng);
    if (rng.chance(0.45)) this.place(z, { kind: 'artifact', band: [9, 16], make: this.artifact('minor', rng), guard: 0 }, rng);
    if (rng.chance(0.5)) {
      this.place(z, rng.chance(0.5)
        ? { kind: 'well', band: [5, 13], road: 0.6, make: this.well() }
        : { kind: 'statue', band: [5, 13], road: 0.6, make: this.statue(rng.pick(PRIMARY_STATS)) }, rng);
    }
    this.placeFreeMonster(z, 0, [9, 18], rng);
  }

  private populateNeutral(z: Zone, rng: Rng): void {
    const L = z.level;
    const mineTypes: ResourceId[] = L <= 1
      ? [rng.pick(['wood', 'ore', 'gold', 'wood', 'ore'] as const)]
      : L === 2 ? [rng.pick(['gold', 'aether', 'moonstone'] as const), rng.pick(['wood', 'ore', 'gold'] as const)]
        : ['gold', rng.pick(['aether', 'moonstone'] as const)];
    if (L <= 1 && rng.chance(0.5)) mineTypes.push(rng.pick(['aether', 'moonstone', 'gold'] as const));
    for (const res of mineTypes) {
      const guarded = L >= 2 || rng.chance(0.5);
      this.place(z, { kind: 'mine', band: [3, 14], road: 0.8, make: this.mine(res), guard: guarded ? L : undefined }, rng);
    }
    const tier = L <= 1 ? rng.int(1, 2) : L === 2 ? rng.int(2, 3) : rng.int(3, 4);
    this.place(z, { kind: 'dwelling', band: [3, 14], road: 1, make: this.dwelling(tier, rng), guard: tier >= 3 ? L : undefined }, rng);
    const chests = L <= 1 ? 1 : L === 2 ? rng.int(1, 2) : 2;
    for (let k = 0; k < chests; k++) {
      this.place(z, { kind: 'chest', band: [5, 18], make: this.chest(L, rng), guard: L >= 2 || rng.chance(0.6) ? L : undefined }, rng);
    }
    const rarity: 'minor' | 'major' | null = L <= 1 ? (rng.chance(0.4) ? 'minor' : null)
      : L === 2 ? (rng.chance(0.75) ? (rng.chance(0.5) ? 'minor' : 'major') : null)
        : (rng.chance(0.9) ? 'major' : 'minor');
    if (rarity) this.place(z, { kind: 'artifact', band: [6, 20], make: this.artifact(rarity, rng), guard: L }, rng);
    const piles = rng.int(2, 3);
    const pileTypes: ResourceId[] = ['gold', 'wood', 'ore', 'aether', 'moonstone'];
    for (let k = 0; k < piles; k++) {
      this.place(z, { kind: 'resource', band: [3, 16], road: 0.2, make: this.resourcePile(rng.pick(pileTypes), L, rng), guard: rng.chance(0.3) ? L : undefined }, rng);
    }
    if (rng.chance(0.35)) {
      this.place(z, rng.chance(0.5)
        ? { kind: 'well', band: [3, 14], road: 0.5, make: this.well() }
        : { kind: 'statue', band: [3, 14], road: 0.5, make: this.statue(rng.pick(PRIMARY_STATS)) }, rng);
    }
    this.placeFreeMonster(z, L, [5, 20], rng);
  }

  private populateCenter(z: Zone, rng: Rng): void {
    const relics = this.size >= 140 ? 2 : 1;
    for (let k = 0; k < relics; k++) this.place(z, { kind: 'artifact', band: [4, 14], make: this.artifact('relic', rng), guard: 4 }, rng);
    this.place(z, { kind: 'mine', band: [3, 14], road: 0.8, make: this.mine('gold'), guard: 4 }, rng);
    this.place(z, { kind: 'mine', band: [3, 14], road: 0.8, make: this.mine(rng.pick(['aether', 'moonstone'] as const)), guard: 3 }, rng);
    for (let k = 0; k < 2; k++) this.place(z, { kind: 'chest', band: [4, 16], make: this.chest(4, rng), guard: 4 }, rng);
    for (let k = 0; k < 3; k++) {
      this.place(z, { kind: 'resource', band: [3, 16], make: this.resourcePile(rng.pick(['gold', 'aether', 'moonstone'] as const), 4, rng), guard: k === 0 ? 3 : undefined }, rng);
    }
    this.place(z, { kind: 'dwelling', band: [3, 14], road: 1, make: this.dwelling(4, rng), guard: 3 }, rng);
    this.placeFreeMonster(z, 4, [4, 16], rng);
  }

  /** Makes sure every mine type exists at least once (mines of a missing type go to rich zones). */
  private ensureAllMineTypes(rng: Rng): void {
    const have = new Set(this.objects.filter((o): o is MineObj => o.kind === 'mine').map((m) => m.resource));
    const types: ResourceId[] = ['gold', 'wood', 'ore', 'aether', 'moonstone'];
    for (const res of types) {
      if (have.has(res)) continue;
      const zs = this.zones.filter((z) => z.alive && (z.role === 'neutral' || z.role === 'center')).sort((a, b) => b.level - a.level || a.id - b.id);
      for (const z of zs) {
        this.computeZoneDistances(z);
        if (this.place(z, { kind: 'mine', band: [3, 16], road: 0.8, make: this.mine(res), guard: Math.max(1, z.level) }, rng)) break;
      }
    }
  }

  /** Shrines teaching every spell at least once: low circles near starts, high circles in rich zones. */
  private placeShrines(rng: Rng): void {
    const alive = this.zones.filter((z) => z.alive && z.role !== 'lake');
    const total = Math.max(SPELL_LIST.length, Math.round(alive.length * 0.6));
    const spells: SpellId[] = SPELL_LIST.map((s) => s.id);
    while (spells.length < total) spells.push(rng.pick(SPELL_LIST).id);
    const perZone = new Map<number, number>();
    for (const spell of spells) {
      const level = SPELL_LIST.find((s) => s.id === spell)?.level ?? 1;
      const pref = (z: Zone): number => {
        const ideal = level === 1 ? 0.5 : level === 2 ? 2 : 3.5;
        return -Math.abs(z.level - ideal) * 2 - (perZone.get(z.id) ?? 0) * 3 + rng.next() * 1.5;
      };
      const order = alive.map((z) => ({ z, s: pref(z) })).sort((p, q) => q.s - p.s || p.z.id - q.z.id);
      for (const { z } of order) {
        if ((perZone.get(z.id) ?? 0) >= 2) continue;
        this.computeZoneDistances(z);
        if (this.place(z, { kind: 'shrine', band: [4, 14], road: 0.5, make: this.shrine(spell) }, rng)) {
          perZone.set(z.id, (perZone.get(z.id) ?? 0) + 1);
          break;
        }
      }
    }
  }

  /** Tops up statues and wells so every map has a few of each. */
  private placeExtras(rng: Rng): void {
    const alive = this.zones.filter((z) => z.alive && z.role !== 'lake');
    const want = Math.max(2, Math.round(alive.length / 6));
    for (const kind of ['statue', 'well'] as const) {
      let have = this.objects.filter((o) => o.kind === kind).length;
      const order = rng.shuffle([...alive]);
      for (const z of order) {
        if (have >= want) break;
        this.computeZoneDistances(z);
        const spec: PlaceSpec = kind === 'well'
          ? { kind, band: [3, 14], road: 0.5, make: this.well() }
          : { kind, band: [3, 14], road: 0.5, make: this.statue(rng.pick(PRIMARY_STATS)) };
        if (this.place(z, spec, rng)) have++;
      }
    }
  }

  /**
   * 1-3 portal pairs linking distant zones (preferably weak and medium neutral zones). A pair is only
   * committed once both ends have a valid spot, so a failed attempt leaves nothing behind.
   */
  private placePortals(rng: Rng): void {
    const pairs = this.size < 80 ? 1 : this.size < 130 ? 2 : 3;
    const alive = this.zones.filter((z) => z.alive && z.role !== 'lake');
    const pools: [Zone[], number][] = [
      [alive.filter((z) => z.role === 'neutral' && z.level <= 2), 0.35],
      [alive.filter((z) => z.role === 'neutral'), 0.3],
      [alive.filter((z) => z.role !== 'center'), 0.25],
    ];
    const spec: PlaceSpec = { kind: 'portal', band: [3, 12], road: 0.6, make: (x, y) => ({ id: '', kind: 'portal', x, y, target: '' }) };
    const used = new Set<number>();
    const gap = (a: Zone, b: Zone): number => Math.hypot(a.cx - b.cx, a.cy - b.cy);
    let made = 0;
    for (const [pool, minGap] of pools) {
      while (made < pairs) {
        const avail = pool.filter((z) => !used.has(z.id));
        let placed = false;
        for (const za of rng.shuffle([...avail])) {
          const others = avail
            .filter((z) => z !== za && gap(za, z) >= this.size * minGap)
            .sort((p, q) => gap(za, q) - gap(za, p) || p.id - q.id);
          if (others.length === 0) continue;
          this.computeZoneDistances(za);
          const sa = this.findSpot(za, spec, rng);
          if (sa < 0) continue;
          for (const zb of others.slice(0, 4)) {
            this.computeZoneDistances(zb);
            const sb = this.findSpot(zb, spec, rng);
            if (sb < 0) continue;
            const pa = this.commit(spec.make(sa % this.w, Math.floor(sa / this.w)) as PortalObj);
            const pb = this.commit(spec.make(sb % this.w, Math.floor(sb / this.w)) as PortalObj);
            pa.target = pb.id;
            pb.target = pa.id;
            used.add(za.id);
            used.add(zb.id);
            if (rng.chance(0.5) && za.role !== 'start') {
              this.computeZoneDistances(za);
              this.placeGuard(pa, za, Math.max(1, za.level), rng);
            }
            placed = true;
            break;
          }
          if (placed) break;
        }
        if (!placed) break;
        made++;
      }
      if (made > 0) break; // fall back to wider pools only when no pair could be placed at all
    }
  }

  private placePassGuards(rng: Rng): void {
    const w = this.w;
    for (const p of this.passes) {
      const za = this.zones[p.a];
      const zb = this.zones[p.b];
      const range = za.role === 'start' && zb.role === 'start' ? START_PASS_STRENGTH : undefined;
      const m = this.makeMonster(p.monster % w, Math.floor(p.monster / w), p.level, rng, range);
      if (this.objAt[p.monster] !== 0) continue;
      this.commit(m);
    }
  }

  // ===== 7e. Decor ====================================================================================================

  private decorObstacle(z: Zone, x: number, y: number): number {
    const t = THEMES[z.theme];
    const v = 0.5 + 0.5 * this.styleNoise.fbm(x / 3 + 11, y / 3 - 7, 2);
    if (v < t.forest) return FOREST;
    if ((z.theme === 'rough' || z.theme === 'lava' || z.theme === 'snow') && v > 0.82) return MOUNTAIN;
    return ROCKS;
  }

  placeDecor(): void {
    const rng = this.rng('decor');
    const w = this.w;
    for (const z of this.zones) {
      if (!z.alive || z.role === 'lake') continue;
      const theme = THEMES[z.theme];
      const interior = z.tiles.filter((i) => this.wall[i] === 0 && this.isOpen(i) && this.objAt[i] === 0);
      const budget = Math.round(interior.length * theme.decor);
      const scored = interior.map((i) => {
        const x = i % w;
        const y = (i - x) / w;
        return { i, s: this.decorNoise.fbm(x / 6.5, y / 6.5, 3) + rng.next() * 0.12 };
      }).sort((p, q) => q.s - p.s || p.i - q.i);
      let placed = 0;
      for (const { i, s } of scored) {
        if (placed >= budget || s < 0.05) break;
        if (this.reserved[i] & (R_ROAD | R_PASS | R_ACCESS | R_NODECOR)) continue;
        if (this.roadDist[i] <= 1 && rng.next() < 0.85) continue;
        if (z.hub >= 0 && chebyshevIdx(i, z.hub, w) <= 2) continue;
        if (!this.canBlock(i)) continue;
        const x = i % w;
        this.obstacles[i] = this.decorObstacle(z, x, (i - x) / w);
        placed++;
      }
      // A few lone rocks / trees for texture.
      const singles = Math.round(interior.length * 0.006);
      for (let k = 0; k < singles; k++) {
        const i = rng.pick(interior);
        if (!this.isOpen(i) || this.reserved[i] & (R_ROAD | R_PASS | R_ACCESS | R_NODECOR) || this.roadDist[i] <= 1) continue;
        if (!this.canBlock(i)) continue;
        const x = i % w;
        this.obstacles[i] = this.decorObstacle(z, x, (i - x) / w) === FOREST && rng.chance(0.5) ? FOREST : ROCKS;
      }
    }
  }

  // ===== Diagnostics ===================================================================================================

  countLeaks(): number {
    const { w, h, zoneOf } = this;
    const zoc = new Uint8Array(this.n);
    for (const p of this.passes) {
      const mx = p.monster % w;
      const my = (p.monster - mx) / w;
      for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) zoc[(my + dy) * w + mx + dx] = 1;
    }
    let leaks = 0;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const i = y * w + x;
        if (!this.isOpen(i)) continue;
        for (const j of [x + 1 < w ? i + 1 : -1, y + 1 < h ? i + w : -1]) {
          if (j < 0 || zoneOf[j] === zoneOf[i] || !this.isOpen(j)) continue;
          if (!zoc[i] || !zoc[j]) leaks++;
        }
      }
    }
    return leaks;
  }

  mapName(rng: Rng): string {
    if (rng.chance(0.65)) return `The ${rng.pick(MAP_ADJ)} ${rng.pick(MAP_NOUN)}`;
    return `The ${rng.pick(MAP_NOUN)} of ${rng.pick(MAP_PLACE)}`;
  }
}

// ----- Public API ----------------------------------------------------------------------------------------

function clampSize(size: number): number {
  const s = Math.round(Number.isFinite(size) ? size : 96);
  return Math.max(MIN_SIZE, Math.min(MAX_SIZE, s));
}

/** Generates a world plus diagnostics (used by scripts/map-preview.ts and tests). */
export function generateWorldWithDebug(opts: WorldGenOptions): { world: GeneratedWorld; debug: WorldGenDebug } {
  const size = clampSize(opts.size);
  const seed = opts.seed >>> 0;
  let b: WorldBuilder | null = null;
  let attempt = 0;
  for (; attempt < 8; attempt++) {
    const cand = new WorldBuilder(seed, size, attempt);
    cand.placeSites();
    cand.assignZones();
    b = cand;
    if (cand.layoutOk()) break;
  }
  const builder = b as WorldBuilder;
  const t = (label: string, fn: () => void): void => builder.time(label, fn);
  t('themes', () => builder.assignLevelsAndThemes());
  t('terrain', () => builder.paintTerrain());
  t('walls', () => builder.buildWalls());
  t('passes', () => builder.choosePasses());
  t('thicken', () => builder.thickenWalls());
  t('connect', () => builder.ensureConnectivity());
  t('towns', () => builder.placeTowns());
  t('lakes', () => builder.placeLakes());
  t('roads', () => builder.buildRoads());
  t('objects', () => builder.populate());
  t('decor', () => builder.placeDecor());

  const name = opts.name ?? builder.mapName(new Rng(hashSeed('aethra-name', seed, size)));
  const map = encodeMap({ width: size, height: size, terrain: builder.terrain, obstacles: builder.obstacles, roads: builder.roads }, name, seed);
  const world: GeneratedWorld = {
    map,
    objects: builder.objects,
    startTownIds: builder.startTowns.map((tw) => tw.id),
  };
  const debug: WorldGenDebug = {
    attempts: attempt + 1,
    zoneOf: builder.zoneOf,
    zones: builder.zones.filter((z) => z.alive).map((z) => ({
      id: z.id, role: z.role, level: z.level, theme: z.theme, area: z.tiles.length,
      x: Math.round(z.cx), y: Math.round(z.cy), neighbors: [...z.neighbors],
    })),
    passes: builder.passes.map((p) => ({
      a: p.a, b: p.b, x: p.monster % size, y: Math.floor(p.monster / size), level: p.level, forced: p.forced,
    })),
    leaks: builder.countLeaks(),
    timings: builder.timings,
  };
  return { world, debug };
}

/** Generates a complete, deterministic world for a seed (SPEC 3.4). */
export function generateWorld(opts: WorldGenOptions): GeneratedWorld {
  return generateWorldWithDebug(opts).world;
}

// ----- Validation ----------------------------------------------------------------------------------------

/**
 * Checks the structural invariants of a generated world and returns a list of problems (empty = valid):
 * object tiles inside the map (1-tile margin) on walkable terrain, no overlaps, object spacing, free tile
 * below every town gate, start sites, unguarded start gates (gate + 3 tiles), every visit tile reachable
 * from every start town (monsters count as passable, other visit tiles are terminal), paired portals,
 * all mine types and all spells present, valid data ids.
 */
export function validateWorld(world: GeneratedWorld): string[] {
  const problems: string[] = [];
  const { map, objects } = world;
  const w = map.width;
  const h = map.height;
  const n = w * h;
  if (map.terrain.length !== n || map.obstacles.length !== n || map.roads.length !== n) {
    return [`map layers have wrong length (expected ${n})`];
  }
  const terrain = new Uint8Array(n);
  const obstacles = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    terrain[i] = map.terrain.charCodeAt(i) - 48;
    obstacles[i] = map.obstacles.charCodeAt(i) - 48;
    if (terrain[i] > 7 || obstacles[i] > 3) problems.push(`invalid layer digit at tile ${i}`);
    const r = map.roads.charCodeAt(i) - 48;
    if (r !== 0 && r !== 1) problems.push(`invalid road digit at tile ${i}`);
  }
  const walkable = (i: number): boolean => terrain[i] !== WATER && obstacles[i] === 0;

  // Ids and tile occupancy.
  const owner = new Int32Array(n).fill(-1);
  const footprint = new Uint8Array(n);
  const byId = new Map<string, WorldObject>();
  objects.forEach((o, k) => {
    if (o.id !== `o${k + 1}`) problems.push(`object ${k} has id ${o.id}, expected o${k + 1}`);
    byId.set(o.id, o);
    const tiles: [number, number][] = [[o.x, o.y], ...OBJECT_FOOTPRINTS[o.kind].map(([dx, dy]) => [o.x + dx, o.y + dy] as [number, number])];
    tiles.forEach(([x, y], t) => {
      if (x < 1 || y < 1 || x > w - 2 || y > h - 2) {
        problems.push(`${o.id} (${o.kind}) tile ${x},${y} outside the 1-tile margin`);
        return;
      }
      const i = y * w + x;
      if (!walkable(i)) problems.push(`${o.id} (${o.kind}) tile ${x},${y} is not walkable terrain`);
      if (owner[i] >= 0) problems.push(`${o.id} overlaps ${objects[owner[i]].id} at ${x},${y}`);
      owner[i] = k;
      if (t > 0) footprint[i] = 1;
    });
  });
  if (problems.length > 0) return problems;

  // Spacing: no two objects (except a monster and the treasure it guards) closer than 1 free tile.
  objects.forEach((o, k) => {
    const tiles: [number, number][] = [[o.x, o.y], ...OBJECT_FOOTPRINTS[o.kind].map(([dx, dy]) => [o.x + dx, o.y + dy] as [number, number])];
    for (const [x, y] of tiles) {
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          const j = owner[(y + dy) * w + x + dx];
          if (j < 0 || j <= k) continue;
          const other = objects[j];
          const monsters = (o.kind === 'monster' ? 1 : 0) + (other.kind === 'monster' ? 1 : 0);
          if (monsters !== 1) problems.push(`${o.id} (${o.kind}) is adjacent to ${other.id} (${other.kind})`);
        }
      }
    }
  });

  // Towns: the tile below the gate must be free and walkable.
  const towns = objects.filter((o): o is TownObj => o.kind === 'town');
  for (const t of towns) {
    const i = (t.y + 1) * w + t.x;
    if (t.y + 1 >= h || !walkable(i) || owner[i] >= 0) problems.push(`tile below the gate of ${t.id} is not free`);
  }

  // Start sites.
  const starts = world.startTownIds.map((id) => byId.get(id));
  if (starts.length < startSiteCount(w) - 1) problems.push(`only ${starts.length} start sites`);
  for (const s of starts) {
    if (!s || s.kind !== 'town') {
      problems.push('startTownIds refers to a non-town');
      continue;
    }
    if (!s.startSite || s.owner !== null || s.garrison.some((g) => g !== null)) problems.push(`start site ${s.id} is not a clean unowned site`);
    for (const m of objects) {
      if (m.kind === 'monster' && Math.max(Math.abs(m.x - s.x), Math.abs(m.y - s.y)) < START_GATE_MONSTER_DIST) {
        problems.push(`monster ${m.id} guards tiles within 3 of start gate ${s.id}`);
      }
    }
  }
  for (const t of towns) {
    if (!t.startSite && (t.garrison.every((g) => g === null) || t.owner !== null)) problems.push(`neutral town ${t.id} has no garrison`);
  }

  // Reachability from every start town (monsters passable, other visit tiles terminal).
  const visitTiles = objects.map((o) => o.y * w + o.x);
  const terminal = new Uint8Array(n);
  objects.forEach((o) => {
    if (o.kind !== 'monster') terminal[o.y * w + o.x] = 1;
  });
  const passable = (i: number): boolean => walkable(i) && footprint[i] === 0;
  const seen = new Uint8Array(n);
  const queue = new Int32Array(n);
  for (const s of starts) {
    if (!s) continue;
    seen.fill(0);
    let qh = 0;
    let qt = 0;
    const start = s.y * w + s.x;
    seen[start] = 1;
    queue[qt++] = start;
    while (qh < qt) {
      const u = queue[qh++];
      if (u !== start && terminal[u]) continue;
      const ux = u % w;
      const uy = (u - ux) / w;
      for (let d = 0; d < 8; d++) {
        const vx = ux + DX8[d];
        const vy = uy + DY8[d];
        if (vx < 0 || vy < 0 || vx >= w || vy >= h) continue;
        const v = vy * w + vx;
        if (seen[v] || !passable(v)) continue;
        if (d >= 4 && !passable(uy * w + vx) && !passable(vy * w + ux)) continue;
        seen[v] = 1;
        queue[qt++] = v;
      }
    }
    const missing = visitTiles.filter((t) => !seen[t]).length;
    if (missing > 0) problems.push(`${missing} visit tiles unreachable from start town ${s.id}`);
  }

  // Portals, mines, shrines, data ids.
  for (const o of objects) {
    if (o.kind === 'portal') {
      const t = byId.get(o.target);
      if (!t || t.kind !== 'portal' || t.target !== o.id || t.id === o.id) problems.push(`portal ${o.id} is not paired`);
    } else if (o.kind === 'monster') {
      if (!CREATURE_LIST.some((c) => c.id === o.creature) || o.count < 1 || o.count > 999) problems.push(`monster ${o.id} invalid`);
    } else if (o.kind === 'dwelling') {
      const c = CREATURE_LIST.find((d) => d.id === o.creature);
      if (!c || c.tier > 4) problems.push(`dwelling ${o.id} has an invalid creature`);
    } else if (o.kind === 'artifact') {
      if (!ARTIFACT_LIST.some((a) => a.id === o.artifact)) problems.push(`artifact ${o.id} invalid`);
    }
  }
  const mineTypes = new Set(objects.filter((o): o is MineObj => o.kind === 'mine').map((m) => m.resource));
  if (mineTypes.size < 5) problems.push(`only ${mineTypes.size} mine types`);
  const shrineSpells = new Set(objects.filter((o): o is ShrineObj => o.kind === 'shrine').map((s) => s.spell));
  for (const s of SPELL_LIST) if (!shrineSpells.has(s.id)) problems.push(`no shrine teaches ${s.id}`);
  return problems;
}
