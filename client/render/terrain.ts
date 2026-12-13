// Adventure-map terrain renderer (agent: map-art; seams + speed: art-polish).
//
// Chunks of CHUNK_TILES x CHUNK_TILES tiles are baked lazily into cached canvases:
//  1. Ground: painted per pixel. Every pixel looks up its terrain through a smooth noise warp of world
//     space, so borders between terrains wiggle organically instead of following tile edges. The warped
//     distance to the nearest different terrain drives rims, soft contact shadows, tufty fringes, wet
//     banks, shallow water, foam and the deep-water gradient. Colours come from seamless per-terrain
//     textures sampled in world space. Tiles whose 3x3 neighbourhood is a single terrain skip the border
//     maths (fast path).
//  2. Roads (continuous curved paths through road tiles, diagonals included), small flat decorations.
//  3. Obstacles with depth: tree clumps, mountain massifs (map/mountains.ts) and boulders, back to front.
//     Sprites overhang the tile above: chunk canvases have a top margin (TerrainChunk.oy < 0) that is
//     transparent except for those overhangs, so drawing chunks top-to-bottom overlaps correctly.
//     Horizontal neighbours are handled by also drawing the sprites of adjacent columns clipped to the
//     chunk's columns.
// Every pixel is a function of its world position only, so two chunks agree wherever they overlap.
//
// Chunk geometry (backward-compatible change by art-polish): chunk canvases now have a SIDE px margin on
// the left and right, so TerrainChunk.ox = -SIDE (it used to be 0). In the ground rows the margins hold
// exactly the neighbours' pixels (opaque), so drawing a chunk over its neighbour changes nothing and a
// scaled or cross-faded chunk edge blends into identical pixels; in the top margin the side margins stay
// transparent, so overhangs are never drawn twice. Callers that draw `canvas` at (x + ox, y + oy) keep
// working unchanged; a caller-side seam patch keyed on `ox === 0` is no longer needed (and is skipped).
// A chunk that has a chunk row below it also has a SIDE px bottom margin: the first ground rows of that
// row (ground, roads, decor, contact shadows, and the parts of this chunk's sprites that reach below its
// last row; sprites standing in the row below are left out). The chunk below is drawn later and covers it
// with opaque ground, so at scale 1 it never shows. When chunks are drawn scaled with smoothing, the first
// device row of the chunk below mixes in its transparent top-margin row; the bottom margin lies under that
// row, so ground shows through there instead of the background (without it, a dark line ran along every
// chunk-row join at devicePixelRatio > 1.5). Chunks in the last chunk row have no bottom margin.
// drawAnimated() adds pulsing shore foam and twinkling wave glints over visible water.
import type { DecodedMap } from '../../shared/types';
import { makeCanvas, type Ctx } from './paint';
import { PFbm, hash32 } from './map/noise';
import { getTerrainTextures, type TerrainTextures } from './map/textures';
import { drawRoads } from './map/roads';
import { treeSprite, forestTreeKinds, type Sprite } from './map/trees';
import { boulderSprite, mountainStyleFor } from './map/rocks';
import { mountainField, MAX_MOUNTAIN_H, drawMountainLayer, mergeSprite, type MountainField } from './map/mountains';
import { spritePixels } from './map/sprite';
import { decorFor, glintSprite } from './map/decor';

export const CHUNK_TILES = 16;
/** Side margin (px) of chunk canvases: TerrainChunk.ox = -SIDE; also the bottom margin (see the file comment). */
const SIDE = 2;

export interface TerrainChunk {
  /** Top margin (-oy px), CHUNK_TILES tile rows, then a SIDE px bottom margin unless the chunk is in the last chunk row. */
  canvas: HTMLCanvasElement;
  /** Pixel offset of the canvas origin relative to the chunk's top-left tile corner (<= 0 when the canvas has margins). */
  ox: number;
  oy: number;
}

// Terrain indices (TERRAIN_IDS order) and obstacle indices (OBSTACLE_IDS order).
const GRASS = 0, DIRT = 1, SAND = 2, SNOW = 3, SWAMP = 4, ROUGH = 5, LAVA = 6, WATER = 7;
const FOREST = 1, MOUNTAIN = 2, ROCKS = 3;
void GRASS; void DIRT; void SNOW; void SWAMP; void ROUGH;

/** Which terrain draws over which at borders (higher overlaps lower). */
const PRIO = new Uint8Array([6, 4, 3, 7, 2, 5, 1, 0]);
/** Weight bias per terrain: water/lava/swamp win diagonal "saddles" so rivers and pools stay connected. */
const BIAS = new Float32Array([0, 0, 0, 0, 0.04, 0, 0.1, 0.2]);
/** Fringe jitter per terrain (weight units): tufty grass edges, smoother sand. */
const JW = new Float32Array([0.3, 0.16, 0.1, 0.2, 0.18, 0.18, 0.12, 0]);
/** Strength of the large-scale brightness variation per terrain (16 = full). */
const MACRO_K = new Int32Array([16, 16, 14, 7, 14, 14, 10, 8]);
/** Wet-bank colour where each land terrain meets water. */
const BANK: [number, number, number][] = [
  [150, 132, 88], [140, 116, 80], [176, 150, 104], [196, 214, 230], [70, 74, 50], [150, 128, 92], [46, 38, 36], [0, 0, 0],
];
/** Forest-floor multipliers per terrain. */
const FOREST_TINT: [number, number, number][] = [
  [0.52, 0.66, 0.5], [0.6, 0.6, 0.52], [0.8, 0.76, 0.66], [0.82, 0.86, 0.93], [0.62, 0.66, 0.58], [0.64, 0.64, 0.56], [0.85, 0.75, 0.72], [1, 1, 1],
];
/** Rock colour blended under mountains per terrain. */
const ROCK_TINT: [number, number, number][] = [
  [108, 100, 84], [104, 90, 72], [176, 140, 96], [170, 180, 196], [80, 84, 66], [140, 122, 92], [44, 36, 34], [0, 0, 0],
];

/** Floor tint per code (terrain | obstacle class << 3) as v' = (v * TM >> 8) + TA (forest multiply, rock blend). */
const TM = new Int32Array(24 * 3);
const TA = new Int32Array(24 * 3);
for (let c = 0; c < 24; c++) {
  const t = c & 7, oc = c >> 3;
  for (let k = 0; k < 3; k++) {
    if (oc === 1) TM[c * 3 + k] = (FOREST_TINT[t][k] * 256) | 0;
    else if (oc === 2) { TM[c * 3 + k] = 102; TA[c * 3 + k] = (ROCK_TINT[t][k] * 0.6) | 0; }
    else TM[c * 3 + k] = 256;
  }
}

/** Flat float copies of the tint tables for the per-pixel border path: 1 - forest tint, rock colour, bank colour. */
const FTI = new Float32Array(24), RTC = new Float32Array(24), BKC = new Float32Array(24);
for (let t = 0; t < 8; t++) {
  for (let k = 0; k < 3; k++) {
    FTI[t * 3 + k] = 1 - FOREST_TINT[t][k];
    RTC[t * 3 + k] = ROCK_TINT[t][k];
    BKC[t * 3 + k] = BANK[t][k];
  }
}

const MAX_CACHED_CHUNKS = 30;

/** Shared, map-independent lookup tables for one tile size. */
interface Tables {
  tex: TerrainTextures;
  /**
   * Warp, precomputed per pixel of a P x P periodic window (P = 8 tiles): the warped sample point of world
   * pixel (kx*P + x, ky*P + y) lies in tile-centre lattice cell (8*kx + ci, 8*ky + cj), where
   * wq[y*P + x] = (ci + 1) | (cj + 1) << 4, at smoothstep-ed fractions wsx / wsy within that cell.
   */
  P: number;
  wq: Uint8Array;
  wsx: Float32Array;
  wsy: Float32Array;
  /** Fringe jitter 0..1, 64 x 64 periodic. */
  jit: Float32Array;
  /** Macro brightness offset (1/256 units), 128 x 128 cells of 4 px (period 512 px). */
  macro: Int16Array;
  lmask: Uint8Array;
  /** Water colour LUT by depth (index = depth * 64). */
  wR: Uint8Array;
  wG: Uint8Array;
  wB: Uint8Array;
}

const tableCache = new Map<number, Tables>();

function getTables(T: number): Tables {
  const key = Math.round(T);
  const hit = tableCache.get(key);
  if (hit) return hit;
  const tex = getTerrainTextures(T);
  // Warp: a broad wobble (~2 tiles) plus a finer one, each normalised to a target spread; the total is
  // clamped below 0.45 tile so every tile centre keeps showing its own terrain.
  const P = Math.round(T * 8);
  const layer = (seed: number, period: number, octaves: number): Float32Array => {
    const n = new PFbm(period, octaves, seed);
    const a = new Float32Array(P * P);
    let sum = 0, sq = 0;
    for (let y = 0; y < P; y++) for (let x = 0; x < P; x++) {
      const v = n.at(x / P, y / P);
      a[y * P + x] = v;
      sum += v;
      sq += v * v;
    }
    const mean = sum / a.length;
    const std = Math.sqrt(Math.max(1e-9, sq / a.length - mean * mean));
    for (let i = 0; i < a.length; i++) a[i] = (a[i] - mean) / std; // unit variance
    return a;
  };
  const loX = layer(9001, 4, 2), loY = layer(9002, 4, 2), hiX = layer(9003, 16, 2), hiY = layer(9004, 16, 2);
  const wq = new Uint8Array(P * P);
  const wsx = new Float32Array(P * P);
  const wsy = new Float32Array(P * P);
  const sLo = T * 0.17, sHi = T * 0.045, lim = T * 0.45;
  for (let y = 0; y < P; y++) {
    for (let x = 0; x < P; x++) {
      const i = y * P + x;
      const dx = Math.max(-lim, Math.min(lim, loX[i] * sLo + hiX[i] * sHi));
      const dy = Math.max(-lim, Math.min(lim, loY[i] * sLo + hiY[i] * sHi));
      // lattice coordinates relative to tile centres
      const lx = (x + dx) / T - 0.5, ly = (y + dy) / T - 0.5;
      const ci = Math.floor(lx), cj = Math.floor(ly);
      const ax = lx - ci, ay = ly - cj;
      wq[i] = (ci + 1) | ((cj + 1) << 4);
      wsx[i] = ax * ax * (3 - 2 * ax);
      wsy[i] = ay * ay * (3 - 2 * ay);
    }
  }
  const jn = new PFbm(8, 2, 9005);
  const jit = new Float32Array(64 * 64);
  for (let y = 0; y < 64; y++) for (let x = 0; x < 64; x++) {
    const n = jn.at(x / 64, y / 64);
    jit[y * 64 + x] = Math.min(1, Math.max(0, (n - 0.3) / 0.4));
  }
  // Macro variation: gentle large-scale brightness plus hill shading lit from the top-left.
  const mn = new PFbm(2, 3, 9006);
  const macro = new Int16Array(128 * 128);
  const e = 1 / 128;
  for (let y = 0; y < 128; y++) for (let x = 0; x < 128; x++) {
    const u = x / 128, v = y / 128;
    const b = (mn.at(u, v) - 0.5) * 34;
    const sl = (mn.at(u - e, v - e) - mn.at(u + e, v + e)) * 1400;
    macro[y * 128 + x] = Math.round(Math.max(-40, Math.min(40, b + sl)));
  }
  // Water colour by depth (tiles from shore).
  const stops: [number, [number, number, number]][] = [
    [0, [58, 150, 196]], [0.6, [44, 124, 186]], [1.4, [36, 98, 168]], [2.4, [29, 78, 148]], [4, [22, 60, 124]],
  ];
  const wR = new Uint8Array(256), wG = new Uint8Array(256), wB = new Uint8Array(256);
  for (let i = 0; i < 256; i++) {
    const d = i / 64;
    let j = 1;
    while (j < stops.length - 1 && stops[j][0] < d) j++;
    const [d0, c0] = stops[j - 1];
    const [d1, c1] = stops[j];
    const k = Math.max(0, Math.min(1, (d - d0) / (d1 - d0)));
    wR[i] = c0[0] + (c1[0] - c0[0]) * k;
    wG[i] = c0[1] + (c1[1] - c0[1]) * k;
    wB[i] = c0[2] + (c1[2] - c0[2]) * k;
  }
  // Lava glow regions: large-scale mask (4 px cells, 1024 px period) that dims or brightens the crack
  // network so the repeating lava texture does not show its period.
  const ln = new PFbm(4, 3, 9007);
  const lmask = new Uint8Array(256 * 256);
  for (let y = 0; y < 256; y++) for (let x = 0; x < 256; x++) {
    const m = 0.12 + 0.88 * Math.max(0, Math.min(1, (ln.at(x / 256, y / 256) - 0.36) / 0.28));
    lmask[y * 256 + x] = Math.round(m * 255);
  }
  const t: Tables = { tex, P, wq, wsx, wsy, jit, macro, lmask, wR, wG, wB };
  tableCache.set(key, t);
  return t;
}

interface Glint { x: number; y: number; tx: number; ty: number; ph: number; sp: number }

/** A rectangle of a half-resolution foam canvas that contains foam (runs of non-empty 32 px blocks). */
interface FoamRect { x: number; y: number; w: number; h: number }

interface WaterFx {
  /** Half-resolution foam bands (white with alpha), drawn pulsing with opposite phases. */
  foamA: HTMLCanvasElement | null;
  foamB: HTMLCanvasElement | null;
  /** Only these parts of the foam canvases are drawn, so open water and land cost nothing per frame. */
  rectsA: FoamRect[];
  rectsB: FoamRect[];
  glints: Glint[];
}

/** Runs of 32x32 blocks (per block row) whose alpha exceeds a small threshold. */
function foamRects(data: Uint8ClampedArray, w: number, h: number): FoamRect[] {
  const BS = 32;
  const nbx = Math.ceil(w / BS), nby = Math.ceil(h / BS);
  const rects: FoamRect[] = [];
  for (let by = 0; by < nby; by++) {
    const y0 = by * BS, y1 = Math.min(h, y0 + BS);
    let run = -1;
    for (let bx = 0; bx <= nbx; bx++) {
      let any = false;
      if (bx < nbx) {
        const x0 = bx * BS, x1 = Math.min(w, x0 + BS);
        for (let y = y0; y < y1 && !any; y++) {
          let i = (y * w + x0) * 4 + 3;
          for (let x = x0; x < x1; x++, i += 4) if (data[i] > 6) { any = true; break; }
        }
      }
      if (any && run < 0) run = bx;
      else if (!any && run >= 0) {
        const x0 = run * BS;
        rects.push({ x: x0, y: y0, w: Math.min(w, bx * BS) - x0, h: y1 - y0 });
        run = -1;
      }
    }
  }
  return rects;
}

interface Placed {
  s: Sprite;
  x: number; // base point, chunk-canvas coordinates
  y: number;
  shadow: number; // shadow radius (px), 0 = none
  row: number; // tile row the sprite belongs to
}

/** Bakes terrain, roads and obstacles (forests, mountains, rocks) into cached chunk canvases. */
export class TerrainRenderer {
  readonly tile: number;
  private cache = new Map<number, TerrainChunk>();
  private water = new Map<number, WaterFx>();
  private tables: Tables;
  /** Distance (tiles) from each water tile centre to the nearest land tile centre, minus 0.5. */
  private depth: Float32Array;
  private top: number;
  /** Continuous mountain ranges (world-space height field). */
  private mountains: MountainField;
  /** Ground pixels of the last bake (reused: same size for every full chunk). */
  private groundImg: ImageData | null = null;
  /** Milliseconds spent baking the most recent chunk (for diagnostics / the preview page). */
  lastBakeMs = 0;
  /** Phase timings of the most recent bake (ms). */
  lastBakeBreakdown = { ground: 0, roads: 0, decor: 0, mountains: 0, sprites: 0 };

  constructor(readonly map: DecodedMap, readonly seed: number, tile = 48) {
    this.tile = tile;
    this.tables = getTables(tile);
    this.depth = computeWaterDepth(map);
    this.mountains = mountainField(map, seed);
    this.mountains.warmUp();
    // the top margin must hold the tallest massif standing on the chunk's first row
    this.top = Math.ceil(tile * (MAX_MOUNTAIN_H + 0.05));
    this.startSpriteWarmup();
  }

  /** Chunk (cx, cy) covers tiles [cx*CHUNK_TILES, (cx+1)*CHUNK_TILES) x [cy*CHUNK_TILES, ...). Draw chunks top-to-bottom. */
  getChunk(cx: number, cy: number): TerrainChunk {
    const key = cy * 10000 + cx;
    let ch = this.cache.get(key);
    if (ch) {
      // keep recently used chunks at the end of the LRU order
      this.cache.delete(key);
      this.cache.set(key, ch);
      return ch;
    }
    const t0 = performance.now();
    ch = this.bake(cx, cy);
    this.lastBakeMs = performance.now() - t0;
    this.cache.set(key, ch);
    while (this.cache.size > MAX_CACHED_CHUNKS) {
      const oldest = this.cache.keys().next().value as number;
      this.cache.delete(oldest);
      this.water.delete(oldest);
    }
    return ch;
  }

  /**
   * Animated water overlay for the visible tile rect [x0, x1] x [y0, y1] (tile coordinates, either bound
   * may be inclusive). `ctx` must be in world pixel space: tile (x, y) has its top-left at (x*tile, y*tile).
   * Only chunks that are already baked are animated (the view bakes visible chunks before calling this).
   */
  drawAnimated(ctx: CanvasRenderingContext2D, x0: number, y0: number, x1: number, y1: number, t: number): void {
    const T = this.tile;
    const CT = CHUNK_TILES;
    const cx0 = Math.max(0, Math.floor(x0 / CT)), cy0 = Math.max(0, Math.floor(y0 / CT));
    const cx1 = Math.floor(x1 / CT), cy1 = Math.floor(y1 / CT);
    const glint = glintSprite(T);
    const prevAlpha = ctx.globalAlpha;
    const aA = 0.25 + 0.3 * (0.5 + 0.5 * Math.sin(t * 1.7));
    const aB = 0.18 + 0.3 * (0.5 + 0.5 * Math.sin(t * 1.7 - 1.9));
    for (let cy = cy0; cy <= cy1; cy++) {
      for (let cx = cx0; cx <= cx1; cx++) {
        const fx = this.water.get(cy * 10000 + cx);
        if (!fx) continue;
        const ox = cx * CT * T, oy = cy * CT * T;
        // visible window in this chunk's half-resolution foam space
        const vx0 = (x0 * T - ox) / 2, vy0 = (y0 * T - oy) / 2;
        const vx1 = ((x1 + 1) * T - ox) / 2, vy1 = ((y1 + 1) * T - oy) / 2;
        if (fx.foamA) {
          ctx.globalAlpha = aA;
          for (const r of fx.rectsA) {
            if (r.x >= vx1 || r.y >= vy1 || r.x + r.w <= vx0 || r.y + r.h <= vy0) continue;
            ctx.drawImage(fx.foamA, r.x, r.y, r.w, r.h, ox + r.x * 2, oy + r.y * 2, r.w * 2, r.h * 2);
          }
        }
        if (fx.foamB) {
          ctx.globalAlpha = aB;
          for (const r of fx.rectsB) {
            if (r.x >= vx1 || r.y >= vy1 || r.x + r.w <= vx0 || r.y + r.h <= vy0) continue;
            ctx.drawImage(fx.foamB, r.x, r.y, r.w, r.h, ox + r.x * 2, oy + r.y * 2, r.w * 2, r.h * 2);
          }
        }
        for (const g of fx.glints) {
          if (g.tx < x0 - 1 || g.tx > x1 + 1 || g.ty < y0 - 1 || g.ty > y1 + 1) continue;
          const s = Math.sin(t * g.sp + g.ph);
          if (s <= 0.2) continue;
          const a = (s - 0.2) / 0.8;
          ctx.globalAlpha = a * a * 0.9;
          const drift = Math.sin(t * 0.6 + g.ph) * T * 0.04;
          ctx.drawImage(glint.c, g.x - glint.ax + drift, g.y - glint.ay);
        }
      }
    }
    ctx.globalAlpha = prevAlpha;
  }

  invalidate(): void {
    this.cache.clear();
    this.water.clear();
  }

  // ----------------------------------------------------------------------------------------------
  private bake(cx: number, cy: number): TerrainChunk {
    const T = this.tile;
    const CT = CHUNK_TILES;
    const W = CT * T;
    const TOP = this.top;
    const M = SIDE;
    const tx0 = cx * CT, ty0 = cy * CT;
    const map = this.map;
    // bottom margin rows: the first rows of the chunk row below, if there is one (see the file comment)
    const B = ty0 + CT < map.height ? SIDE : 0;
    const [canvas, ctx] = makeCanvas(W + 2 * M, CT * T + TOP + B);
    const vw = Math.max(0, Math.min(CT, map.width - tx0)) * T;
    const vh = Math.max(0, Math.min(CT, map.height - ty0)) * T;
    if (vw > 0 && vh > 0) {
      // ground columns: the chunk's own plus the side margins that lie inside the map; ground rows: the
      // chunk's own plus the bottom margin (B > 0 only for full chunk rows, so it starts at vh = CT * T)
      const xa = tx0 > 0 ? -M : 0;
      const xb = vw + (tx0 + CT < map.width ? M : 0);
      const gh = vh + B;
      const bd = this.lastBakeBreakdown;
      let tm = performance.now();
      const fx = this.paintGround(ctx, tx0, ty0, xa, xb, vw, vh, B);
      if (fx) this.water.set(cy * 10000 + cx, fx);
      bd.ground = performance.now() - tm;
      tm = performance.now();
      ctx.save();
      ctx.beginPath();
      ctx.rect(M + xa, TOP, xb - xa, gh);
      ctx.clip();
      const ox = M - tx0 * T, oy = TOP - ty0 * T; // world px -> canvas px
      // Roads: the 2*SIDE px band around each chunk join is stroked from exactly the tiles that can reach
      // it (the two tile columns at the join), so both neighbours rasterise it identically; the anti-
      // aliasing of a path otherwise depends slightly on which other sub-paths it contains.
      const left = tx0 > 0, right = tx0 + CT < map.width;
      // band of chunk columns [x0, x1) and ground rows [y0, y1), stroked from tiles [ta, tb) x [ua, ub)
      const roadBand = (x0: number, x1: number, ta: number, tb: number, y0 = 0, y1 = vh, ua = ty0 - 1, ub = ty0 + CT + 1): void => {
        ctx.save();
        ctx.beginPath();
        ctx.rect(M + x0, TOP + y0, x1 - x0, y1 - y0);
        ctx.clip();
        drawRoads(ctx, map, ta, ua, tb, ub, T, ox, oy);
        ctx.restore();
      };
      roadBand(left ? M : 0, right ? vw - M : vw, tx0 - 1, tx0 + CT + 1);
      if (left) roadBand(-M, M, tx0 - 1, tx0 + 1);
      if (right) roadBand(vw - M, vw + M, tx0 + CT - 1, tx0 + CT + 1);
      // the bottom margin gets its own band (from the two tile rows at the join), so the strokes in the
      // chunk's own rows keep exactly the clip, and therefore the anti-aliasing, they had without it
      if (B > 0) roadBand(xa, xb, tx0 - 1, tx0 + CT + 1, vh, gh, ty0 + CT - 1, ty0 + CT + 1);
      bd.roads = performance.now() - tm;
      tm = performance.now();
      this.drawDecor(ctx, tx0, ty0, ox, oy);
      bd.decor = performance.now() - tm;
      tm = performance.now();
      const layer = this.mountains.renderChunk(tx0, ty0, Math.ceil(vw / T), Math.ceil(vh / T), T, TOP, M);
      bd.mountains = performance.now() - tm;
      tm = performance.now();
      const sprites = this.collectSprites(tx0, ty0, ox, oy);
      // contact shadows first (flat, ground level), then the sprites of the row above (clipped to the
      // ground so the margin of the chunk above is not painted twice)
      for (const p of sprites) if (p.shadow > 0) drawContactShadow(ctx, p.x, p.y, p.shadow);
      for (const p of sprites) if (p.row < ty0) ctx.drawImage(p.s.c, Math.round(p.x - p.s.ax), Math.round(p.y - p.s.ay));
      ctx.restore();
      // own rows: the sprites back to front, then the whole massif at once on top. Each sprite is first
      // blended into the massif pixels of its own and farther rows (it stands in front of those), which
      // gives the same picture as interleaving massif rows and sprites row by row. Overhangs reach into
      // the top margin above the chunk's own columns only: the side margins of the top margin stay
      // empty, so overlapping chunks never draw a semi-transparent pixel twice. Parts of the last row's
      // sprites below its base line go into the bottom margin, as the chunk below draws them too.
      ctx.save();
      ctx.beginPath();
      ctx.rect(M, 0, vw, TOP);
      ctx.rect(M + xa, TOP, xb - xa, gh);
      ctx.clip();
      for (const p of sprites) {
        if (p.row < ty0) continue;
        const sx = Math.round(p.x - p.s.ax), sy = Math.round(p.y - p.s.ay);
        ctx.drawImage(p.s.c, sx, sy);
        if (layer) mergeSprite(layer, p.row - ty0, sx, sy, p.s.c.width, p.s.c.height, () => spritePixels(p.s));
      }
      if (layer) drawMountainLayer(ctx, layer, 0, 0);
      ctx.restore();
      bd.sprites = performance.now() - tm;
    }
    return { canvas, ox: -M, oy: -TOP };
  }

  /**
   * Per-pixel ground painting of chunk columns [xa, xb) (the side margins included) and rows [0, vh + mb)
   * (mb: bottom margin rows, part of the next chunk row; 0 or SIDE).
   * Tiles whose 3x3 neighbourhood is one terrain take a fast path (texture, floor tint and large-scale
   * light only). Elsewhere each pixel samples the map through the warp and blends the four nearest tile
   * centres with smoothstep-weighted bilinear weights: the winning terrain (plus a per-terrain bias and a
   * fringe jitter) is painted, and the weight margin to the runner-up approximates the distance to the
   * border (in tiles) for rims, shadows, banks and foam. Every value is a function of the world position
   * only, so neighbouring chunks agree pixel for pixel. Returns water animation data if any water (foam
   * only for the chunk's own rows and columns).
   */
  private paintGround(ctx: Ctx, tx0: number, ty0: number, xa: number, xb: number, vw: number, vh: number, mb: number): WaterFx | null {
    const T = this.tile;
    const invT = 1 / T;
    const CT = CHUNK_TILES;
    const map = this.map;
    const mw = map.width, mh = map.height;
    const { tex, P, wq, wsx, wsy, jit, macro, lmask, wR, wG, wB } = this.tables;
    const lavaGlow = tex.lavaGlow;
    const S = tex.S;
    const SS = S * S;
    const td = new Int32Array(tex.data.buffer, tex.data.byteOffset, tex.data.length >> 2);

    // Local tile grid with a 2-tile border (coordinates clamped so the map edge extends outward).
    // code = terrain | obstacleClass << 3 (class 1 forest, 2 mountain).
    const G = CT + 4;
    const gx0 = tx0 - 2, gy0 = ty0 - 2;
    const code = new Uint8Array(G * G);
    const dep = new Float32Array(G * G);
    for (let j = 0; j < G; j++) {
      const ty = Math.min(mh - 1, Math.max(0, gy0 + j));
      for (let i = 0; i < G; i++) {
        const tx = Math.min(mw - 1, Math.max(0, gx0 + i));
        const mi = ty * mw + tx;
        const ob = map.obstacles[mi];
        code[j * G + i] = map.terrain[mi] | ((ob === FOREST ? 1 : ob === MOUNTAIN ? 2 : 0) << 3);
        dep[j * G + i] = this.depth[mi];
      }
    }
    // 2x2 cell flags: bit0 = all four terrains equal, bit1 = all four obstacle classes equal
    const uni = new Uint8Array(G * G);
    for (let j = 0; j < G - 1; j++) {
      for (let i = 0; i < G - 1; i++) {
        const q = j * G + i;
        const c = code[q], c1 = code[q + 1], c2 = code[q + G], c3 = code[q + G + 1];
        const t = c & 7;
        const sameT = t === (c1 & 7) && t === (c2 & 7) && t === (c3 & 7);
        const o = c >> 3;
        const sameO = o === c1 >> 3 && o === c2 >> 3 && o === c3 >> 3;
        uni[q] = (sameT ? 1 : 0) | (sameO ? 2 : 0);
      }
    }
    // Pure tiles (code + 1, 0 = mixed): the tile and its 8 neighbours share terrain and obstacle class, so
    // the warp (< 0.45 tile) cannot bring another terrain into it. Tile columns -1..CT (side margins),
    // tile rows 0..PH-1 (row CT holds the bottom margin).
    const ph = vh + mb;
    const PW = CT + 2, PH = Math.ceil(ph / T);
    const pure = new Int16Array(PW * PH);
    for (let j = 0; j < PH; j++) {
      for (let i = -1; i <= CT; i++) {
        const gi = i + 2, gj = j + 2;
        const c = code[gj * G + gi];
        let same = true;
        for (let dy = -1; dy <= 1 && same; dy++) {
          const row = (gj + dy) * G + gi;
          if (code[row - 1] !== c || code[row] !== c || code[row + 1] !== c) same = false;
        }
        if (same) pure[j * PW + i + 1] = c + 1;
      }
    }

    // Per lattice cell (between 4 tile centres) that is not uniform: forest / mountain coverage and, for
    // cells with exactly two terrains A (top-left corner) and B, the weight margin d = vA - vB, as bilinear
    // polynomials in the smoothstep-ed fractions (sx, sy): k0 + k1*sx + k2*sy + k3*sx*sy (+ kj * jitter).
    // ctype = A | B << 3 | (PRIO[A] > PRIO[B]) << 6 | kind << 7 | mix << 9, kind 0: one terrain, 1: two,
    // 2: three or four (generic competition per pixel); mix: the obstacle classes of the corners differ.
    const NC = G * G;
    const cellF = new Float32Array(NC * 8);
    const cellK = new Float32Array(NC * 5);
    const ctype = new Uint16Array(NC);
    for (let j = 0; j < G - 1; j++) {
      for (let i = 0; i < G - 1; i++) {
        const q = j * G + i;
        if (uni[q] === 3) continue;
        const c00 = code[q], c10 = code[q + 1], c01 = code[q + G], c11 = code[q + G + 1];
        for (let k = 0; k < 2; k++) {
          const oc = k + 1; // 1 forest, 2 mountain
          const a = c00 >> 3 === oc ? 1 : 0, b = c10 >> 3 === oc ? 1 : 0, c = c01 >> 3 === oc ? 1 : 0, d = c11 >> 3 === oc ? 1 : 0;
          const o = q * 8 + k * 4;
          cellF[o] = a; cellF[o + 1] = b - a; cellF[o + 2] = c - a; cellF[o + 3] = a - b - c + d;
        }
        const A = c00 & 7, t10 = c10 & 7, t01 = c01 & 7, t11 = c11 & 7;
        let B = -1, kind = 0;
        if (t10 !== A) { B = t10; kind = 1; }
        if (t01 !== A && t01 !== B) { if (B < 0) { B = t01; kind = 1; } else kind = 2; }
        if (t11 !== A && t11 !== B) { if (B < 0) { B = t11; kind = 1; } else kind = 2; }
        const mix = (uni[q] & 2) === 0 ? 512 : 0; // obstacle classes differ: coverage varies inside the cell
        if (kind !== 1) { ctype[q] = A | (kind << 7) | mix; continue; }
        const a10 = t10 === A ? 1 : 0, a01 = t01 === A ? 1 : 0, a11 = t11 === A ? 1 : 0;
        const o = q * 5;
        cellK[o] = 1 + BIAS[A] - BIAS[B];
        cellK[o + 1] = 2 * (a10 - 1);
        cellK[o + 2] = 2 * (a01 - 1);
        cellK[o + 3] = 2 * (1 - a10 - a01 + a11);
        cellK[o + 4] = JW[A] - JW[B];
        ctype[q] = A | (B << 3) | ((PRIO[A] > PRIO[B] ? 1 : 0) << 6) | (1 << 7) | mix;
      }
    }
    // lattice cell offset of a packed warp entry (see Tables.wq)
    const QOFF = new Int32Array(256);
    for (let k = 0; k < 256; k++) QOFF[k] = (k >> 4) * G + (k & 15);

    const iw = xb - xa;
    // the pixel loops write every pixel, so the ImageData of the previous bake of the same size is reused
    let img = this.groundImg;
    if (!img || img.width !== iw || img.height !== ph) img = this.groundImg = ctx.createImageData(iw, ph);
    const out = new Int32Array(img.data.buffer);
    const hw = Math.ceil(vw / 2), hh = Math.ceil(vh / 2);

    const wx0 = tx0 * T, wy0 = ty0 * T;
    const gxc = gx0 + 0.5, gyc = gy0 + 0.5; // sample relative to tile centres
    // deep-water colour on a world-aligned 4 px grid (smooth gradient by distance from shore), only if the
    // chunk has water; cells from floor(xa / 4) so the margins are covered
    const qx0 = Math.floor(xa / 4);
    const qw = Math.floor((xb - 1) / 4) - qx0 + 2, qh = (ph >> 2) + 2;
    let wcol: Int32Array | null = null;
    for (let i = 0; i < G * G; i++) if ((code[i] & 7) === WATER) { wcol = new Int32Array(qw * qh); break; }
    if (wcol) {
      for (let j = 0; j < qh; j++) {
        const ly = (wy0 + j * 4 + 2) * invT - gyc;
        const j0 = ly | 0, ay = ly - j0;
        for (let i = 0; i < qw; i++) {
          const lx = (wx0 + (qx0 + i) * 4 + 2) * invT - gxc;
          const i0 = lx | 0, ax = lx - i0;
          const q = j0 * G + i0;
          const d0 = dep[q] + (dep[q + 1] - dep[q]) * ax;
          const d1 = dep[q + G] + (dep[q + G + 1] - dep[q + G]) * ax;
          const depth = Math.max(0, d0 + (d1 - d0) * ay);
          const ci = depth >= 3.98 ? 255 : (depth * 64) | 0;
          wcol[j * qw + i] = wR[ci] | (wG[ci] << 8) | (wB[ci] << 16);
        }
      }
    }
    const job = new GroundRows(T, P, S, G, PW, gx0, gy0, wx0, wy0, xa, xb, vw, vh, iw, hw, hh, qw, qx0, out, td, lavaGlow, lmask,
      macro, jit, wq, wsx, wsy, code, uni, pure, cellF, cellK, ctype, QOFF, wcol, map.roads, mw);
    for (let py = 0; py < ph; py++) job.row(py);
    const foamA = job.foamA, foamB = job.foamB, anyWater = job.anyWater;
    ctx.putImageData(img, SIDE + xa, this.top);

    if (!anyWater) return null;
    const fx: WaterFx = { foamA: null, foamB: null, rectsA: [], rectsB: [], glints: [] };
    if (foamA && foamB) {
      fx.rectsA = foamRects(foamA, hw, hh);
      fx.rectsB = foamRects(foamB, hw, hh);
      if (fx.rectsA.length) fx.foamA = toCanvas(foamA, hw, hh);
      if (fx.rectsB.length) fx.foamB = toCanvas(foamB, hw, hh);
    }
    // glints on open water tiles (away from the shore)
    for (let j = 0; j < CT; j++) {
      const ty = ty0 + j;
      if (ty >= mh) break;
      for (let i = 0; i < CT; i++) {
        const tx = tx0 + i;
        if (tx >= mw) break;
        const mi = ty * mw + tx;
        if (map.terrain[mi] !== WATER || this.depth[mi] < 0.9) continue;
        const h = hash32(tx, ty, this.seed ^ 0x5eed);
        const n = (h & 3) === 0 ? 2 : 1;
        for (let q = 0; q < n; q++) {
          const hq = hash32(tx * 7 + q, ty * 13 - q, this.seed + 77);
          fx.glints.push({
            tx, ty,
            x: (tx + 0.15 + 0.7 * ((hq & 1023) / 1023)) * T,
            y: (ty + 0.2 + 0.65 * (((hq >>> 10) & 1023) / 1023)) * T,
            ph: ((hq >>> 20) & 1023) / 1023 * Math.PI * 2,
            sp: 1.1 + ((hq >>> 4) & 255) / 255 * 1.4,
          });
        }
      }
    }
    return fx;
  }

  /** Small flat decorations (flowers, tufts, pebbles, reeds...) on free tiles; clipped to the ground. */
  private drawDecor(ctx: Ctx, tx0: number, ty0: number, ox: number, oy: number): void {
    const T = this.tile;
    const CT = CHUNK_TILES;
    const map = this.map;
    for (let ty = ty0 - 1; ty <= ty0 + CT; ty++) {
      if (ty < 0 || ty >= map.height) continue;
      for (let tx = tx0 - 1; tx <= tx0 + CT; tx++) {
        if (tx < 0 || tx >= map.width) continue;
        const mi = ty * map.width + tx;
        if (map.obstacles[mi] !== 0 || map.roads[mi] !== 0) continue;
        const ter = map.terrain[mi];
        const h = hash32(tx, ty, this.seed ^ 0xdec0);
        const items = decorFor(ter, h, T);
        for (const it of items) {
          ctx.drawImage(it.s.c, Math.round(tx * T + it.x * T + ox - it.s.ax), Math.round(ty * T + it.y * T + oy - it.s.ay));
        }
      }
    }
  }

  /** Obstacle sprites for rows ty0-1 .. ty0+CT-1 and columns tx0-2 .. tx0+CT+1, sorted by base line. */
  private collectSprites(tx0: number, ty0: number, ox: number, oy: number): Placed[] {
    const CT = CHUNK_TILES;
    const mw = this.map.width, mh = this.map.height;
    const out: Placed[] = [];
    for (let ty = ty0 - 1; ty < ty0 + CT; ty++) {
      if (ty < 0 || ty >= mh) continue;
      for (let tx = tx0 - 2; tx <= tx0 + CT + 1; tx++) {
        if (tx < 0 || tx >= mw) continue;
        this.tileSprites(tx, ty, ox, oy, out);
      }
    }
    out.sort((a, b) => a.y - b.y || a.x - b.x);
    return out;
  }

  /**
   * Renders the obstacle sprites this map needs in idle time (one tile at a time), so the first bake
   * of a chunk with a new mountain or tree variant does not pay for painting it.
   */
  private startSpriteWarmup(): void {
    if (typeof requestIdleCallback !== 'function') return;
    const n = this.map.width * this.map.height;
    let idx = 0;
    const scratch: Placed[] = [];
    const step = (d: IdleDeadline): void => {
      do {
        if (this.map.obstacles[idx] !== 0) {
          scratch.length = 0;
          this.tileSprites(idx % this.map.width, (idx / this.map.width) | 0, 0, 0, scratch);
        }
        idx++;
      } while (idx < n && d.timeRemaining() > 4);
      if (idx < n) requestIdleCallback(step, { timeout: 3000 });
    };
    requestIdleCallback(step, { timeout: 3000 });
  }

  /** Obstacle sprites of one tile (trees of a forest clump, a mountain with its saddles, a boulder). */
  private tileSprites(tx: number, ty: number, ox: number, oy: number, out: Placed[]): void {
    const T = this.tile;
    const map = this.map;
    const mw = map.width, mh = map.height;
    const isForest = (x: number, y: number) =>
      x < 0 || y < 0 || x >= mw || y >= mh || map.obstacles[y * mw + x] === FOREST;
    const mi = ty * mw + tx;
    const ob = map.obstacles[mi];
    if (ob === 0) return;
    const ter = map.terrain[mi];
    const h = hash32(tx, ty, this.seed ^ 0x0b57);
    const bx = tx * T + ox, by = ty * T + oy;
    if (ob === FOREST) {
      // dense clump: 4-6 trees on a jittered pattern; trees near non-forest edges are pulled inward
      const kinds = forestTreeKinds(ter);
      const openL = !isForest(tx - 1, ty), openR = !isForest(tx + 1, ty);
      const openU = !isForest(tx, ty - 1), openD = !isForest(tx, ty + 1);
      const slots = TREE_SLOTS[h % TREE_SLOTS.length];
      for (let q = 0; q < slots.length; q++) {
        const hq = hash32(tx * 31 + q, ty * 17 + q, this.seed ^ 0x7ee);
        if (q >= 4 && (hq & 7) < 2) continue;
        let u = slots[q][0] + (((hq & 255) / 255) - 0.5) * 0.14;
        let v = slots[q][1] + ((((hq >>> 8) & 255) / 255) - 0.5) * 0.1;
        if (openL) u = Math.max(u, 0.3);
        if (openR) u = Math.min(u, 0.7);
        if (openU) v = Math.max(v, 0.42);
        if (openD) v = Math.min(v, 0.78);
        const kind = kinds[(hq >>> 16) % kinds.length];
        const s = treeSprite(kind, (hq >>> 20) & 7, T);
        out.push({ s, x: bx + u * T, y: by + v * T, shadow: T * 0.22, row: ty });
      }
    } else if (ob === ROCKS) {
      const s = boulderSprite(mountainStyleFor(ter), h & 7, T);
      out.push({ s, x: bx + T * 0.5, y: by + T * 0.8, shadow: T * 0.34, row: ty });
    }
  }
}

/**
 * Per-row worker of TerrainRenderer.paintGround(). The pixel loops live in a method that is called once per
 * row (instead of loops nested inside one long function), so the engine optimises them as a whole: inner
 * loops of a function that runs only once per chunk were on-stack-replaced and deoptimised on every exit.
 */
class GroundRows {
  foamA: Uint8ClampedArray | null = null;
  foamB: Uint8ClampedArray | null = null;
  anyWater = false;

  constructor(
    readonly T: number, readonly P: number, readonly S: number, readonly G: number, readonly PW: number,
    readonly gx0: number, readonly gy0: number, readonly wx0: number, readonly wy0: number,
    readonly xa: number, readonly xb: number, readonly vw: number, readonly vh: number, readonly iw: number,
    readonly hw: number, readonly hh: number, readonly qw: number, readonly qx0: number,
    readonly out: Int32Array, readonly td: Int32Array, readonly lavaGlow: Uint8Array, readonly lmask: Uint8Array,
    readonly macro: Int16Array, readonly jit: Float32Array,
    readonly wq: Uint8Array, readonly wsx: Float32Array, readonly wsy: Float32Array,
    readonly code: Uint8Array, readonly uni: Uint8Array, readonly pure: Int16Array,
    readonly cellF: Float32Array, readonly cellK: Float32Array, readonly ctype: Uint16Array, readonly QOFF: Int32Array,
    readonly wcol: Int32Array | null, readonly roads: Uint8Array, readonly mw: number,
  ) {}

  row(py: number): void {
    const { T, P, S, G, PW, gx0, gy0, wx0, wy0, xa, xb, vw, vh, iw, hw, hh, qw, qx0, out, td, lavaGlow, lmask, macro, jit } = this;
    const { wq, wsx, wsy, code, uni, pure, cellF, cellK, ctype, QOFF, wcol, roads, mw } = this;
    const SS = S * S;
    const invT = 1 / T;
    const third = 1 / 3;
    let foamA = this.foamA, foamB = this.foamB;
    let anyWater = false;
    const wy = wy0 + py;
    const rowP = (((wy % P) + P) % P) * P;
    const rowS = (((wy % S) + S) % S) * S;
    const rowJ = (wy & 63) * 64;
    const rowM = ((wy >> 2) & 127) * 128;
    const rowL = ((wy >> 2) & 255) * 256;
    const prow = Math.floor(py / T) * PW + 1;
    const wrow = (py >> 2) * qw - qx0;
    const jb = (8 * Math.floor(wy / P) - gy0 - 1) * G; // lattice row base of this row's period window
    let o = py * iw;
    let px = xa;
    while (px < xb) {
      const ti = Math.floor(px / T);
      const segEnd = Math.min(xb, (ti + 1) * T);
      const pc = pure[prow + ti];
      let wx = wx0 + px;
      let cS = ((wx % S) + S) % S;
      if (pc !== 0) {
        // ---- fast path: one terrain, no borders: texture, floor tint, large-scale light
        const c = pc - 1;
        const t = c & 7;
        const K = MACRO_K[t];
        const tb = t * SS + rowS;
        // floor tint as v' = (v * m >> 8) + a: forest floor multiply, rock blend under mountains
        const c3 = c * 3;
        const mr = TM[c3], mg = TM[c3 + 1], mb = TM[c3 + 2], ar = TA[c3], ag = TA[c3 + 1], ab = TA[c3 + 2];
        if (t === WATER) {
          anyWater = true;
          for (; px < segEnd; px++, o++, wx++) {
            const tv = td[tb + cS];
            if (++cS === S) cS = 0;
            const wc = wcol![wrow + (px >> 2)];
            let r = (wc & 255) + (tv & 255) - 128;
            let g = ((wc >> 8) & 255) + ((tv >> 8) & 255) - 128;
            let b = ((wc >> 16) & 255) + ((tv >> 16) & 255) - 128;
            const f = 256 + ((macro[rowM + ((wx >> 2) & 127)] * K) >> 4);
            r = (r * f) >> 8; g = (g * f) >> 8; b = (b * f) >> 8;
            if ((r | g | b) & ~255) {
              r = r < 0 ? 0 : r > 255 ? 255 : r;
              g = g < 0 ? 0 : g > 255 ? 255 : g;
              b = b < 0 ? 0 : b > 255 ? 255 : b;
            }
            out[o] = (255 << 24) | (b << 16) | (g << 8) | r;
          }
        } else if (t === LAVA) {
          for (; px < segEnd; px++, o++, wx++) {
            const pixOff = rowS + cS;
            const tv = td[tb + cS];
            if (++cS === S) cS = 0;
            let r = tv & 255, g = (tv >> 8) & 255, b = (tv >> 16) & 255;
            const gl = lavaGlow[pixOff];
            if (gl !== 0) {
              // dim the cracks in "cooler" world regions (towards a dull, dark red)
              const dim = (gl * (255 - lmask[rowL + ((wx >> 2) & 255)])) / 65025;
              r = (r + (52 - r) * dim) | 0;
              g = (g + (14 - g) * dim) | 0;
              b = (b + (6 - b) * dim) | 0;
            }
            r = ((r * mr) >> 8) + ar; g = ((g * mg) >> 8) + ag; b = ((b * mb) >> 8) + ab;
            const f = 256 + ((macro[rowM + ((wx >> 2) & 127)] * K) >> 4);
            r = (r * f) >> 8; g = (g * f) >> 8; b = (b * f) >> 8;
            if ((r | g | b) & ~255) {
              r = r < 0 ? 0 : r > 255 ? 255 : r;
              g = g < 0 ? 0 : g > 255 ? 255 : g;
              b = b < 0 ? 0 : b > 255 ? 255 : b;
            }
            out[o] = (255 << 24) | (b << 16) | (g << 8) | r;
          }
        } else {
          for (; px < segEnd; px++, o++, wx++) {
            const tv = td[tb + cS];
            if (++cS === S) cS = 0;
            let r = (((tv & 255) * mr) >> 8) + ar;
            let g = ((((tv >> 8) & 255) * mg) >> 8) + ag;
            let b = ((((tv >> 16) & 255) * mb) >> 8) + ab;
            const f = 256 + ((macro[rowM + ((wx >> 2) & 127)] * K) >> 4);
            r = (r * f) >> 8; g = (g * f) >> 8; b = (b * f) >> 8;
            if ((r | g | b) & ~255) {
              r = r < 0 ? 0 : r > 255 ? 255 : r;
              g = g < 0 ? 0 : g > 255 ? 255 : g;
              b = b < 0 ? 0 : b > 255 ? 255 : b;
            }
            out[o] = (255 << 24) | (b << 16) | (g << 8) | r;
          }
        }
        continue;
      }
      // ---- full path: warped lookup and border effects
      let cP = ((wx % P) + P) % P;
      const qb = jb + 8 * Math.floor(wx / P) - gx0 - 1; // + QOFF[packed warp] = lattice cell
      for (; px < segEnd; px++, o++, wx++) {
        const wi = rowP + cP;
        const q = qb + QOFF[wq[wi]];
        const pixOff = rowS + cS;
        if (++cP === P) cP = 0;
        if (++cS === S) cS = 0;
        const u = uni[q];
        if (u === 3) {
          // interior of one terrain and obstacle class: exactly the fast path's colour
          const c = code[q];
          const t = c & 7;
          const tv = td[t * SS + pixOff];
          let r: number, g: number, b: number;
          if (t === WATER) {
            anyWater = true;
            const wc = wcol![wrow + (px >> 2)];
            r = (wc & 255) + (tv & 255) - 128;
            g = ((wc >> 8) & 255) + ((tv >> 8) & 255) - 128;
            b = ((wc >> 16) & 255) + ((tv >> 16) & 255) - 128;
          } else {
            r = tv & 255; g = (tv >> 8) & 255; b = (tv >> 16) & 255;
            if (t === LAVA) {
              const gl = lavaGlow[pixOff];
              if (gl !== 0) {
                const dim = (gl * (255 - lmask[rowL + ((wx >> 2) & 255)])) / 65025;
                r = (r + (52 - r) * dim) | 0;
                g = (g + (14 - g) * dim) | 0;
                b = (b + (6 - b) * dim) | 0;
              }
            }
            const c3 = c * 3;
            r = ((r * TM[c3]) >> 8) + TA[c3];
            g = ((g * TM[c3 + 1]) >> 8) + TA[c3 + 1];
            b = ((b * TM[c3 + 2]) >> 8) + TA[c3 + 2];
          }
          const f = 256 + ((macro[rowM + ((wx >> 2) & 127)] * MACRO_K[t]) >> 4);
          r = (r * f) >> 8; g = (g * f) >> 8; b = (b * f) >> 8;
          if ((r | g | b) & ~255) {
            r = r < 0 ? 0 : r > 255 ? 255 : r;
            g = g < 0 ? 0 : g > 255 ? 255 : g;
            b = b < 0 ? 0 : b > 255 ? 255 : b;
          }
          out[o] = (255 << 24) | (b << 16) | (g << 8) | r;
          continue;
        }
        const sx = wsx[wi], sy = wsy[wi];
        const sxy = sx * sy;
        const cf = q * 8;
        const ct = ctype[q];
        let fw = cellF[cf], mwt = cellF[cf + 4]; // forest / mountain coverage
        if ((ct & 512) !== 0) {
          fw += cellF[cf + 1] * sx + cellF[cf + 2] * sy + cellF[cf + 3] * sxy;
          mwt += cellF[cf + 5] * sx + cellF[cf + 6] * sy + cellF[cf + 7] * sxy;
        }
        let show = ct & 7, other = -1;
        let s = 9; // >0: inside the higher-priority terrain by ~s tiles; <0: inside the lower one; 9: interior
        const kind = (ct >> 7) & 3;
        if (kind === 1) {
          // two terrains: weight margin from the cell polynomial plus the fringe jitter
          const ck = q * 5;
          const d = cellK[ck] + cellK[ck + 1] * sx + cellK[ck + 2] * sy + cellK[ck + 3] * sxy + cellK[ck + 4] * (jit[rowJ + (wx & 63)] - 0.5);
          const B = (ct >> 3) & 7;
          if (d < 0) { other = show; show = B; } else other = B;
          s = (ct & 64) !== 0 ? d * third : -d * third;
        } else if (kind === 2) {
          // three or four terrains: total weight per distinct terrain (duplicates folded into their first
          // corner); the winner is painted, the margin to the runner-up gives the border distance
          const w00 = (1 - sx) * (1 - sy), w10 = sx * (1 - sy), w01 = (1 - sx) * sy, w11 = sxy;
          const t00 = code[q] & 7, t10 = code[q + 1] & 7, t01 = code[q + G] & 7, t11 = code[q + G + 1] & 7;
          const jj = jit[rowJ + (wx & 63)] - 0.5;
          const d10 = t10 === t00, d01 = t01 === t00 || t01 === t10, d11 = t11 === t00 || t11 === t10 || t11 === t01;
          let b1 = t00;
          let v1 = w00 + (d10 ? w10 : 0) + (t01 === t00 ? w01 : 0) + (t11 === t00 ? w11 : 0) + BIAS[t00] + jj * JW[t00];
          let b2 = -1, v2 = -9;
          if (!d10) {
            const v = w10 + (t01 === t10 ? w01 : 0) + (t11 === t10 ? w11 : 0) + BIAS[t10] + jj * JW[t10];
            if (v > v1) { b2 = b1; v2 = v1; b1 = t10; v1 = v; } else { b2 = t10; v2 = v; }
          }
          if (!d01) {
            const v = w01 + (t11 === t01 ? w11 : 0) + BIAS[t01] + jj * JW[t01];
            if (v > v1) { b2 = b1; v2 = v1; b1 = t01; v1 = v; } else if (v > v2) { b2 = t01; v2 = v; }
          }
          if (!d11) {
            const v = w11 + BIAS[t11] + jj * JW[t11];
            if (v > v1) { b2 = b1; v2 = v1; b1 = t11; v1 = v; } else if (v > v2) { b2 = t11; v2 = v; }
          }
          show = b1;
          if (b2 >= 0) {
            other = b2;
            const d = (v1 - v2) * third;
            s = PRIO[b1] > PRIO[b2] ? d : -d;
          }
        }

        const tv = td[show * SS + pixOff];
        let r = tv & 255, g = (tv >> 8) & 255, b = (tv >> 16) & 255;
        if (show === LAVA) {
          const gl = lavaGlow[pixOff];
          if (gl !== 0) {
            // dim the cracks in "cooler" world regions (towards a dull, dark red)
            const dim = (gl * (255 - lmask[rowL + ((wx >> 2) & 255)])) / 65025;
            r += (52 - r) * dim;
            g += (14 - g) * dim;
            b += (6 - b) * dim;
          }
        }

        if (show === WATER) {
          anyWater = true;
          const wc = wcol![wrow + (px >> 2)];
          r = (wc & 255) + r - 128;
          g = ((wc >> 8) & 255) + g - 128;
          b = ((wc >> 16) & 255) + b - 128;
          if (s < 0) {
            const ds = -s;
            const k1 = 1 - ds * 3;
            if (k1 > 0) {
              const w1 = k1 * k1 * 0.72;
              r += (92 - r) * w1;
              g += (198 - g) * w1;
              b += (208 - b) * w1;
            }
            if (ds < 0.045) {
              const w2 = (1 - ds / 0.045) * 0.82;
              r += (236 - r) * w2;
              g += (248 - g) * w2;
              b += (255 - b) * w2;
            }
            // foam canvases cover the chunk's own pixels only (not the side or bottom margins)
            if (ds < 0.16 && px >= 0 && px < vw && py < vh && !roads[((wy * invT) | 0) * mw + ((wx * invT) | 0)]) {
              if (!foamA) {
                foamA = new Uint8ClampedArray(hw * hh * 4);
                foamB = new Uint8ClampedArray(hw * hh * 4);
              }
              const hi = ((py >> 1) * hw + (px >> 1)) * 4;
              const a1 = ds < 0.025 ? 0 : 1 - Math.abs(ds - 0.06) / 0.035;
              const a2 = 1 - Math.abs(ds - 0.115) / 0.035;
              if (a1 > 0) {
                const v = a1 * 210;
                foamA[hi] = 240; foamA[hi + 1] = 250; foamA[hi + 2] = 255;
                if (v > foamA[hi + 3]) foamA[hi + 3] = v;
              }
              if (a2 > 0) {
                const v = a2 * 150;
                foamB![hi] = 240; foamB![hi + 1] = 250; foamB![hi + 2] = 255;
                if (v > foamB![hi + 3]) foamB![hi + 3] = v;
              }
            }
          }
        } else if (s !== 9) {
          if (other === WATER) {
            // wet bank where land meets water
            if (s < 0.2) {
              const k = 1 - s * 5;
              const w = Math.sqrt(k) * 0.85;
              const bk = show * 3;
              r += (BKC[bk] - r) * w;
              g += (BKC[bk + 1] - g) * w;
              b += (BKC[bk + 2] - b) * w;
              if (s < 0.04) {
                const f = 0.78 + 5.5 * s;
                r *= f; g *= f; b *= f;
              }
            }
          } else if (other === LAVA) {
            // scorched ground next to lava, with an ember glow at the very edge
            if (s < 0.14) {
              const k = 1 - s / 0.14;
              const w = k * k * 0.75;
              r += (40 - r) * w;
              g += (26 - g) * w;
              b += (20 - b) * w;
              if (s < 0.03) { const e = 1 - s / 0.03; r += 80 * e; g += 22 * e; }
            }
          } else if (s > 0) {
            // higher terrain: darker painted rim along its edge
            if (s < 0.07) {
              const k = 1 - s / 0.07;
              const f = 1 - 0.3 * k * k;
              r *= f; g *= f; b *= f;
            }
          } else if (s > -0.15) {
            // lower terrain: soft contact shadow under the higher one
            const k = 1 + s / 0.15;
            const f = 1 - 0.26 * k * k;
            r *= f; g *= f; b *= f;
          }
          if (show === LAVA && s < 0 && s > -0.1 && other !== WATER) {
            // cooled crust where lava touches land
            const k = (1 + s / 0.1) * 0.55;
            r = r * (1 - k) + 30 * k;
            g = g * (1 - k) + 24 * k;
            b = b * (1 - k) + 22 * k;
          }
        }

        if (show !== WATER) {
          if (fw > 0.15) {
            // forest floor: darker, tinted per terrain
            const f = fw >= 0.85 ? 1 : (fw - 0.15) * (1 / 0.7);
            const k = show * 3;
            r *= 1 - FTI[k] * f;
            g *= 1 - FTI[k + 1] * f;
            b *= 1 - FTI[k + 2] * f;
          } else if (mwt > 0.15) {
            const f = (mwt >= 0.85 ? 1 : (mwt - 0.15) * (1 / 0.7)) * 0.6;
            const k = show * 3;
            r += (RTC[k] - r) * f;
            g += (RTC[k + 1] - g) * f;
            b += (RTC[k + 2] - b) * f;
          }
        }

        const f = 256 + ((macro[rowM + ((wx >> 2) & 127)] * MACRO_K[show]) >> 4);
        r = (r * f) >> 8;
        g = (g * f) >> 8;
        b = (b * f) >> 8;
        if ((r | g | b) & ~255) {
          r = r < 0 ? 0 : r > 255 ? 255 : r;
          g = g < 0 ? 0 : g > 255 ? 255 : g;
          b = b < 0 ? 0 : b > 255 ? 255 : b;
        }
        out[o] = (255 << 24) | (b << 16) | (g << 8) | r;
      }
    }
    this.foamA = foamA;
    this.foamB = foamB;
    if (anyWater) this.anyWater = true;
  }
}

/** Base positions (tile units) for trees inside a forest tile; several layouts for variety. */
const TREE_SLOTS: [number, number][][] = [
  [[0.25, 0.32], [0.72, 0.36], [0.48, 0.6], [0.2, 0.84], [0.76, 0.86]],
  [[0.5, 0.3], [0.2, 0.52], [0.8, 0.55], [0.42, 0.82], [0.85, 0.88]],
  [[0.3, 0.35], [0.78, 0.3], [0.6, 0.62], [0.18, 0.72], [0.5, 0.9]],
  [[0.22, 0.3], [0.62, 0.42], [0.3, 0.66], [0.82, 0.72], [0.5, 0.92]],
];

const shadowCache = new Map<number, HTMLCanvasElement>();

/** Soft contact shadow below an obstacle sprite, offset to the bottom-right (pre-rendered per radius). */
function drawContactShadow(ctx: Ctx, x: number, y: number, r: number): void {
  const key = Math.round(r * 2);
  let c = shadowCache.get(key);
  if (!c) {
    const rr = key / 2;
    const [cv, sctx] = makeCanvas(rr * 2 + 2, rr + 2);
    sctx.translate(rr + 1, rr / 2 + 1);
    sctx.scale(1, 0.42);
    const g = sctx.createRadialGradient(0, 0, 0, 0, 0, rr);
    g.addColorStop(0, 'rgba(10,20,5,0.42)');
    g.addColorStop(0.6, 'rgba(10,20,5,0.2)');
    g.addColorStop(1, 'rgba(10,20,5,0)');
    sctx.fillStyle = g;
    sctx.beginPath();
    sctx.arc(0, 0, rr, 0, Math.PI * 2);
    sctx.fill();
    shadowCache.set(key, cv);
    c = cv;
  }
  ctx.drawImage(c, Math.round(x + r * 0.28 - c.width / 2), Math.round(y + r * 0.05 - c.height / 2));
}

function toCanvas(data: Uint8ClampedArray, w: number, h: number): HTMLCanvasElement {
  const [c, ctx] = makeCanvas(w, h);
  const img = ctx.createImageData(w, h);
  img.data.set(data);
  ctx.putImageData(img, 0, 0);
  return c;
}

/** Distance from each water tile centre to the nearest land tile centre (chamfer), minus 0.5; land = 0. */
function computeWaterDepth(map: DecodedMap): Float32Array {
  const { width: w, height: h } = map;
  const d = new Float32Array(w * h);
  const BIG = 1e6;
  for (let i = 0; i < w * h; i++) d[i] = map.terrain[i] === WATER ? BIG : 0;
  const D = Math.SQRT2;
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      const i = y * w + x;
      if (d[i] === 0) continue;
      let v = d[i];
      if (x > 0) v = Math.min(v, d[i - 1] + 1);
      if (y > 0) {
        v = Math.min(v, d[i - w] + 1);
        if (x > 0) v = Math.min(v, d[i - w - 1] + D);
        if (x < w - 1) v = Math.min(v, d[i - w + 1] + D);
      }
      d[i] = v;
    }
  }
  for (let y = h - 1; y >= 0; y--) {
    for (let x = w - 1; x >= 0; x--) {
      const i = y * w + x;
      if (d[i] === 0) continue;
      let v = d[i];
      if (x < w - 1) v = Math.min(v, d[i + 1] + 1);
      if (y < h - 1) {
        v = Math.min(v, d[i + w] + 1);
        if (x < w - 1) v = Math.min(v, d[i + w + 1] + D);
        if (x > 0) v = Math.min(v, d[i + w - 1] + D);
      }
      d[i] = v;
    }
  }
  for (let i = 0; i < w * h; i++) {
    if (map.terrain[i] === WATER) d[i] = Math.min(6, Math.max(0, d[i] - 0.5));
  }
  return d;
}
