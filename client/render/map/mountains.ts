// World-space mountain massifs (agent: map-art; seams + speed: art-polish).
//
// Instead of stamping one sprite per mountain tile (which reads as a pile of cones), every mountain range
// is a single procedural height field defined in world space:
//   * a signed distance field (4 cells per tile) gives the distance from any point to the edge of the
//     range, so long walls get a continuous spine and wide ranges grow taller in the middle;
//   * the sampling position is domain-warped, so the foot of the range wanders organically instead of
//     following tile edges;
//   * faceted pyramids (peak sites) give crisp lit and shadowed faces, a ridged multifractal carves crests
//     and gullies; in narrow ranges the base mass fades out and the pyramids are steepened, so small
//     clusters read as groups of peaks instead of a block on a plinth (the skirt meets the faces through a
//     smooth minimum).
// Heights and colours live on a lattice of SUBS x SUBS samples per tile that does not depend on the tile
// size. Samples are computed once per map tile (on demand or ahead of time in idle callbacks) and cached in
// the MountainField, which is shared by every renderer of the same map (mountainField()).
// A chunk renders its massif with a front-to-back voxel-span pass in the 3/4 projection (screen y = ground
// y - height) over its own ground rows PLUS KN rows behind and KS rows in front, and over its own columns
// plus the side margin plus one pixel. The extra pixels only decide outlines and crest lines exactly like a
// render of the whole map would, then they are dropped: neighbouring chunks produce identical pixels on both
// sides of every join (the old renderer outlined the first/last pixel column of each chunk as a silhouette
// edge and dithered with chunk-local indices, which left dark double columns at the joins).
// Tall spans (faces turned towards the viewer) are shaded from the sample's colour at the top to the previous
// sample's colour at the bottom, with per-pixel grain and ambient occlusion at the foot, so steep faces get
// texture instead of vertical streaks.
// Every pixel remembers the tile row that produced it, so the terrain baker keeps occlusion with tree
// sprites correct.
import type { DecodedMap } from '../../../shared/types';
import { makeCanvas, type Ctx } from '../paint';
import { PNoise, Prng, hash32 } from './noise';

const MOUNTAIN = 2;
const SAND = 2;
const WATER = 7;
/** Distance-field cells per tile. */
const SUB = 4;
/** Distance-field margin in cells (cells outside the map copy the nearest edge cell). */
const MARGIN = 12;
/** Height/colour samples per tile edge (independent of the tile size in pixels). */
const SUBS = 24;
/** Tallest allowed massif, in tiles (the chunk top margin must cover it). */
export const MAX_MOUNTAIN_H = 1.9;
/** Tile rows behind / in front of a chunk that can overlap its massif pixels (ceil(MAX_MOUNTAIN_H)). */
const KN = 2, KS = 2;
/** Terrace step (tiles) of sandstone ledges. */
const TERRACE = 0.34;
/** Faces stored per peak site. */
const MAX_FACES = 6;
/** Band code of an empty layer pixel. */
const EMPTY = 255;
/** Smooth-minimum width (tiles) between the faces and the skirt of a range. */
const SMIN_K = 0.3;

type RGB = [number, number, number];

interface Look {
  /** Rock ramp dark -> light (6 stops). */
  ramp: RGB[];
  outline: RGB;
  /** Snow line in tiles (99 = never). */
  snow: number;
  /** Ground colour the lowest slopes blend into. */
  foot: RGB;
  /** Sparse vegetation on gentle low slopes. */
  veg: RGB | null;
  strata: boolean;
  lava: boolean;
}

const hx = (c: string): RGB => {
  const n = parseInt(c.slice(1), 16);
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
};
const R6 = (...c: string[]): RGB[] => c.map(hx);

/** Looks per terrain index (TERRAIN_IDS order). */
const LOOKS: Look[] = [
  // grass: grey-brown granite, grassy lower slopes, snow only on the highest summits
  { ramp: R6('#25211e', '#3d3732', '#5f574d', '#8a7f6f', '#b7ab95', '#e6dcc6'), outline: hx('#1e1a16'), snow: 1.45, foot: hx('#4f7f2c'), veg: hx('#5f8d34'), strata: false, lava: false },
  // dirt: warm earthy rock
  { ramp: R6('#271d15', '#433326', '#67513c', '#927659', '#bfa27c', '#e7d1ac'), outline: hx('#1f1610'), snow: 1.6, foot: hx('#6d5538'), veg: hx('#77783a'), strata: false, lava: false },
  // sand: banded red sandstone with mesa ledges
  { ramp: R6('#4a2412', '#73391c', '#a6582c', '#d27f45', '#eda96c', '#fbd6a2'), outline: hx('#3a1a0c'), snow: 99, foot: hx('#d6b276'), veg: null, strata: true, lava: false },
  // snow: blue-grey rock under heavy snow
  { ramp: R6('#1f2533', '#343d50', '#536075', '#7d8a9f', '#aab6c8', '#d8e1ec'), outline: hx('#1a2030'), snow: 0.42, foot: hx('#e4ecf5'), veg: null, strata: false, lava: false },
  // swamp: dark mossy stone
  { ramp: R6('#1b1f17', '#2d3427', '#475139', '#6b7653', '#949d78', '#c0c6a4'), outline: hx('#151912'), snow: 99, foot: hx('#454c2c'), veg: hx('#56662e'), strata: false, lava: false },
  // rough: ochre crags
  { ramp: R6('#2c2014', '#4a3722', '#735638', '#9f7d54', '#c9a87a', '#efd8ae'), outline: hx('#22180e'), snow: 1.6, foot: hx('#9a8358'), veg: hx('#8e8a44'), strata: true, lava: false },
  // lava: black basalt with glowing gullies
  { ramp: R6('#0b0808', '#181212', '#2a2120', '#40332f', '#5c4b43', '#7d6a5d'), outline: hx('#090606'), snow: 99, foot: hx('#2a1d18'), veg: null, strata: false, lava: true },
  // water (never used for mountains, kept for indexing)
  { ramp: R6('#25211e', '#3d3732', '#5f574d', '#8a7f6f', '#b7ab95', '#e6dcc6'), outline: hx('#1e1a16'), snow: 1.45, foot: hx('#4f7f2c'), veg: null, strata: false, lava: false },
];

// Light from the upper left (west, a little from the viewer, mostly above). x = east, y = south, z = up.
const LX = -0.66, LY = 0.12, LZ = 0.74;

/**
 * Rendered mountains of one chunk: RGBA pixels plus the tile row (band) that produced each pixel, in the
 * chunk canvas' coordinates (x = side margin + chunk px, y = top margin + ground y).
 */
export interface MountainLayer {
  /** Buffer size (px); canvas pixel (x, y) is buffer index y * w + x + xo. */
  w: number;
  h: number;
  /** Buffer column of canvas x = 0. */
  xo: number;
  px: Uint32Array;
  /** Band code per pixel: the chunk's own rows are b0 .. b0 + rows - 1; other codes belong to neighbouring
   *  rows (rendered only for the outline decisions), 255 = empty. */
  band: Uint8Array;
  b0: number;
  /** Per own row: x0, y0, x1, y1 (inclusive, canvas coordinates) of its pixels, x0 > x1 when empty. */
  box: Int32Array;
  rows: number;
}

// Scratch buffers of renderChunk (reused: a layer is valid until the next renderChunk call) and the flat
// index range written by the last call, cleared before the next one.
let bufPx: Uint32Array | null = null;
let bufBand: Uint8Array | null = null;
let dirtyA = 0, dirtyB = 0;
// scratch coarse-lattice windows of renderChunk (heights, colours, running maximum height)
let latH: Float32Array | null = null;
let latC: Uint32Array | null = null;
let latP: Float32Array | null = null;
// scratch ImageData of blitBands (reused while the size matches)
let blitImg: ImageData | null = null;

let grain: Float32Array | null = null;
/** 64 x 64 periodic grain in [-1, 1] (slightly smoothed white noise) for crisp rock texture. */
function grainTable(): Float32Array {
  if (grain) return grain;
  const raw = new Float32Array(64 * 64);
  let s = 0x2545f491;
  for (let i = 0; i < raw.length; i++) {
    s ^= s << 13; s ^= s >>> 17; s ^= s << 5;
    raw[i] = ((s >>> 0) / 4294967296) * 2 - 1;
  }
  const g = new Float32Array(64 * 64);
  for (let y = 0; y < 64; y++) {
    for (let x = 0; x < 64; x++) {
      // vertical smear: rock faces read as streaked cliffs
      const a = raw[y * 64 + x], b = raw[((y + 1) & 63) * 64 + x], c = raw[((y + 63) & 63) * 64 + x];
      g[y * 64 + x] = a * 0.6 + (b + c) * 0.3;
    }
  }
  grain = g;
  return g;
}

/** Height (tiles) and packed ABGR colour of the SUBS x SUBS samples of one tile. */
interface TileSamples {
  h: Float32Array;
  c: Uint32Array;
  /** True if any sample has a height. */
  any: boolean;
}

const fieldCache = new WeakMap<DecodedMap, Map<number, MountainField>>();

/** The mountain field of a map (shared by all renderers of that map, whatever their tile size). */
export function mountainField(map: DecodedMap, seed: number): MountainField {
  let bySeed = fieldCache.get(map);
  if (!bySeed) {
    bySeed = new Map();
    fieldCache.set(map, bySeed);
  }
  let f = bySeed.get(seed);
  if (!f) {
    f = new MountainField(map, seed);
    bySeed.set(seed, f);
  }
  return f;
}

/** Signed distance (tiles) from points to the edge of the mountain ranges, plus per-tile helpers. */
export class MountainField {
  readonly any: boolean;
  private readonly gw: number;
  private readonly gh: number;
  private readonly dist: Float32Array;
  /** Per tile: 1 if a mountain tile lies within one tile (cheap reject for height evaluation). */
  private readonly near: Uint8Array;
  private readonly nWarp: PNoise;
  private readonly nRidge: PNoise;
  /** Site data: x, y (tiles), summit height (tiles), squared radius, face count. */
  private readonly sx: Float32Array;
  private readonly sy: Float32Array;
  private readonly sh: Float32Array;
  private readonly sr2: Float32Array;
  private readonly sf: Uint8Array;
  /** Face normals scaled by the face slope: MAX_FACES pairs (nx, ny) per site. */
  private readonly fn: Float32Array;
  /** Spatial index: sites whose influence disc reaches tile i are idxList[idxStart[i] .. idxStart[i+1]). */
  private readonly idxStart: Int32Array;
  private readonly idxList: Int32Array;
  private readonly ox: number;
  private readonly oy: number;
  /** Cached samples per tile index (only tiles near a mountain). */
  private readonly samples = new Map<number, TileSamples>();
  private warmIdx = 0;
  private warming = false;

  constructor(private readonly map: DecodedMap, seed: number) {
    const { width: w, height: h } = map;
    let any = false;
    for (let i = 0; i < w * h; i++) if (map.obstacles[i] === MOUNTAIN) { any = true; break; }
    this.any = any;
    this.gw = w * SUB + MARGIN * 2;
    this.gh = h * SUB + MARGIN * 2;
    this.dist = any ? this.buildDistance() : new Float32Array(0);
    this.near = new Uint8Array(w * h);
    if (any) {
      for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        if (map.obstacles[y * w + x] !== MOUNTAIN) continue;
        for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
          const xx = x + dx, yy = y + dy;
          if (xx >= 0 && yy >= 0 && xx < w && yy < h) this.near[yy * w + xx] = 1;
        }
      }
    }
    this.nWarp = new PNoise(256, 7001);
    this.nRidge = new PNoise(256, 7003);
    this.ox = ((seed * 0.6180339) % 1) * 200;
    this.oy = ((seed * 0.4142135) % 1) * 200;
    // ---- peak sites: faceted pyramids whose summits scale with the depth inside the range
    let n = 0;
    for (let i = 0; i < w * h; i++) if (map.obstacles[i] === MOUNTAIN) n += 3;
    this.sx = new Float32Array(n);
    this.sy = new Float32Array(n);
    this.sh = new Float32Array(n);
    this.sr2 = new Float32Array(n);
    this.sf = new Uint8Array(n);
    this.fn = new Float32Array(n * MAX_FACES * 2);
    let k = 0;
    for (let ty = 0; ty < h; ty++) {
      for (let tx = 0; tx < w; tx++) {
        const ti = ty * w + tx;
        if (map.obstacles[ti] !== MOUNTAIN) continue;
        const r = new Prng(hash32(tx, ty, seed ^ 0x6d7a));
        const count = r.next() < 0.45 ? 3 : 2;
        for (let q = 0; q < count; q++) {
          const main = q === 0;
          const x = tx + (main ? r.range(0.3, 0.7) : r.range(0.08, 0.92));
          const y = ty + (main ? r.range(0.3, 0.66) : r.range(0.12, 0.88));
          const F = Math.max(0.05, this.sdf(x, y));
          const E = 2.2 * (1 - Math.exp(-F * 1.9));
          const hgt = E * (main ? r.range(0.8, 1.0) : r.range(0.5, 0.78));
          const faces = r.next() < 0.45 ? 4 : r.next() < 0.6 ? 5 : 6;
          const th0 = r.range(0, Math.PI * 2);
          let kmin = 99;
          for (let f = 0; f < MAX_FACES; f++) {
            const ff = f % faces;
            const ang = th0 + (ff / faces) * Math.PI * 2 + r.range(-0.22, 0.22);
            const slope = r.range(1.25, 2.05);
            if (slope < kmin) kmin = slope;
            this.fn[(k * MAX_FACES + f) * 2] = Math.cos(ang) * slope;
            this.fn[(k * MAX_FACES + f) * 2 + 1] = Math.sin(ang) * slope;
          }
          // small ranges: steepen the faces so the pyramid comes down near the outline instead of being cut
          // off by the skirt (which reads as a plinth under a cone)
          const need = hgt / (F + 0.12);
          if (kmin < need) {
            const sc = need / kmin;
            for (let f = 0; f < MAX_FACES * 2; f++) this.fn[k * MAX_FACES * 2 + f] *= sc;
            kmin = need;
          }
          this.sx[k] = x;
          this.sy[k] = y;
          this.sh[k] = hgt;
          // the pyramid reaches zero within h / (min slope * cos(half the face angle)) of its summit
          const rad = hgt / (kmin * Math.cos(Math.PI / faces) * 0.92);
          this.sr2[k] = rad * rad;
          this.sf[k] = faces;
          k++;
        }
      }
    }
    // ---- spatial index: every site is listed in each tile its influence disc reaches
    const nSites = k;
    const counts = new Int32Array(w * h + 1);
    const visit = (s: number, fn: (ti: number) => void): void => {
      const rad = Math.sqrt(this.sr2[s]);
      const cx = this.sx[s], cy = this.sy[s];
      const x0 = Math.max(0, Math.floor(cx - rad)), x1 = Math.min(w - 1, Math.floor(cx + rad));
      const y0 = Math.max(0, Math.floor(cy - rad)), y1 = Math.min(h - 1, Math.floor(cy + rad));
      for (let ty = y0; ty <= y1; ty++) {
        const dy = cy < ty ? ty - cy : cy > ty + 1 ? cy - ty - 1 : 0;
        for (let tx = x0; tx <= x1; tx++) {
          const dx = cx < tx ? tx - cx : cx > tx + 1 ? cx - tx - 1 : 0;
          if (dx * dx + dy * dy < this.sr2[s]) fn(ty * w + tx);
        }
      }
    };
    for (let s = 0; s < nSites; s++) visit(s, (ti) => { counts[ti + 1]++; });
    for (let i = 0; i < w * h; i++) counts[i + 1] += counts[i];
    this.idxStart = counts;
    this.idxList = new Int32Array(counts[w * h]);
    const fill = counts.slice(0, w * h);
    for (let s = 0; s < nSites; s++) visit(s, (ti) => { this.idxList[fill[ti]++] = s; });
    // tallest first, so height() can stop as soon as no remaining site can beat the best height so far
    const sh = this.sh;
    for (let ti = 0; ti < w * h; ti++) {
      const a = this.idxStart[ti], b = this.idxStart[ti + 1];
      if (b - a > 1) {
        const part = Array.from(this.idxList.subarray(a, b)).sort((p, q) => sh[q] - sh[p] || p - q);
        this.idxList.set(part, a);
      }
    }
  }

  /** Chamfer distance transform on the sub-cell grid: >0 inside a range (tiles to its edge), <0 outside. */
  private buildDistance(): Float32Array {
    const { map, gw, gh } = this;
    const mw = map.width, mh = map.height;
    const d = new Float32Array(gw * gh);
    const BIG = 1e6;
    for (let j = 0; j < gh; j++) {
      const ty = Math.min(mh - 1, Math.max(0, Math.floor((j - MARGIN) / SUB)));
      for (let i = 0; i < gw; i++) {
        const tx = Math.min(mw - 1, Math.max(0, Math.floor((i - MARGIN) / SUB)));
        d[j * gw + i] = map.obstacles[ty * mw + tx] === MOUNTAIN ? BIG : 0;
      }
    }
    const D = Math.SQRT2;
    for (let j = 0; j < gh; j++) {
      for (let i = 0; i < gw; i++) {
        const p = j * gw + i;
        if (d[p] === 0) continue;
        let v = d[p];
        if (i > 0) v = Math.min(v, d[p - 1] + 1);
        if (j > 0) {
          v = Math.min(v, d[p - gw] + 1);
          if (i > 0) v = Math.min(v, d[p - gw - 1] + D);
          if (i < gw - 1) v = Math.min(v, d[p - gw + 1] + D);
        }
        d[p] = v;
      }
    }
    for (let j = gh - 1; j >= 0; j--) {
      for (let i = gw - 1; i >= 0; i--) {
        const p = j * gw + i;
        if (d[p] === 0) continue;
        let v = d[p];
        if (i < gw - 1) v = Math.min(v, d[p + 1] + 1);
        if (j < gh - 1) {
          v = Math.min(v, d[p + gw] + 1);
          if (i < gw - 1) v = Math.min(v, d[p + gw + 1] + D);
          if (i > 0) v = Math.min(v, d[p + gw - 1] + D);
        }
        d[p] = v;
      }
    }
    for (let p = 0; p < d.length; p++) d[p] = d[p] === 0 ? -0.5 / SUB : (d[p] - 0.5) / SUB;
    return d;
  }

  /** Bilinear signed distance (tiles) at world tile coordinates. */
  private sdf(x: number, y: number): number {
    const gx = x * SUB - 0.5 + MARGIN, gy = y * SUB - 0.5 + MARGIN;
    let i = Math.floor(gx), j = Math.floor(gy);
    let fx = gx - i, fy = gy - j;
    if (i < 0) { i = 0; fx = 0; } else if (i >= this.gw - 1) { i = this.gw - 2; fx = 1; }
    if (j < 0) { j = 0; fy = 0; } else if (j >= this.gh - 1) { j = this.gh - 2; fy = 1; }
    const p = j * this.gw + i;
    const d = this.dist;
    const a = d[p] + (d[p + 1] - d[p]) * fx;
    const b = d[p + this.gw] + (d[p + this.gw + 1] - d[p + this.gw]) * fx;
    return a + (b - a) * fy;
  }

  /**
   * Massif height in tiles. (x, y) = world tile coordinates, (wx, wy) = the domain-warped position used
   * for the range outline; tw = terrace weight (sandstone ledges). The surface is the upper envelope of
   * faceted pyramids (crisp lit and shadowed faces, V-shaped valleys between summits), roughened by a
   * ridged noise and clipped by a steep skirt that follows the warped outline of the range. Writes the
   * crest value (0 gully .. 1 crest) to out[0].
   */
  height(x: number, y: number, wx: number, wy: number, tw: number, out: Float32Array, nBase: number): number {
    const F = this.sdf(wx, wy);
    if (F <= 0) { out[0] = 0; return 0; }
    const mw = this.map.width;
    // lumpy base mass filling the whole range, so the summits rise out of one massif
    const rl = 1 - Math.abs(2 * nBase - 1);
    // (narrow ranges get little of it: their pyramids alone make cones instead of a block)
    const fb = F >= 1.1 ? 1 : F <= 0.2 ? 0 : ((F - 0.2) / 0.9) * ((F - 0.2) / 0.9) * (3 - 2 * ((F - 0.2) / 0.9));
    let best = 0.72 * (1 - Math.exp(-F * 2.4)) * (0.6 + 0.55 * rl) * fb;
    // faceted peaks: the highest pyramid over this point (a pyramid never rises above its apex height,
    // and the candidates are sorted tallest first)
    const { sx, sy, sh, sr2, sf, fn, idxStart, idxList } = this;
    const ti = Math.floor(y) * mw + Math.floor(x);
    const e = idxStart[ti + 1];
    for (let n = idxStart[ti]; n < e; n++) {
      const k = idxList[n];
      if (sh[k] <= best) break;
      const ddx = x - sx[k], ddy = y - sy[k];
      if (ddx * ddx + ddy * ddy >= sr2[k]) continue;
      let m = -1e9;
      const nf = sf[k];
      let o = k * MAX_FACES * 2;
      for (let f = 0; f < nf; f++, o += 2) {
        const v = fn[o] * ddx + fn[o + 1] * ddy;
        if (v > m) m = v;
      }
      const hp = sh[k] - m;
      if (hp > best) best = hp;
    }
    // crags: ridged noise roughens the facets and marks crests/gullies for shading
    const ox = this.ox, oy = this.oy;
    const nr = this.nRidge;
    let r1 = 1 - Math.abs(2 * nr.at(x * 1.6 + ox, y * 1.6 + oy) - 1);
    r1 *= r1;
    let r2 = 1 - Math.abs(2 * nr.at(x * 3.7 + 51.7, y * 3.7 + 13.3) - 1);
    r2 *= r2;
    const ridge = r1 * 0.65 + r2 * 0.35 * (0.4 + 0.6 * r1);
    out[0] = ridge;
    let H = best * (1 + 0.16 * (ridge - 0.5));
    // skirt along the outline of the range; its steepness wanders, and a smooth minimum rounds the crease
    // where the faces meet it, so the foot does not read as a separate plinth
    const skirt = F * (1.9 + 1.5 * nBase);
    const dh = H - skirt;
    if (dh > -SMIN_K) {
      if (dh >= SMIN_K) H = skirt;
      else {
        const hk = (SMIN_K - Math.abs(dh)) / SMIN_K;
        H = Math.min(H, skirt) - hk * hk * SMIN_K * 0.25;
      }
      if (H < 0) H = 0;
    }
    if (tw > 0) {
      // flat ledges with steep risers, blended in by the share of sandstone around
      const st = TERRACE;
      const q = H / st;
      const fl = Math.floor(q);
      const fr = q - fl;
      const Ht = (fl + (fr > 0.62 ? (fr - 0.62) / 0.38 : 0) * 0.85 + fr * 0.15) * st;
      H += (Ht - H) * tw * 0.6;
    }
    // soft ceiling: heights above 70% of the maximum are compressed, so summits stay pointed
    const knee = MAX_MOUNTAIN_H * 0.7;
    if (H > knee) {
      const e2 = H - knee, room = MAX_MOUNTAIN_H - knee;
      H = knee + e2 / (1 + e2 / room);
    }
    return H;
  }

  /** True if any mountain tile lies within one tile of the tile rows/columns given. */
  touches(tx0: number, ty0: number, tx1: number, ty1: number): boolean {
    if (!this.any) return false;
    const { width: w, height: h } = this.map;
    for (let y = Math.max(0, ty0); y <= Math.min(h - 1, ty1); y++) {
      for (let x = Math.max(0, tx0); x <= Math.min(w - 1, tx1); x++) if (this.near[y * w + x]) return true;
    }
    return false;
  }

  isNear(tx: number, ty: number): boolean {
    const { width: w, height: h } = this.map;
    if (tx < 0 || ty < 0 || tx >= w || ty >= h) return false;
    return this.near[ty * w + tx] === 1;
  }

  /**
   * Pre-compute the samples of every tile near a mountain in idle callbacks (a few tiles at a time), so
   * later chunk bakes only render. Safe to call repeatedly.
   */
  warmUp(): void {
    if (this.warming || !this.any || typeof requestIdleCallback !== 'function') return;
    this.warming = true;
    const n = this.map.width * this.map.height;
    const step = (d: IdleDeadline): void => {
      while (this.warmIdx < n && d.timeRemaining() > 3) {
        const i = this.warmIdx++;
        if (this.near[i] && !this.samples.has(i)) this.tileSamples(i % this.map.width, (i / this.map.width) | 0);
      }
      if (this.warmIdx < n) requestIdleCallback(step, { timeout: 2000 });
      else this.warming = false;
    };
    requestIdleCallback(step, { timeout: 2000 });
  }

  /** Samples of a tile near a mountain (computed on first use). */
  private tileSamples(tx: number, ty: number): TileSamples {
    const ti = ty * this.map.width + tx;
    let s = this.samples.get(ti);
    if (!s) {
      s = this.computeTile(tx, ty);
      this.samples.set(ti, s);
    }
    return s;
  }

  /**
   * Heights of the (SUBS + 2)^2 samples around tile (tx, ty) (one ring from the neighbours for the
   * gradients), then the shaded colours of the tile's own SUBS^2 samples. Sample (I, J) sits at world tile
   * coordinates (I / SUBS, J / SUBS); every value is a pure function of (I, J).
   */
  private computeTile(tx: number, ty: number): TileSamples {
    const map = this.map;
    const mw = map.width, mh = map.height;
    const ter = map.terrain;
    const N = SUBS + 2;
    const Hs = new Float32Array(N * N);
    const Rs = new Float32Array(N * N);
    const La = new Uint8Array(N * N);
    const Lb = new Uint8Array(N * N);
    const Lw = new Float32Array(N * N);
    const out = new Float32Array(1);
    const wsum = new Float32Array(8);
    const nw = this.nWarp;
    const ox = this.ox, oy = this.oy;
    const I0 = tx * SUBS - 1, J0 = ty * SUBS - 1;
    // The smooth noise fields (domain warp, lumpy base) vary over ~2 tiles: they are evaluated on a coarse
    // world-aligned grid of every 4th sample and interpolated bilinearly (identical in every tile).
    const nr = this.nRidge;
    const gi0 = I0 >> 2, gj0 = J0 >> 2;
    const gw = ((I0 + N - 1) >> 2) - gi0 + 2, gh = ((J0 + N - 1) >> 2) - gj0 + 2;
    const gX = new Float32Array(gw * gh), gY = new Float32Array(gw * gh), gB = new Float32Array(gw * gh);
    for (let j = 0; j < gh; j++) {
      const y = ((gj0 + j) * 4) / SUBS;
      for (let i = 0; i < gw; i++) {
        const x = ((gi0 + i) * 4) / SUBS;
        const g = j * gw + i;
        // two octaves: broad drift across tile edges plus lobes, so the foot of a range is not a straight wall
        gX[g] = (nw.at(x * 0.55 + ox, y * 0.55 + oy) - 0.5) * 0.75 + (nw.at(x * 1.7 + 91.1, y * 1.7 + 23.7) - 0.5) * 0.26;
        gY[g] = (nw.at(x * 0.55 + oy + 37.3, y * 0.55 + ox + 11.9) - 0.5) * 0.75 + (nw.at(x * 1.7 + 45.9, y * 1.7 + 71.3) - 0.5) * 0.26;
        gB[g] = nr.at(x * 0.7 + oy + 17.1, y * 0.7 + ox + 3.3);
      }
    }
    for (let jj = 0; jj < N; jj++) {
      const J = J0 + jj;
      const y = J / SUBS;
      const sty = Math.floor(y);
      if (sty < 0 || sty >= mh) continue;
      const gj = (J >> 2) - gj0, fy = (J & 3) * 0.25;
      for (let ii = 0; ii < N; ii++) {
        const I = I0 + ii;
        const x = I / SUBS;
        const stx = Math.floor(x);
        if (stx < 0 || stx >= mw || !this.near[sty * mw + stx]) continue;
        const g = gj * gw + (I >> 2) - gi0, fx = (I & 3) * 0.25;
        const w00 = (1 - fx) * (1 - fy), w10 = fx * (1 - fy), w01 = (1 - fx) * fy, w11 = fx * fy;
        // domain warp so the foot wanders across tile edges
        const wx = x + gX[g] * w00 + gX[g + 1] * w10 + gX[g + gw] * w01 + gX[g + gw + 1] * w11;
        const wy = y + gY[g] * w00 + gY[g + 1] * w10 + gY[g + gw] * w01 + gY[g + gw + 1] * w11;
        const nBase = gB[g] * w00 + gB[g + 1] * w10 + gB[g + gw] * w01 + gB[g + gw + 1] * w11;
        // look weights: smooth bilinear weights of the four nearest tile centres (warped position)
        const lx = wx - 0.5, ly = wy - 0.5;
        const ia = Math.floor(lx), ja = Math.floor(ly);
        let ax = lx - ia, ay = ly - ja;
        ax = ax * ax * (3 - 2 * ax);
        ay = ay * ay * (3 - 2 * ay);
        const xa = ia < 0 ? 0 : ia >= mw ? mw - 1 : ia, xb = ia + 1 < 0 ? 0 : ia + 1 >= mw ? mw - 1 : ia + 1;
        const ya = ja < 0 ? 0 : ja >= mh ? mh - 1 : ja, yb = ja + 1 < 0 ? 0 : ja + 1 >= mh ? mh - 1 : ja + 1;
        const t00 = ter[ya * mw + xa], t10 = ter[ya * mw + xb], t01 = ter[yb * mw + xa], t11 = ter[yb * mw + xb];
        let la = t00, lb = t00, lwb = 0, tw = 0;
        if (t00 === t10 && t00 === t01 && t00 === t11) {
          tw = t00 === SAND ? 1 : 0;
        } else {
          wsum.fill(0);
          wsum[t00] += (1 - ax) * (1 - ay);
          wsum[t10] += ax * (1 - ay);
          wsum[t01] += (1 - ax) * ay;
          wsum[t11] += ax * ay;
          let best = -1, second = -1;
          for (let t = 0; t < 8; t++) {
            if (wsum[t] <= 0) continue;
            if (best < 0 || wsum[t] > wsum[best]) { second = best; best = t; } else if (second < 0 || wsum[t] > wsum[second]) second = t;
          }
          la = best;
          if (second >= 0) { lb = second; lwb = wsum[second] / (wsum[best] + wsum[second]); }
          tw = wsum[SAND];
        }
        const Hv = this.height(x, y, wx, wy, tw, out, nBase);
        if (Hv <= 0) continue;
        const q = jj * N + ii;
        Hs[q] = Hv;
        Rs[q] = out[0];
        La[q] = la === WATER ? lb : la;
        Lb[q] = lb === WATER ? la : lb;
        Lw[q] = lwb;
      }
    }
    // ---- shaded colour per own sample (packed ABGR)
    const h = new Float32Array(SUBS * SUBS);
    const c = new Uint32Array(SUBS * SUBS);
    const sT = 1 / SUBS; // sample step in tiles
    const g2 = 1 / (2 * sT);
    let any = false;
    for (let jj = 1; jj <= SUBS; jj++) {
      for (let ii = 1; ii <= SUBS; ii++) {
        const q = jj * N + ii;
        const H = Hs[q];
        if (H <= 0) continue;
        any = true;
        const hl = Hs[q - 1], hr = Hs[q + 1], hu = Hs[q - N], hd = Hs[q + N];
        const dx = (hr - hl) * g2, dy = (hd - hu) * g2;
        const nl = 1 / Math.sqrt(dx * dx + dy * dy + 1);
        const nx = -dx * nl, ny = -dy * nl, nz = nl;
        const lam = nx * LX + ny * LY + nz * LZ;
        // curvature: crests (convex) brighter, gullies (concave) darker
        const lap = (hl + hr + hu + hd - 4 * H) / (sT * sT);
        // dither from the global sample index, so it continues across chunk and tile borders
        const dither = ((I0 + ii) * 7 + (J0 + jj) * 13) & 15;
        const ca = shadeSample(LOOKS[La[q]], H, lam, nz, Rs[q], lap, dither);
        const wb = Lw[q];
        const o = (jj - 1) * SUBS + (ii - 1);
        h[o] = H;
        c[o] = wb > 0.02 ? mixPacked(ca, shadeSample(LOOKS[Lb[q]], H, lam, nz, Rs[q], lap, dither), wb) : ca;
      }
    }
    return { h, c, any };
  }

  /**
   * Render the massif parts whose ground lies in tile rows [ty0, ty0 + rows) and tile columns
   * [tx0, tx0 + cols) into a layer of (cols*T + 2*margin) x (top + rows*T) px: ground row 0 of the chunk is
   * at pixel y = top and chunk column 0 at pixel x = margin (the side margins repeat the neighbours' own
   * pixels, so overlapping chunk canvases agree). Returns null when no mountain is involved.
   */
  renderChunk(tx0: number, ty0: number, cols: number, rows: number, T: number, top: number, margin = 0): MountainLayer | null {
    if (!this.touches(tx0 - 1, ty0 - 1, tx0 + cols, ty0 + rows)) return null;
    const map = this.map;
    const mw = map.width, mh = map.height;
    const M = margin;
    const W = cols * T, GH = rows * T;
    const LW = W + 2 * M, LH = top + GH;
    const EW = LW + 2; // extended columns: one more on each side for the silhouette test
    const wxBase = tx0 * T - M - 1; // world px of extended column 0
    const wy0 = ty0 * T;
    const gyMin = -KN * T, gyMax = (rows + KS) * T; // ground rows (relative to wy0) that can overlap the layer
    const sub = SUBS / T; // lattice units per px
    // coarse lattice window (with one sample of slack on every side for the bilinear interpolation)
    const I0 = Math.floor(wxBase * sub) - 1, I1 = Math.floor((wxBase + EW - 1) * sub) + 2;
    const J0 = Math.floor((wy0 + gyMin) * sub) - 1, J1 = Math.floor((wy0 + gyMax - 1) * sub) + 2;
    const cw = I1 - I0 + 1, ch = J1 - J0 + 1;
    const nl = cw * ch;
    if (!latH || latH.length < nl) { latH = new Float32Array(nl); latC = new Uint32Array(nl); latP = new Float32Array(nl); }
    const Hc = latH.subarray(0, nl), Cc = latC!.subarray(0, nl);
    Hc.fill(0);
    Cc.fill(0);
    let anyH = false;
    const txa = Math.max(0, Math.floor(I0 / SUBS)), txb = Math.min(mw - 1, Math.floor(I1 / SUBS));
    const tya = Math.max(0, Math.floor(J0 / SUBS)), tyb = Math.min(mh - 1, Math.floor(J1 / SUBS));
    for (let ty = tya; ty <= tyb; ty++) {
      for (let tx = txa; tx <= txb; tx++) {
        if (!this.near[ty * mw + tx]) continue;
        const s = this.tileSamples(tx, ty);
        if (!s.any) continue;
        anyH = true;
        const ia = Math.max(I0, tx * SUBS), ib = Math.min(I1, tx * SUBS + SUBS - 1);
        const ja = Math.max(J0, ty * SUBS), jb = Math.min(J1, ty * SUBS + SUBS - 1);
        for (let J = ja; J <= jb; J++) {
          const src = (J - ty * SUBS) * SUBS - tx * SUBS;
          const dst = (J - J0) * cw - I0;
          for (let I = ia; I <= ib; I++) {
            Hc[dst + I] = s.h[src + I];
            Cc[dst + I] = s.c[src + I];
          }
        }
      }
    }
    if (!anyH) return null;
    // per lattice column: first/last row with any height, and the running maximum height from the top
    // (bounds how high anything at or behind a row can rise, so hidden ground can be skipped)
    const colMin = new Int32Array(cw).fill(ch), colMax = new Int32Array(cw).fill(-1);
    const pmax = latP!; // fully written below
    for (let j = 0, q = 0; j < ch; j++) {
      for (let i = 0; i < cw; i++, q++) {
        const h = Hc[q];
        const above = j > 0 ? pmax[q - cw] : 0;
        if (h > 0) {
          if (j < colMin[i]) colMin[i] = j;
          colMax[i] = j;
          pmax[q] = h > above ? h : above;
        } else pmax[q] = above;
      }
    }

    // ---- voxel-span render, front to back per pixel column, into the extended (scratch) buffers
    const n = EW * LH;
    if (!bufPx || bufPx.length < n) {
      bufPx = new Uint32Array(n);
      bufBand = new Uint8Array(n).fill(EMPTY);
      dirtyA = dirtyB = 0;
    } else if (dirtyB > dirtyA) {
      bufPx.fill(0, dirtyA, dirtyB);
      bufBand!.fill(EMPTY, dirtyA, dirtyB);
    }
    const px = bufPx;
    const band = bufBand!;
    const gtab = grainTable();
    const gap = Math.max(4, Math.round(T * 0.16)); // hidden ground run that counts as a crest
    const aoK = 1 / (T * 0.22); // ambient occlusion fades out 0.22 tiles above the ground line
    const own0 = KN, own1 = KN + rows; // band codes of the chunk's own rows: [own0, own1)
    const box = new Int32Array(rows * 4);
    for (let b = 0; b < rows; b++) { box[b * 4] = LW; box[b * 4 + 1] = LH; box[b * 4 + 2] = -1; box[b * 4 + 3] = -1; }
    let bx0 = EW, by0 = LH, bx1 = -1, by1 = -1; // bounding box of own pixels (extended coordinates)
    let minY = LH, maxY = -1; // rows written at all
    for (let ex = 0; ex < EW; ex++) {
      const wxp = wxBase + ex;
      const u = wxp * sub - I0;
      const i0 = Math.floor(u);
      const fx = u - i0;
      const jmin = Math.min(colMin[i0], colMin[i0 + 1]);
      const jmax = Math.max(colMax[i0], colMax[i0 + 1]);
      if (jmax < 0) continue;
      const gyStart = Math.min(gyMax - 1, Math.ceil((J0 + jmax + 1) / sub - wy0) - 1);
      const gyEnd = Math.max(gyMin, Math.floor((J0 + jmin - 1) / sub - wy0));
      let ybuf = top + gyStart + 1;
      let lastGy = 1e9;
      let qr = 0, qg = 0, qb = 0; // base colour of the previous drawn sample of this column
      const wxg = wxp & 63;
      for (let gy = gyStart; gy >= gyEnd; gy--) {
        // flat ground at this row hides nothing behind it, but bounds the span of the next sample
        const ground = top + gy + 1;
        if (ground < ybuf) ybuf = ground;
        const v = (wy0 + gy) * sub - J0;
        const j0 = Math.floor(v);
        const q = j0 * cw + i0;
        // nothing at or behind this row rises above ybuf - 0.5 unless gy < gyVis: skip straight there
        const pa = pmax[q + cw], pb = pmax[q + cw + 1];
        const gyVis = ybuf - 0.5 - top + (pa > pb ? pa : pb) * T;
        if (gy >= gyVis) { gy = Math.ceil(gyVis); continue; }
        const fy = v - j0;
        const h00 = Hc[q], h10 = Hc[q + 1], h01 = Hc[q + cw], h11 = Hc[q + cw + 1];
        if (h00 + h10 + h01 + h11 === 0) continue;
        const a = h00 + (h10 - h00) * fx;
        const H = a + (h01 + (h11 - h01) * fx - a) * fy;
        if (H <= 0.004) continue;
        const ys = Math.round(top + gy - H * T);
        if (ys >= ybuf) continue;
        // bilinear colour of the four coarse samples (missing ones borrow a neighbour)
        let c00 = Cc[q], c10 = Cc[q + 1], c01 = Cc[q + cw], c11 = Cc[q + cw + 1];
        if (!(c00 || c10 || c01 || c11)) continue;
        if (!c00) c00 = c10 || c01 || c11;
        if (!c10) c10 = c00 || c11 || c01;
        if (!c01) c01 = c00 || c11 || c10;
        if (!c11) c11 = c10 || c01 || c00;
        const w00 = (1 - fx) * (1 - fy), w10 = fx * (1 - fy), w01 = (1 - fx) * fy, w11 = fx * fy;
        let r = (c00 & 255) * w00 + (c10 & 255) * w10 + (c01 & 255) * w01 + (c11 & 255) * w11;
        let g = ((c00 >>> 8) & 255) * w00 + ((c10 >>> 8) & 255) * w10 + ((c01 >>> 8) & 255) * w01 + ((c11 >>> 8) & 255) * w11;
        let bl = ((c00 >>> 16) & 255) * w00 + ((c10 >>> 16) & 255) * w10 + ((c01 >>> 16) & 255) * w01 + ((c11 >>> 16) & 255) * w11;
        const y0 = ys < 0 ? 0 : ys;
        const b = Math.floor(gy / T) + KN;
        // crest line: a nearer ridge hid a run of ground, so outline the nearer ridge's top pixel
        if (lastGy - gy > gap && ybuf < LH) {
          const p = ybuf * EW + ex;
          if (band[p] !== EMPTY) px[p] = darken(px[p], 0.55);
        }
        const alpha = H * T < 2.6 ? Math.round(255 * (H * T) / 2.6) : 255;
        const yEnd = ybuf < LH ? ybuf : LH;
        if (y0 < yEnd) {
          // Tall spans (faces turned towards the viewer) are shaded from this sample's colour at the top to
          // the previous sample's colour at the bottom (a continuous slope), or darken a little towards a
          // foot / a nearer crest; the grain is per pixel, so steep faces get texture instead of streaks.
          // the span ends on the ground line (foot of the massif): ambient occlusion by height above it
          const atGround = ybuf === ground;
          const cont = !atGround && lastGy - gy <= gap;
          const dk = atGround ? 0 : -0.1; // a soft contact shade under a nearer crest
          const er = cont ? qr - r : r * dk, eg = cont ? qg - g : g * dk, eb = cont ? qb - bl : bl * dk;
          const inv = 1 / (yEnd - y0);
          const ga = alpha << 24;
          for (let y = y0, p = y0 * EW + ex, t = 0; y < yEnd; y++, p += EW, t += inv) {
            let f = 1 + gtab[((wy0 - top + y) & 63) * 64 + wxg] * 0.08;
            if (atGround) {
              const hp = (ground - y) * aoK;
              if (hp < 1) f *= 0.78 + 0.22 * hp;
            }
            let cr = (r + er * t) * f, cg = (g + eg * t) * f, cb = (bl + eb * t) * f;
            cr = cr > 255 ? 255 : cr; cg = cg > 255 ? 255 : cg; cb = cb > 255 ? 255 : cb;
            px[p] = (ga | ((cb & 255) << 16) | ((cg & 255) << 8) | (cr & 255)) >>> 0;
            band[p] = b;
          }
          if (y0 < minY) minY = y0;
          if (yEnd - 1 > maxY) maxY = yEnd - 1;
          if (b >= own0 && b < own1) {
            if (ex < bx0) bx0 = ex;
            if (ex > bx1) bx1 = ex;
            if (y0 < by0) by0 = y0;
            if (yEnd - 1 > by1) by1 = yEnd - 1;
            const bb = (b - own0) * 4, x = ex - 1;
            if (x < box[bb]) box[bb] = x;
            if (y0 < box[bb + 1]) box[bb + 1] = y0;
            if (x > box[bb + 2]) box[bb + 2] = x;
            if (yEnd - 1 > box[bb + 3]) box[bb + 3] = yEnd - 1;
          }
        }
        ybuf = y0;
        lastGy = gy;
        qr = r; qg = g; qb = bl;
        if (ybuf <= 0) break;
      }
    }
    if (maxY >= 0) { dirtyA = minY * EW; dirtyB = (maxY + 1) * EW; } else dirtyA = dirtyB = 0;
    if (bx1 < 0) return null;
    // own pixels never touch the extra columns; clamp for safety
    bx0 = Math.max(1, bx0);
    bx1 = Math.min(EW - 2, bx1);
    outlineSilhouette(px, band, EW, LH, bx0, Math.max(0, by0 - 1), bx1, by1);
    // own band boxes never include the extra columns either
    for (let b = 0; b < rows; b++) {
      const bb = b * 4;
      if (box[bb + 2] < 0) continue;
      box[bb] = Math.max(0, box[bb]);
      box[bb + 2] = Math.min(LW - 1, box[bb + 2]);
    }
    return { w: EW, h: LH, px, band, b0: own0, xo: 1, box, rows };
  }
}

/** Colour of one coarse sample, packed ABGR. */
function shadeSample(look: Look, H: number, lam: number, nz: number, ridge: number, lap: number, dither: number): number {
  // luminance from the light, a little extra on high ground, crests up / gullies down
  let lum = 0.16 + 0.86 * (lam > 0 ? lam : 0);
  lum += (H - 0.6) * 0.11;
  lum += (ridge - 0.45) * 0.22;
  lum -= Math.max(-6, Math.min(6, lap)) * 0.012;
  lum += ((dither / 15) - 0.5) * 0.03;
  if (lum < 0) lum = 0; else if (lum > 1) lum = 1;
  const ramp = look.ramp;
  const f = lum * (ramp.length - 1);
  const ia = f >= ramp.length - 1 ? ramp.length - 2 : Math.floor(f);
  const m = f - ia;
  const A = ramp[ia], B = ramp[ia + 1];
  let r = A[0] + (B[0] - A[0]) * m, g = A[1] + (B[1] - A[1]) * m, b = A[2] + (B[2] - A[2]) * m;
  if (look.strata) {
    const band = (H * 5.2 + ridge * 0.5) % 1;
    if (band < 0.16) { r *= 0.88; g *= 0.86; b *= 0.86; }
    else if (band < 0.22) { r += (255 - r) * 0.1; g += (236 - g) * 0.1; b += (200 - b) * 0.1; }
  }
  if (look.veg && H < 0.5 && nz > 0.6) {
    const v = (1 - H / 0.5) * (nz - 0.6) / 0.4 * 0.75;
    const vg = look.veg;
    const vl = 0.55 + 0.6 * lum;
    r += (vg[0] * vl - r) * v; g += (vg[1] * vl - g) * v; b += (vg[2] * vl - b) * v;
  }
  if (H > look.snow + (ridge - 0.5) * 0.35 && nz > 0.28) {
    const a = nz > 0.4 ? 1 : (nz - 0.28) / 0.12;
    const sl = lum * 1.25 > 1 ? 1 : lum * 1.25;
    const sr = 132 + (255 - 132) * sl, sg = 152 + (255 - 152) * sl, sb = 192 + (255 - 192) * sl;
    r += (sr - r) * a; g += (sg - g) * a; b += (sb - b) * a;
  }
  if (look.lava) {
    // embers in the gullies of the lower slopes
    const gl = (lap > 0 ? Math.min(1, lap * 0.03) : 0) * (H < 0.9 ? 1 - H / 0.9 : 0) * (1 - ridge);
    if (gl > 0.04) { r += 255 * gl * 0.9; g += 90 * gl * 0.9; b += 16 * gl * 0.9; }
  }
  if (H < 0.12) {
    const k = (1 - H / 0.12) * 0.5;
    r += (look.foot[0] - r) * k; g += (look.foot[1] - g) * k; b += (look.foot[2] - b) * k;
  }
  r = r < 0 ? 0 : r > 255 ? 255 : r;
  g = g < 0 ? 0 : g > 255 ? 255 : g;
  b = b < 0 ? 0 : b > 255 ? 255 : b;
  return ((255 << 24) | ((b | 0) << 16) | ((g | 0) << 8) | (r | 0)) >>> 0;
}

function mixPacked(a: number, b: number, t: number): number {
  const r = (a & 255) + (((b & 255) - (a & 255)) * t);
  const g = ((a >>> 8) & 255) + ((((b >>> 8) & 255) - ((a >>> 8) & 255)) * t);
  const bl = ((a >>> 16) & 255) + ((((b >>> 16) & 255) - ((a >>> 16) & 255)) * t);
  return ((a & 0xff000000) | ((bl | 0) << 16) | ((g | 0) << 8) | (r | 0)) >>> 0;
}

function darken(c: number, f: number): number {
  const r = (c & 255) * f, g = ((c >>> 8) & 255) * f, b = ((c >>> 16) & 255) * f;
  return ((c & 0xff000000) | ((b | 0) << 16) | ((g | 0) << 8) | (r | 0)) >>> 0;
}

/**
 * Darken the pixels on the top, left and right edges of the silhouette (inner outline) plus a softer ring
 * below the top edge, inside the box [x0, x1] x [y0, y1] of a buffer of width W (all bands count: a pixel
 * is on the silhouette only if no massif at all borders it). The box must leave one column on each side.
 */
function outlineSilhouette(px: Uint32Array, band: Uint8Array, W: number, H: number, x0: number, y0: number, x1: number, y1: number): void {
  // one pass: an opaque massif pixel with no massif above, left or right is a silhouette edge (darker on
  // the lit top/left side); the pixel below a top edge gets a softer second ring unless it is an edge
  // itself (its "above" is massif, so only its left/right neighbours can make it one)
  for (let y = y0; y <= y1; y++) {
    let p = y * W + x0;
    for (let x = x0; x <= x1; x++, p++) {
      if (band[p] === EMPTY || px[p] >>> 24 < 200) continue;
      const up = y === 0 || band[p - W] === EMPTY;
      const lf = band[p - 1] === EMPTY;
      const rt = band[p + 1] === EMPTY;
      if (!(up || lf || rt)) continue;
      px[p] = darken(px[p], up || lf ? 0.5 : 0.42);
      const q = p + W;
      if (y + 1 < H && band[q] !== EMPTY) {
        const qEdge = px[q] >>> 24 >= 200 && (band[q - 1] === EMPTY || band[q + 1] === EMPTY);
        if (!qEdge) px[q] = darken(px[q], 0.82);
      }
    }
  }
}

let scratch: { c: HTMLCanvasElement; ctx: Ctx } | null = null;

function scratchCanvas(w: number, h: number): { c: HTMLCanvasElement; ctx: Ctx } {
  if (!scratch || scratch.c.width < w || scratch.c.height < h) {
    const [c, sctx] = makeCanvas(Math.max(w, scratch?.c.width ?? 0), Math.max(h, scratch?.c.height ?? 0));
    scratch = { c, ctx: sctx };
  }
  return scratch;
}

/** Copy the pixels of bands [b0, b1] inside [x0, x1] x [y0, y1] (layer coordinates) to ctx at (dx, dy). */
function blitBands(ctx: Ctx, L: MountainLayer, b0: number, b1: number, x0: number, y0: number, x1: number, y1: number, dx: number, dy: number): void {
  x0 = Math.max(0, x0); y0 = Math.max(0, y0);
  x1 = Math.min(L.w - L.xo - 1, x1); y1 = Math.min(L.h - 1, y1);
  if (x1 < x0 || y1 < y0) return;
  const bw = x1 - x0 + 1, bh = y1 - y0 + 1;
  const s = scratchCanvas(bw, bh);
  let img = blitImg;
  if (!img || img.width !== bw || img.height !== bh) img = blitImg = s.ctx.createImageData(bw, bh);
  else img.data.fill(0);
  const out = new Uint32Array(img.data.buffer);
  const { px, band, w } = L;
  const lo = L.b0 + b0, n = b1 - b0; // own rows b0..b1 have codes lo..lo+n
  let any = false;
  for (let y = 0; y < bh; y++) {
    let p = (y0 + y) * w + x0 + L.xo;
    let o = y * bw;
    for (let x = 0; x < bw; x++, p++, o++) {
      if (((band[p] - lo) >>> 0) <= n) { out[o] = px[p]; any = true; }
    }
  }
  if (!any) return;
  s.ctx.putImageData(img, 0, 0);
  ctx.drawImage(s.c, 0, 0, bw, bh, dx + x0, dy + y0, bw, bh);
}

/** Draw the pixels of one row band of a mountain layer at (dx, dy) on ctx. */
export function drawMountainBand(ctx: Ctx, L: MountainLayer, b: number, dx: number, dy: number): void {
  const x0 = L.box[b * 4], y0 = L.box[b * 4 + 1], x1 = L.box[b * 4 + 2], y1 = L.box[b * 4 + 3];
  if (x1 < x0 || y1 < y0) return;
  blitBands(ctx, L, b, b, x0, y0, x1, y1, dx, dy);
}

/** Bounding box [x0, y0, x1, y1] of the bands [b0, rows) of a layer, or null if they are empty. */
export function layerBox(L: MountainLayer, b0 = 0): [number, number, number, number] | null {
  let x0 = L.w, y0 = L.h, x1 = -1, y1 = -1;
  for (let b = Math.max(0, b0); b < L.rows; b++) {
    if (L.box[b * 4 + 2] < 0) continue;
    x0 = Math.min(x0, L.box[b * 4]); y0 = Math.min(y0, L.box[b * 4 + 1]);
    x1 = Math.max(x1, L.box[b * 4 + 2]); y1 = Math.max(y1, L.box[b * 4 + 3]);
  }
  return x1 < 0 ? null : [x0, y0, x1, y1];
}

/** Draw every own row of a layer at once (one upload, one blit). */
export function drawMountainLayer(ctx: Ctx, L: MountainLayer, dx: number, dy: number): void {
  const bb = layerBox(L);
  if (bb) blitBands(ctx, L, 0, L.rows - 1, bb[0], bb[1], bb[2], bb[3], dx, dy);
}

/**
 * Blend a sprite standing in band (tile row) `row`, drawn at (sx, sy) with size sw x sh (layer
 * coordinates), into the layer pixels of bands <= row that it covers: it stands in front of those.
 * Drawing all sprites first and the layer over them afterwards then gives the same picture as drawing
 * bands and sprites interleaved row by row: a covered pixel takes the sprite's colour by the sprite's
 * alpha and keeps the layer's own alpha. `pixels` returns the sprite's RGBA (packed, not premultiplied)
 * and is only called when the sprite overlaps such pixels.
 */
export function mergeSprite(L: MountainLayer, row: number, sx: number, sy: number, sw: number, sh: number, pixels: () => Uint32Array): void {
  let x0 = L.w, y0 = L.h, x1 = -1, y1 = -1;
  const last = Math.min(row, L.rows - 1);
  for (let b = 0; b <= last; b++) {
    const bb = b * 4;
    if (L.box[bb + 2] < 0) continue;
    if (L.box[bb] < x0) x0 = L.box[bb];
    if (L.box[bb + 1] < y0) y0 = L.box[bb + 1];
    if (L.box[bb + 2] > x1) x1 = L.box[bb + 2];
    if (L.box[bb + 3] > y1) y1 = L.box[bb + 3];
  }
  x0 = Math.max(x0, sx); y0 = Math.max(y0, sy);
  x1 = Math.min(x1, sx + sw - 1); y1 = Math.min(y1, sy + sh - 1);
  if (x1 < x0 || y1 < y0) return;
  const spx = pixels();
  const { px, band, w, b0 } = L;
  for (let y = y0; y <= y1; y++) {
    let p = y * w + x0 + L.xo;
    let q = (y - sy) * sw + (x0 - sx);
    for (let x = x0; x <= x1; x++, p++, q++) {
      if (((band[p] - b0) >>> 0) > row) continue; // nearer row, a neighbour's row, or no massif
      const c = spx[q];
      const a = c >>> 24;
      if (a === 0) continue;
      const m = px[p];
      if (a === 255) { px[p] = (m & 0xff000000) | (c & 0xffffff); continue; }
      const k = a / 255;
      const mr = m & 255, mg = (m >>> 8) & 255, mb = (m >>> 16) & 255;
      const r = mr + ((c & 255) - mr) * k, g = mg + (((c >>> 8) & 255) - mg) * k, b = mb + (((c >>> 16) & 255) - mb) * k;
      px[p] = (m & 0xff000000) | (((b + 0.5) | 0) << 16) | (((g + 0.5) | 0) << 8) | ((r + 0.5) | 0);
    }
  }
}
