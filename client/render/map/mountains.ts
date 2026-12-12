// World-space mountain massifs (agent: map-art).
//
// Instead of stamping one sprite per mountain tile (which reads as a pile of cones), every mountain range
// is a single procedural height field defined in world space:
//   * a signed distance field (4 cells per tile) gives the distance from any point to the edge of the
//     range, so long walls get a continuous spine and wide ranges grow taller in the middle;
//   * the sampling position is domain-warped, so the foot of the range wanders organically instead of
//     following tile edges;
//   * a smooth "summit" noise splits ranges into distinct peaks and passes, and a ridged multifractal
//     carves crests and gullies.
// Each chunk renders the ground rows it owns with a front-to-back voxel-span pass in the 3/4 projection
// (screen y = ground y - height). Lighting comes from the top-left; slope, curvature (crests lit, gullies
// dark), snow caps, strata, moss and lava glow are style dependent. Every pixel remembers the tile row
// that produced it, so the terrain baker can interleave the massif with tree sprites row by row and
// keep occlusion correct. The field is deterministic, so chunk seams are invisible.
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
/** Tallest allowed massif, in tiles (the chunk top margin must cover it). */
export const MAX_MOUNTAIN_H = 1.9;
/** Terrace step (tiles) of sandstone ledges. */
const TERRACE = 0.34;
/** Faces stored per peak site. */
const MAX_FACES = 6;

function hashInt(x: number, y: number, seed: number): number {
  return hash32(x, y, seed);
}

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

/** Rendered mountains of one chunk: RGBA pixels plus the tile row (band) that produced each pixel. */
export interface MountainLayer {
  w: number;
  h: number;
  px: Uint32Array;
  /** Row band (0..rows-1) per pixel, 255 = empty. */
  band: Uint8Array;
  /** Per band: x0, y0, x1, y1 (inclusive) of its pixels, x0 > x1 when empty. */
  box: Int32Array;
  rows: number;
}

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
  /** Per tile: index of its first peak site (-1 = none); every mountain tile owns 1-2 sites. */
  private readonly siteOf: Int32Array;
  private readonly siteN: Uint8Array;
  /** Site data: x, y (tiles), summit height (tiles), squared radius, face count. */
  private readonly sx: Float32Array;
  private readonly sy: Float32Array;
  private readonly sh: Float32Array;
  private readonly sr2: Float32Array;
  private readonly sf: Uint8Array;
  /** Face normals scaled by the face slope: MAX_FACES pairs (nx, ny) per site. */
  private readonly fn: Float32Array;
  private readonly ox: number;
  private readonly oy: number;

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
    this.siteOf = new Int32Array(w * h).fill(-1);
    this.siteN = new Uint8Array(w * h);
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
        this.siteOf[ti] = k;
        const r = new Prng(hashInt(tx, ty, seed ^ 0x6d7a));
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
          this.sx[k] = x;
          this.sy[k] = y;
          this.sh[k] = hgt;
          // the pyramid reaches zero within h / (min slope * cos(half the face angle)) of its summit
          const rad = hgt / (kmin * Math.cos(Math.PI / faces) * 0.92);
          this.sr2[k] = rad * rad;
          this.sf[k] = faces;
          k++;
        }
        this.siteN[ti] = count;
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
  height(x: number, y: number, wx: number, wy: number, tw: number, out: Float32Array): number {
    const F = this.sdf(wx, wy);
    if (F <= 0) { out[0] = 0; return 0; }
    const mw = this.map.width, mh = this.map.height;
    const tx = Math.floor(x), ty = Math.floor(y);
    let best = 0;
    const { sx, sy, sh, sr2, sf, fn, siteOf, siteN } = this;
    for (let dy = -2; dy <= 2; dy++) {
      const yy = ty + dy;
      if (yy < 0 || yy >= mh) continue;
      for (let dx = -2; dx <= 2; dx++) {
        const xx = tx + dx;
        if (xx < 0 || xx >= mw) continue;
        const ti = yy * mw + xx;
        const s0 = siteOf[ti];
        if (s0 < 0) continue;
        const s1 = s0 + siteN[ti];
        for (let k = s0; k < s1; k++) {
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
      }
    }
    // crags: ridged noise roughens the facets and marks crests/gullies for shading
    const ox = this.ox, oy = this.oy;
    const nr = this.nRidge;
    // lumpy base mass filling the whole range, so the summits rise out of one massif
    const rl = 1 - Math.abs(2 * nr.at(x * 0.7 + oy + 17.1, y * 0.7 + ox + 3.3) - 1);
    const base = 1.0 * (1 - Math.exp(-F * 2.4)) * (0.6 + 0.55 * rl);
    if (base > best) best = base;
    let r1 = 1 - Math.abs(2 * nr.at(x * 1.6 + ox, y * 1.6 + oy) - 1);
    r1 *= r1;
    let r2 = 1 - Math.abs(2 * nr.at(x * 3.7 + 51.7, y * 3.7 + 13.3) - 1);
    r2 *= r2;
    const ridge = r1 * 0.65 + r2 * 0.35 * (0.4 + 0.6 * r1);
    out[0] = ridge;
    let H = best * (1 + 0.16 * (ridge - 0.5));
    // steep skirt along the outline of the range
    const skirt = F * 3.4;
    if (H > skirt) H = skirt;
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
      const e = H - knee, room = MAX_MOUNTAIN_H - knee;
      H = knee + e / (1 + e / room);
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
   * Render the massif parts whose ground lies in tile rows [ty0, ty0 + rows) and tile columns
   * [tx0, tx0 + cols) into a layer of (cols*T) x (top + rows*T) px; ground row 0 of the chunk is at
   * pixel y = top. Returns null when no mountain is involved.
   */
  renderChunk(tx0: number, ty0: number, cols: number, rows: number, T: number, top: number): MountainLayer | null {
    if (!this.touches(tx0 - 1, ty0 - 1, tx0 + cols, ty0 + rows)) return null;
    const map = this.map;
    const mw = map.width;
    const W = cols * T, GH = rows * T;
    const LH = top + GH;
    const s = Math.max(1, Math.round(T / 24)); // coarse sample step (px)
    const inv = 1 / T;
    // coarse grid: sample (i, j) at chunk px x = (i - 1) * s, ground y = (j - 1) * s
    const cw = Math.ceil(W / s) + 3, ch = Math.ceil(GH / s) + 3;
    const Hc = new Float32Array(cw * ch);
    const Rc = new Float32Array(cw * ch);
    const La = new Uint8Array(cw * ch); // main look (terrain index) per sample
    const Lb = new Uint8Array(cw * ch); // secondary look
    const Lw = new Float32Array(cw * ch); // weight of the secondary look
    const out = new Float32Array(1);
    const wx0 = tx0 * T, wy0 = ty0 * T;
    const mh = map.height;
    const ter = map.terrain;
    const nw = this.nWarp;
    const ox = this.ox, oy = this.oy;
    const wsum = new Float32Array(8);
    let anyH = false;
    for (let j = 0; j < ch; j++) {
      const gy = wy0 + (j - 1) * s;
      const ty = Math.floor(gy * inv);
      if (ty < 0 || ty >= mh) continue;
      const y = gy * inv;
      for (let i = 0; i < cw; i++) {
        const gx = wx0 + (i - 1) * s;
        const tx = Math.floor(gx * inv);
        if (tx < 0 || tx >= mw || !this.near[ty * mw + tx]) continue;
        const x = gx * inv;
        // domain warp so the foot wanders across tile edges
        const wx = x + (nw.at(x * 0.55 + ox, y * 0.55 + oy) - 0.5) * 0.75;
        const wy = y + (nw.at(x * 0.55 + oy + 37.3, y * 0.55 + ox + 11.9) - 0.5) * 0.75;
        // look weights: smooth bilinear weights of the four nearest tile centres (warped position)
        const lx = wx - 0.5, ly = wy - 0.5;
        let ia = Math.floor(lx), ja = Math.floor(ly);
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
        const Hv = this.height(x, y, wx, wy, tw, out);
        if (Hv <= 0) continue;
        const q = j * cw + i;
        Hc[q] = Hv;
        Rc[q] = out[0];
        La[q] = la === WATER ? lb : la;
        Lb[q] = lb === WATER ? la : lb;
        Lw[q] = lwb;
        anyH = true;
      }
    }
    if (!anyH) return null;

    // ---- colour per coarse sample (packed ABGR, alpha from the foot fade)
    const Cc = new Uint32Array(cw * ch);
    const sT = s * inv; // coarse step in tiles
    const g2 = 1 / (2 * sT);
    for (let j = 1; j < ch - 1; j++) {
      for (let i = 1; i < cw - 1; i++) {
        const q = j * cw + i;
        const H = Hc[q];
        if (H <= 0) continue;
        const hl = Hc[q - 1], hr = Hc[q + 1], hu = Hc[q - cw], hd = Hc[q + cw];
        const dx = (hr - hl) * g2, dy = (hd - hu) * g2;
        const nl = 1 / Math.sqrt(dx * dx + dy * dy + 1);
        const nx = -dx * nl, ny = -dy * nl, nz = nl;
        const lam = nx * LX + ny * LY + nz * LZ;
        // curvature: crests (convex) brighter, gullies (concave) darker
        const lap = (hl + hr + hu + hd - 4 * H) / (sT * sT);
        const dither = (i * 7 + j * 13) & 15;
        const ca = shadeSample(LOOKS[La[q]], H, lam, nz, Rc[q], lap, dither);
        const wb = Lw[q];
        Cc[q] = wb > 0.02 ? mixPacked(ca, shadeSample(LOOKS[Lb[q]], H, lam, nz, Rc[q], lap, dither), wb) : ca;
      }
    }

    // ---- voxel-span render, front to back per pixel column
    const px = new Uint32Array(W * LH);
    const band = new Uint8Array(W * LH).fill(255);
    const box = new Int32Array(rows * 4);
    for (let b = 0; b < rows; b++) { box[b * 4] = W; box[b * 4 + 1] = LH; box[b * 4 + 2] = -1; box[b * 4 + 3] = -1; }
    const gtab = grainTable();
    const gap = Math.max(4, Math.round(T * 0.16)); // hidden ground run that counts as a crest
    const invS = 1 / s;
    for (let X = 0; X < W; X++) {
      const fxs = X * invS;
      const i0 = Math.floor(fxs) + 1;
      const fx = fxs - (i0 - 1);
      // rows with any height in the two coarse columns used by this pixel column
      let jmin = ch, jmax = -1;
      for (let j = 0; j < ch; j++) {
        if (Hc[j * cw + i0] > 0 || Hc[j * cw + i0 + 1] > 0) { if (j < jmin) jmin = j; jmax = j; }
      }
      if (jmax < 0) continue;
      const gyStart = Math.min(GH - 1, (jmax - 1) * s + s);
      const gyEnd = Math.max(0, (jmin - 2) * s);
      let ybuf = top + gyStart + 1;
      let lastGy = 1e9;
      const wxg = (wx0 + X) & 63;
      for (let gy = gyStart; gy >= gyEnd; gy--) {
        // flat ground at this row hides nothing behind it, but bounds the span of the next sample
        const ground = top + gy + 1;
        if (ground < ybuf) ybuf = ground;
        const fys = gy * invS;
        const j0 = Math.floor(fys) + 1;
        const fy = fys - (j0 - 1);
        const q = j0 * cw + i0;
        const h00 = Hc[q], h10 = Hc[q + 1], h01 = Hc[q + cw], h11 = Hc[q + cw + 1];
        if (h00 + h10 + h01 + h11 === 0) continue;
        const a = h00 + (h10 - h00) * fx;
        const H = a + (h01 + (h11 - h01) * fx - a) * fy;
        if (H <= 0.004) continue;
        const ys = Math.round(top + gy - H * T);
        if (ys >= ybuf) continue;
        // bilinear colour of the four coarse samples (missing ones borrow a neighbour)
        let c00 = Cc[q], c10 = Cc[q + 1], c01 = Cc[q + cw], c11 = Cc[q + cw + 1];
        const any = c00 || c10 || c01 || c11;
        if (!any) continue;
        if (!c00) c00 = c10 || c01 || c11;
        if (!c10) c10 = c00 || c11 || c01;
        if (!c01) c01 = c00 || c11 || c10;
        if (!c11) c11 = c10 || c01 || c00;
        const w00 = (1 - fx) * (1 - fy), w10 = fx * (1 - fy), w01 = (1 - fx) * fy, w11 = fx * fy;
        let r = (c00 & 255) * w00 + (c10 & 255) * w10 + (c01 & 255) * w01 + (c11 & 255) * w11;
        let g = ((c00 >>> 8) & 255) * w00 + ((c10 >>> 8) & 255) * w10 + ((c01 >>> 8) & 255) * w01 + ((c11 >>> 8) & 255) * w11;
        let bl = ((c00 >>> 16) & 255) * w00 + ((c10 >>> 16) & 255) * w10 + ((c01 >>> 16) & 255) * w01 + ((c11 >>> 16) & 255) * w11;
        const y0 = ys < 0 ? 0 : ys;
        const b = (gy * inv) | 0;
        // crest line: a nearer ridge hid a run of ground, so outline the nearer ridge's top pixel
        if (lastGy - gy > gap) {
          const p = ybuf * W + X;
          if (ybuf < LH && band[p] !== 255) px[p] = darken(px[p], 0.55);
        }
        // per-pixel grain keeps the rock crisp (texture sticks to the ground position)
        const f = 1 + gtab[((wy0 + gy) & 63) * 64 + wxg] * 0.08;
        r *= f; g *= f; bl *= f;
        r = r > 255 ? 255 : r; g = g > 255 ? 255 : g; bl = bl > 255 ? 255 : bl;
        const alpha = H * T < 2.6 ? Math.round(255 * (H * T) / 2.6) : 255;
        const col = ((alpha << 24) | ((bl & 255) << 16) | ((g & 255) << 8) | (r & 255)) >>> 0;
        for (let y = y0; y < ybuf; y++) {
          const p = y * W + X;
          px[p] = col;
          band[p] = b;
        }
        const bb = b * 4;
        if (X < box[bb]) box[bb] = X;
        if (y0 < box[bb + 1]) box[bb + 1] = y0;
        if (X > box[bb + 2]) box[bb + 2] = X;
        if (ybuf - 1 > box[bb + 3]) box[bb + 3] = ybuf - 1;
        ybuf = y0;
        lastGy = gy;
        if (ybuf <= 0) break;
      }
    }
    outlineSilhouette(px, band, W, LH, box, rows);
    return { w: W, h: LH, px, band, box, rows };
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

/** Darken the pixels on the top, left and right edges of the silhouette (inner outline). */
function outlineSilhouette(px: Uint32Array, band: Uint8Array, W: number, H: number, box: Int32Array, rows: number): void {
  let x0 = W, y0 = H, x1 = -1, y1 = -1;
  for (let b = 0; b < rows; b++) {
    if (box[b * 4 + 2] < 0) continue;
    x0 = Math.min(x0, box[b * 4]); y0 = Math.min(y0, box[b * 4 + 1]);
    x1 = Math.max(x1, box[b * 4 + 2]); y1 = Math.max(y1, box[b * 4 + 3]);
  }
  if (x1 < 0) return;
  const edge = new Uint8Array((x1 - x0 + 1) * (y1 - y0 + 1));
  const bw = x1 - x0 + 1;
  for (let y = y0; y <= y1; y++) {
    for (let x = x0; x <= x1; x++) {
      const p = y * W + x;
      if (band[p] === 255 || px[p] >>> 24 < 200) continue;
      const up = y === 0 || band[p - W] === 255;
      const lf = x === 0 || band[p - 1] === 255;
      const rt = x === W - 1 || band[p + 1] === 255;
      if (up || lf || rt) edge[(y - y0) * bw + (x - x0)] = up || lf ? 1 : 2;
    }
  }
  for (let y = y0; y <= y1; y++) {
    for (let x = x0; x <= x1; x++) {
      const e = edge[(y - y0) * bw + (x - x0)];
      if (!e) continue;
      const p = y * W + x;
      px[p] = darken(px[p], e === 1 ? 0.5 : 0.42);
      // second, softer ring below the top edge
      if (y + 1 < H && band[p + W] !== 255 && !edge[(y + 1 - y0) * bw + (x - x0)]) px[p + W] = darken(px[p + W], 0.82);
    }
  }
}

let scratch: { c: HTMLCanvasElement; ctx: Ctx } | null = null;

/** Draw the pixels of one row band of a mountain layer at (dx, dy) on ctx. */
export function drawMountainBand(ctx: Ctx, L: MountainLayer, b: number, dx: number, dy: number): void {
  const x0 = L.box[b * 4], y0 = L.box[b * 4 + 1], x1 = L.box[b * 4 + 2], y1 = L.box[b * 4 + 3];
  if (x1 < x0 || y1 < y0) return;
  const bw = x1 - x0 + 1, bh = y1 - y0 + 1;
  if (!scratch || scratch.c.width < bw || scratch.c.height < bh) {
    const [c, sctx] = makeCanvas(Math.max(bw, scratch?.c.width ?? 0), Math.max(bh, scratch?.c.height ?? 0));
    scratch = { c, ctx: sctx };
  }
  const img = scratch.ctx.createImageData(bw, bh);
  const out = new Uint32Array(img.data.buffer);
  const { px, band, w } = L;
  for (let y = 0; y < bh; y++) {
    let p = (y0 + y) * w + x0;
    let o = y * bw;
    for (let x = 0; x < bw; x++, p++, o++) if (band[p] === b) out[o] = px[p];
  }
  scratch.ctx.putImageData(img, 0, 0);
  ctx.drawImage(scratch.c, 0, 0, bw, bh, dx + x0, dy + y0, bw, bh);
}
