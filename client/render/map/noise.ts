// Small, fast noise + hashing helpers for the adventure-map art (agent: map-art).
// Everything here is deterministic so chunks baked at different times always match at their seams.

/** 32-bit integer hash of (x, y, seed). */
export function hash32(x: number, y: number, seed: number): number {
  let h = Math.imul(x | 0, 0x27d4eb2d) ^ Math.imul(y | 0, 0x165667b1) ^ Math.imul(seed | 0, 0x9e3779b1);
  h = Math.imul(h ^ (h >>> 15), 0x85ebca6b);
  h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35);
  return (h ^ (h >>> 16)) >>> 0;
}

/** Hash to [0, 1). */
export function hash01(x: number, y: number, seed: number): number {
  return hash32(x, y, seed) / 4294967296;
}

/** Tiny deterministic PRNG (mulberry32) for sprite generation; cheaper than allocating shared Rng objects. */
export class Prng {
  private s: number;
  constructor(seed: number) {
    this.s = seed >>> 0;
  }
  next(): number {
    this.s = (this.s + 0x6d2b79f5) >>> 0;
    let t = this.s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  range(a: number, b: number): number {
    return a + (b - a) * this.next();
  }
  int(a: number, b: number): number {
    return a + Math.floor(this.next() * (b - a + 1));
  }
  chance(p: number): boolean {
    return this.next() < p;
  }
  pick<T>(arr: readonly T[]): T {
    return arr[Math.floor(this.next() * arr.length)];
  }
}

/**
 * Periodic (tileable) value noise on a square lattice of `period` cells (power of two).
 * Coordinates are in lattice units; the pattern repeats every `period` units in x and y.
 */
export class PNoise {
  private v: Float32Array;
  private mask: number;
  constructor(readonly period: number, seed: number) {
    this.mask = period - 1;
    this.v = new Float32Array(period * period);
    const r = new Prng(seed);
    for (let i = 0; i < this.v.length; i++) this.v[i] = r.next();
  }
  at(x: number, y: number): number {
    const ix = Math.floor(x);
    const iy = Math.floor(y);
    let fx = x - ix;
    let fy = y - iy;
    fx = fx * fx * (3 - 2 * fx);
    fy = fy * fy * (3 - 2 * fy);
    const m = this.mask;
    const p = this.period;
    const x0 = ix & m;
    const y0 = iy & m;
    const x1 = (x0 + 1) & m;
    const y1 = (y0 + 1) & m;
    const a = this.v[y0 * p + x0];
    const b = this.v[y0 * p + x1];
    const c = this.v[y1 * p + x0];
    const d = this.v[y1 * p + x1];
    return a + (b - a) * fx + (c - a) * fy + (a - b - c + d) * fx * fy;
  }
}

/** Fractal sum of periodic noise layers. u, v in [0,1) cover one full period of the base layer. */
export class PFbm {
  private layers: PNoise[] = [];
  constructor(basePeriod: number, octaves: number, seed: number, private gain = 0.5) {
    for (let o = 0; o < octaves; o++) this.layers.push(new PNoise(basePeriod << o, seed * 31 + o * 977));
  }
  /** u, v in texture space [0,1) (wraps). Result roughly in [0,1). */
  at(u: number, v: number): number {
    let amp = 1;
    let sum = 0;
    let norm = 0;
    for (const l of this.layers) {
      sum += l.at(u * l.period, v * l.period) * amp;
      norm += amp;
      amp *= this.gain;
    }
    return sum / norm;
  }
}

export function clamp01(v: number): number {
  return v < 0 ? 0 : v > 1 ? 1 : v;
}

export function smoothstep(a: number, b: number, v: number): number {
  const t = clamp01((v - a) / (b - a));
  return t * t * (3 - 2 * t);
}

export function lerp(a: number, b: number, t: number): number {
  return a + (b - a) * t;
}

/** Parse '#rrggbb' to [r,g,b]. */
export function rgb(hex: string): [number, number, number] {
  const n = parseInt(hex.slice(1), 16);
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
}

/** Piecewise-linear color ramp sampled from stops [[t, '#hex'], ...] (t ascending). */
export function ramp(stops: [number, string][]): (t: number) => [number, number, number] {
  const cols = stops.map(([t, c]) => [t, ...rgb(c)] as [number, number, number, number]);
  return (t: number) => {
    if (t <= cols[0][0]) return [cols[0][1], cols[0][2], cols[0][3]];
    for (let i = 1; i < cols.length; i++) {
      const b = cols[i];
      if (t <= b[0]) {
        const a = cols[i - 1];
        const k = (t - a[0]) / (b[0] - a[0]);
        return [a[1] + (b[1] - a[1]) * k, a[2] + (b[2] - a[2]) * k, a[3] + (b[3] - a[3]) * k];
      }
    }
    const l = cols[cols.length - 1];
    return [l[1], l[2], l[3]];
  };
}
