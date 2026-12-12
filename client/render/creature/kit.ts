// Drawing toolkit for the procedural creature painter (agent: battle-art).
// All creature art is painted in a local unit space: 100 units = the creature's full height,
// feet at (0,0), facing +x, y negative upwards. The renderer scales/mirrors this space.
import type { CreatureArt, CreatureDef, CreatureTrait } from '../../../shared/types';
import { mix, rgba, shade } from '../paint';

export type Ctx = CanvasRenderingContext2D;
export interface Pt { x: number; y: number; }
export type Pose = 'idle' | 'move' | 'attack' | 'shoot' | 'cast' | 'hit' | 'dead';

export const TAU = Math.PI * 2;

// ----- math -------------------------------------------------------------------------------

export const clamp = (v: number, a: number, b: number): number => (v < a ? a : v > b ? b : v);
export const lerp = (a: number, b: number, t: number): number => a + (b - a) * t;
export const smooth = (t: number): number => t * t * (3 - 2 * t);
export const frac = (x: number): number => x - Math.floor(x);
export const pt = (x: number, y: number): Pt => ({ x, y });
export const add = (p: Pt, x: number, y: number): Pt => ({ x: p.x + x, y: p.y + y });
export const mid = (a: Pt, b: Pt, t = 0.5): Pt => ({ x: lerp(a.x, b.x, t), y: lerp(a.y, b.y, t) });
/** Point at distance d from p in direction a (canvas radians, 0 = +x, positive = clockwise). */
export const along = (p: Pt, a: number, d: number): Pt => ({ x: p.x + Math.cos(a) * d, y: p.y + Math.sin(a) * d });
export const angleOf = (a: Pt, b: Pt): number => Math.atan2(b.y - a.y, b.x - a.x);
export const dist = (a: Pt, b: Pt): number => Math.hypot(b.x - a.x, b.y - a.y);
/** Rotate (x,y) by angle a around the origin. */
export const rot = (x: number, y: number, a: number): Pt => {
  const c = Math.cos(a), s = Math.sin(a);
  return { x: x * c - y * s, y: x * s + y * c };
};

/** Piecewise keyframe interpolation with smoothstep easing. keys sorted by time. */
export function kf(k: number, keys: readonly (readonly [number, number])[]): number {
  if (k <= keys[0][0]) return keys[0][1];
  for (let i = 1; i < keys.length; i++) {
    const [t1, v1] = keys[i];
    if (k <= t1) {
      const [t0, v0] = keys[i - 1];
      const u = t1 > t0 ? (k - t0) / (t1 - t0) : 1;
      return v0 + (v1 - v0) * smooth(u);
    }
  }
  return keys[keys.length - 1][1];
}

/** Deterministic hash -> [0,1). */
export function hash01(n: number): number {
  let x = Math.imul((n | 0) ^ 0x9e3779b9, 0x85ebca6b);
  x ^= x >>> 13;
  x = Math.imul(x, 0xc2b2ae35);
  x ^= x >>> 16;
  return (x >>> 0) / 4294967296;
}

/** Two-bone IK. Returns the middle joint (elbow/knee) and the reachable end point.
 *  `pole` picks which side the joint bends toward. */
export function ik2(s: Pt, t: Pt, a: number, b: number, pole: Pt): { m: Pt; e: Pt } {
  let dx = t.x - s.x, dy = t.y - s.y;
  let d = Math.hypot(dx, dy) || 0.0001;
  const maxD = a + b - 0.01, minD = Math.abs(a - b) + 0.01;
  if (d > maxD || d < minD) {
    const nd = clamp(d, minD, maxD);
    dx = (dx / d) * nd;
    dy = (dy / d) * nd;
    d = nd;
  }
  const ux = dx / d, uy = dy / d;
  const al = (a * a - b * b + d * d) / (2 * d);
  const h = Math.sqrt(Math.max(0, a * a - al * al));
  let nx = -uy, ny = ux;
  if (nx * pole.x + ny * pole.y < 0) { nx = -nx; ny = -ny; }
  return { m: { x: s.x + ux * al + nx * h, y: s.y + uy * al + ny * h }, e: { x: s.x + dx, y: s.y + dy } };
}

// ----- paint context ------------------------------------------------------------------------

export interface PoseState {
  pose: Pose;
  /** One-shot progress 0..1 (attack/shoot/cast/hit/dead). */
  k: number;
  /** Loop phase 0..1 (idle/move). */
  cyc: number;
  /** Time in seconds for flicker effects (loops consistently with the frame set). */
  t: number;
  /** Length of the current animation loop in seconds (0 = one-shot). */
  loop: number;
}

export interface P {
  ctx: Ctx;
  def: CreatureDef;
  art: CreatureArt;
  traits: ReadonlySet<CreatureTrait>;
  st: PoseState;
  /** Base outline width in local units (about 1 device pixel). */
  lw: number;
  /** Light direction in local x: -1 = light from local back (facing right), +1 when mirrored. */
  lx: number;
  /** 0 = tiny (skip fine details), 1 = normal, 2 = large. */
  detail: number;
  /** Local units -> device pixels. */
  k: number;
  /** Effects drawn behind the lit body (halos). */
  back: (() => void)[];
  /** Effects drawn over the lit body (glows, flames, sparks). */
  front: (() => void)[];
}

export const has = (P: P, t: CreatureTrait): boolean => P.traits.has(t);

/** Loop-safe oscillator: sine whose frequency is rounded to whole cycles per animation loop,
 *  so looping frame sets (idle/move) never jump at the seam. */
export function osc(P: P, hz: number, phase = 0): number {
  const loop = P.st.loop;
  const f = loop > 0 ? Math.max(1, Math.round(hz * loop)) / loop : hz;
  return Math.sin(TAU * f * P.st.t + phase);
}

// ----- colors -------------------------------------------------------------------------------

/** Colored outline: a darker, slightly warmer shade of the fill (never pure black). */
export function ol(c: string): string {
  return mix(shade(c, -0.58), '#2a1408', 0.18);
}

export { mix, rgba, shade };

// ----- gradients ----------------------------------------------------------------------------

/** Linear gradient along the light axis through (cx,cy) with half-extent r: lit side -> dark side. */
export function litGrad(P: P, cx: number, cy: number, r: number, base: string, hi = 0.3, lo = -0.32): CanvasGradient {
  const lx = P.lx * 0.55, ly = -0.85;
  const g = P.ctx.createLinearGradient(cx + lx * r, cy + ly * r, cx - lx * r, cy - ly * r);
  g.addColorStop(0, shade(base, hi));
  g.addColorStop(0.5, base);
  g.addColorStop(1, shade(base, lo));
  return g;
}

/** Vertical gradient from y0 (lit) to y1 (dark). */
export function vGrad(P: P, y0: number, y1: number, base: string, hi = 0.25, lo = -0.3): CanvasGradient {
  const g = P.ctx.createLinearGradient(0, y0, 0, y1);
  g.addColorStop(0, shade(base, hi));
  g.addColorStop(0.55, base);
  g.addColorStop(1, shade(base, lo));
  return g;
}

/** Radial gradient with the highlight shifted toward the light. */
export function radLit(P: P, cx: number, cy: number, r: number, base: string, hi = 0.35, lo = -0.35): CanvasGradient {
  const hx = cx + P.lx * r * 0.38, hy = cy - r * 0.42;
  const g = P.ctx.createRadialGradient(hx, hy, r * 0.05, cx, cy, r * 1.12);
  g.addColorStop(0, shade(base, hi));
  g.addColorStop(0.45, base);
  g.addColorStop(1, shade(base, lo));
  return g;
}

// ----- path helpers -------------------------------------------------------------------------

/** Smooth path through points (Catmull-Rom converted to cubic Beziers). */
export function smoothPath(ctx: Ctx, pts: readonly Pt[], closed = true, tension = 1): void {
  const n = pts.length;
  if (n < 2) return;
  ctx.moveTo(pts[0].x, pts[0].y);
  const get = (i: number): Pt => (closed ? pts[(i + n) % n] : pts[clamp(i, 0, n - 1)]);
  const last = closed ? n : n - 1;
  for (let i = 0; i < last; i++) {
    const p0 = get(i - 1), p1 = get(i), p2 = get(i + 1), p3 = get(i + 2);
    const t = tension / 6;
    ctx.bezierCurveTo(p1.x + (p2.x - p0.x) * t, p1.y + (p2.y - p0.y) * t, p2.x - (p3.x - p1.x) * t, p2.y - (p3.y - p1.y) * t, p2.x, p2.y);
  }
  if (closed) ctx.closePath();
}

export function poly(ctx: Ctx, pts: readonly Pt[], closed = true): void {
  ctx.moveTo(pts[0].x, pts[0].y);
  for (let i = 1; i < pts.length; i++) ctx.lineTo(pts[i].x, pts[i].y);
  if (closed) ctx.closePath();
}

/** Stroke the current path with a colored outline (width in multiples of P.lw). */
export function stroke(P: P, color: string, w = 1): void {
  const ctx = P.ctx;
  ctx.strokeStyle = color;
  ctx.lineWidth = P.lw * w;
  ctx.lineJoin = 'round';
  ctx.lineCap = 'round';
  ctx.stroke();
}

/** Fill the current path with `fill` and outline it with the colored outline of `base`. */
export function fillOl(P: P, base: string, fill: string | CanvasGradient, w = 1): void {
  P.ctx.fillStyle = fill;
  P.ctx.fill();
  if (w > 0) stroke(P, ol(base), w);
}

/** Closed smooth shape filled with a lit gradient and outlined. Center/extent estimated from points. */
export function blobShape(P: P, pts: readonly Pt[], base: string, opts: { hi?: number; lo?: number; w?: number; tension?: number; radial?: boolean } = {}): void {
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const p of pts) { x0 = Math.min(x0, p.x); y0 = Math.min(y0, p.y); x1 = Math.max(x1, p.x); y1 = Math.max(y1, p.y); }
  const cx = (x0 + x1) / 2, cy = (y0 + y1) / 2, r = Math.max(x1 - x0, y1 - y0) / 2;
  P.ctx.beginPath();
  smoothPath(P.ctx, pts, true, opts.tension ?? 1);
  const g = opts.radial ? radLit(P, cx, cy, r, base, opts.hi ?? 0.32, opts.lo ?? -0.34) : litGrad(P, cx, cy, r, base, opts.hi ?? 0.28, opts.lo ?? -0.3);
  fillOl(P, base, g, opts.w ?? 1);
}

/** Polygon shape (sharp corners) filled with a lit gradient and outlined. */
export function polyShape(P: P, pts: readonly Pt[], base: string, opts: { hi?: number; lo?: number; w?: number } = {}): void {
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const p of pts) { x0 = Math.min(x0, p.x); y0 = Math.min(y0, p.y); x1 = Math.max(x1, p.x); y1 = Math.max(y1, p.y); }
  P.ctx.beginPath();
  poly(P.ctx, pts);
  fillOl(P, base, litGrad(P, (x0 + x1) / 2, (y0 + y1) / 2, Math.max(x1 - x0, y1 - y0) / 2, base, opts.hi ?? 0.28, opts.lo ?? -0.3), opts.w ?? 1);
}

/** Shaded ellipse. */
export function ell(P: P, cx: number, cy: number, rx: number, ry: number, base: string, rotA = 0, opts: { hi?: number; lo?: number; w?: number } = {}): void {
  const ctx = P.ctx;
  ctx.beginPath();
  ctx.ellipse(cx, cy, Math.max(0.01, rx), Math.max(0.01, ry), rotA, 0, TAU);
  fillOl(P, base, radLit(P, cx, cy, Math.max(rx, ry), base, opts.hi ?? 0.34, opts.lo ?? -0.34), opts.w ?? 1);
}

/** Tapered capsule from a (width wa) to b (width wb), shaded across its axis like a cylinder. */
export function limb(P: P, a: Pt, b: Pt, wa: number, wb: number, base: string, opts: { hi?: number; lo?: number; w?: number } = {}): void {
  const ctx = P.ctx;
  const ang = Math.atan2(b.y - a.y, b.x - a.x);
  ctx.beginPath();
  ctx.arc(a.x, a.y, wa / 2, ang + Math.PI / 2, ang + Math.PI * 1.5);
  ctx.arc(b.x, b.y, wb / 2, ang - Math.PI / 2, ang + Math.PI / 2);
  ctx.closePath();
  // perpendicular pointing toward the light
  let nx = -Math.sin(ang), ny = Math.cos(ang);
  if (nx * P.lx * 0.6 + ny * -1 < 0) { nx = -nx; ny = -ny; }
  const w = Math.max(wa, wb) / 2;
  const m = mid(a, b);
  const g = ctx.createLinearGradient(m.x + nx * w, m.y + ny * w, m.x - nx * w, m.y - ny * w);
  g.addColorStop(0, shade(base, opts.hi ?? 0.32));
  g.addColorStop(0.42, base);
  g.addColorStop(1, shade(base, opts.lo ?? -0.36));
  fillOl(P, base, g, opts.w ?? 1);
}

/** Ribbon of varying width along a smooth centerline (tails, necks, tendrils, vines). */
export function ribbon(P: P, pts: readonly Pt[], width: (u: number) => number, base: string | CanvasGradient, outline: string | null, opts: { w?: number } = {}): void {
  const ctx = P.ctx;
  const n = pts.length;
  if (n < 2) return;
  const left: Pt[] = [], right: Pt[] = [];
  for (let i = 0; i < n; i++) {
    const a = pts[Math.max(0, i - 1)], b = pts[Math.min(n - 1, i + 1)];
    const ang = Math.atan2(b.y - a.y, b.x - a.x);
    const hw = width(i / (n - 1)) / 2;
    left.push({ x: pts[i].x - Math.sin(ang) * hw, y: pts[i].y + Math.cos(ang) * hw });
    right.push({ x: pts[i].x + Math.sin(ang) * hw, y: pts[i].y - Math.cos(ang) * hw });
  }
  const outlinePts = left.concat(right.reverse());
  ctx.beginPath();
  smoothPath(ctx, outlinePts, true, 0.9);
  ctx.fillStyle = base;
  ctx.fill();
  if (outline) stroke(P, outline, opts.w ?? 1);
}

/** Sample a smooth open curve (Catmull-Rom) into `count` points. */
export function sampleCurve(ctrl: readonly Pt[], count: number): Pt[] {
  const out: Pt[] = [];
  const n = ctrl.length;
  const get = (i: number) => ctrl[clamp(i, 0, n - 1)];
  for (let s = 0; s < count; s++) {
    const u = (s / (count - 1)) * (n - 1);
    const i = Math.min(n - 2, Math.floor(u));
    const t = u - i;
    const p0 = get(i - 1), p1 = get(i), p2 = get(i + 1), p3 = get(i + 2);
    const t2 = t * t, t3 = t2 * t;
    out.push({
      x: 0.5 * (2 * p1.x + (-p0.x + p2.x) * t + (2 * p0.x - 5 * p1.x + 4 * p2.x - p3.x) * t2 + (-p0.x + 3 * p1.x - 3 * p2.x + p3.x) * t3),
      y: 0.5 * (2 * p1.y + (-p0.y + p2.y) * t + (2 * p0.y - 5 * p1.y + 4 * p2.y - p3.y) * t2 + (-p0.y + 3 * p1.y - 3 * p2.y + p3.y) * t3),
    });
  }
  return out;
}

// ----- effects ------------------------------------------------------------------------------

/** Soft additive glow. */
export function glow(P: P, x: number, y: number, r: number, color: string, a = 0.6, additive = true): void {
  const ctx = P.ctx;
  const g = ctx.createRadialGradient(x, y, 0, x, y, r);
  g.addColorStop(0, rgba(color, a));
  g.addColorStop(0.35, rgba(color, a * 0.45));
  g.addColorStop(1, rgba(color, 0));
  ctx.save();
  if (additive) ctx.globalCompositeOperation = 'lighter';
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(x, y, r, 0, TAU);
  ctx.fill();
  ctx.restore();
}

/** One flame tongue rising from (x,y): height h, base width w. Flicker follows P.st (loop-safe). */
export function flameTongue(P: P, x: number, y: number, h: number, w: number, seed: number, outer: string, inner: string, core = '#fff6c8', lean = 0): void {
  flamePass(P, x, y, h, w, seed, outer, inner, core, lean, 0);
  flamePass(P, x, y, h, w, seed, outer, inner, core, lean, 1);
}

/**
 * One rendering pass of a flame tongue: pass 0 = smoky red rim + soft outer body (normal blending),
 * pass 1 = additive inner + core. Clusters draw every pass 0 before any pass 1 so tongues merge.
 * Tongues are asymmetric licks with a secondary fork on one side, so rows of fire read as a
 * ragged blaze instead of a string of identical teardrops.
 */
function flamePass(P: P, x: number, y: number, h: number, w: number, seed: number, outer: string, inner: string, core: string, lean: number, pass: 0 | 1): void {
  const ctx = P.ctx;
  const f1 = osc(P, 2.1, seed * 7.3), f2 = osc(P, 3.2, seed * 3.1), f3 = osc(P, 1.7, seed * 11.9), f4 = osc(P, 2.6, seed * 5.3);
  const hh = h * (0.8 + 0.2 * f1) * (0.85 + 0.3 * hash01(seed * 17.3 + 1));
  const sway = (f2 * 0.3 + lean) * w;
  const wob = f3 * 0.2 * w;
  const side = hash01(seed * 13.7 + 2) < 0.5 ? -1 : 1;
  const forkK = hash01(seed * 5.1 + 3);
  const shape = (scale: number, c0: string, c1: string, alpha: number, fork: boolean, tipA: number) => {
    const ww = w * scale, hgt = hh * (0.5 + 0.5 * scale);
    const cx = (u: number) => x + sway * Math.pow(u, 1.3) * (0.6 + 0.6 * scale) + wob * Math.sin(u * Math.PI);
    const us = [0.06, 0.24, 0.44, 0.66, 0.84];
    const prof = [0.84, 1.0, 0.8, 0.5, 0.24];
    const edge = (sd: number): Pt[] => {
      const out: Pt[] = [];
      for (let i = 0; i < us.length; i++) {
        const u = us[i];
        const ripple = 1 + 0.14 * Math.sin(u * 11 + seed * 2.3 + sd * 1.7 + f4 * 0.8);
        out.push({ x: cx(u) + sd * ww * 0.5 * prof[i] * ripple, y: y - hgt * u });
      }
      if (fork && sd === side) {
        const ft = { x: cx(0.62) + sd * ww * (0.46 + 0.12 * f4), y: y - hgt * (0.58 + 0.2 * forkK) };
        const notch = { x: cx(0.56) + sd * ww * 0.14, y: y - hgt * 0.54 };
        out.splice(3, 1, ft, ft, notch);
      }
      return out;
    };
    const tip = { x: cx(1), y: y - hgt };
    const R = edge(1), L = edge(-1);
    const pts: Pt[] = [{ x: x + sway * 0.04, y: y + ww * 0.14 }, { x: x + ww * 0.3, y: y + ww * 0.08 }, ...R, tip, tip, ...L.reverse(), { x: x - ww * 0.3, y: y + ww * 0.08 }];
    const n = pts.length;
    ctx.beginPath();
    const m0 = mid(pts[n - 1], pts[0]);
    ctx.moveTo(m0.x, m0.y);
    for (let i = 0; i < n; i++) {
      const a = pts[i], b = pts[(i + 1) % n];
      ctx.quadraticCurveTo(a.x, a.y, (a.x + b.x) / 2, (a.y + b.y) / 2);
    }
    ctx.closePath();
    const g = ctx.createLinearGradient(x, y + ww * 0.14, tip.x, tip.y);
    g.addColorStop(0, rgba(c0, alpha * 0.5));
    g.addColorStop(0.14, rgba(c0, alpha));
    g.addColorStop(0.5, rgba(c1, alpha));
    g.addColorStop(1, rgba(c1, alpha * tipA));
    ctx.fillStyle = g;
    ctx.fill();
  };
  ctx.save();
  if (pass === 0) {
    const ember = mix(outer, '#4a0800', 0.45);
    shape(1.14, ember, ember, 0.42, true, 0.15);
    shape(1, inner, outer, 0.94, true, 0.3);
  } else {
    ctx.globalCompositeOperation = 'lighter';
    shape(0.62, core, inner, 0.5, true, 0.1);
    shape(0.3, '#ffffff', core, 0.36, false, 0.05);
  }
  ctx.restore();
}

export interface FlameSpec { x: number; y: number; h: number; w: number; seed: number; lean?: number; }

/** Several flame tongues drawn as one fire (all soft bodies first, then all hot cores). */
export function flameRow(P: P, list: readonly FlameSpec[], outer: string, inner: string, core = '#fff6c8'): void {
  for (const pass of [0, 1] as const) for (const f of list) flamePass(P, f.x, f.y, f.h, f.w, f.seed, outer, inner, core, f.lean ?? 0, pass);
}

/** Small cluster of flames along a short segment; tongues fan outward slightly and merge. */
export function flameCluster(P: P, x: number, y: number, h: number, w: number, n: number, seed: number, outer: string, inner: string, core = '#fff6c8'): void {
  for (let pass = 0 as 0 | 1; pass < 2; pass++) {
    for (let i = 0; i < n; i++) {
      const u = n === 1 ? 0.5 : i / (n - 1);
      const off = (u - 0.5) * w;
      const hs = 0.62 + 0.38 * Math.sin(seed * 3.7 + i * 2.3) ** 2 + (i === Math.floor(n / 2) ? 0.25 : 0);
      flamePass(P, x + off, y, h * hs, (w / Math.max(1, n * 0.55)) * 1.1, seed + i * 1.37, outer, inner, core, (u - 0.5) * 0.5, pass as 0 | 1);
    }
  }
}

/**
 * A continuous ragged blaze rising from a base polyline (burning hems, manes, tails). Painted as
 * stacked silhouettes (smoky rim, outer, inner, core) that share their lick positions, so the
 * hot colors sit at the base and the licks fade to red at the tips whatever the band direction.
 * `lean` tilts the licks (negative = toward local -x); flicker is loop-safe.
 */
export function fireBand(P: P, base: readonly Pt[], h: number, seed: number, outer: string, inner: string, core = '#fff6c8', lean = 0, licks = 0): void {
  const ctx = P.ctx;
  if (base.length < 2) return;
  // resample the base by arc length
  const segL: number[] = [];
  let total = 0;
  for (let i = 1; i < base.length; i++) { const d = Math.hypot(base[i].x - base[i - 1].x, base[i].y - base[i - 1].y); segL.push(d); total += d; }
  const nL = licks > 0 ? licks : Math.max(2, Math.round(total / Math.max(3, h * 0.42)));
  const N = nL * 2 + 1;
  const at = (dist: number): Pt => {
    let k = 0;
    while (k < segL.length - 1 && dist > segL[k]) { dist -= segL[k]; k++; }
    const t = segL[k] > 0 ? Math.min(1, dist / segL[k]) : 0;
    return { x: base[k].x + (base[k + 1].x - base[k].x) * t, y: base[k].y + (base[k + 1].y - base[k].y) * t };
  };
  const B: Pt[] = [];
  for (let i = 0; i < N; i++) B.push(at((i / (N - 1)) * total));
  // per-sample lick heights and sway (tips at even indices, notches at odd)
  const H: number[] = [], S: number[] = [];
  for (let i = 0; i < N; i++) {
    const u = i / (N - 1);
    const env = Math.pow(Math.sin(Math.PI * (0.08 + 0.84 * u)), 0.6);
    const r = hash01(seed * 7.7 + i * 3.1);
    const fl = osc(P, 2.2 + r * 1.3, seed + i * 1.9);
    H.push(i % 2 === 0 ? h * env * (0.62 + 0.38 * r) * (0.86 + 0.14 * fl) : h * env * (0.16 + 0.14 * r));
    S.push(lean + 0.16 * osc(P, 1.6, seed * 0.7 + i * 0.9));
  }
  const layer = (k: number, color: string, alpha: number, phase: number, raise: number, ragged: boolean) => {
    const top: Pt[] = [];
    for (let i = 0; i < N; i++) {
      const hh = H[i] * k * (i % 2 === 0 ? 1 : 0.8 + 0.4 * k);
      const a = S[i] + phase * 0.08 * osc(P, 2.4, i + phase);
      const p = { x: B[i].x + Math.sin(a) * hh, y: B[i].y - Math.cos(a) * hh };
      top.push(p);
      if (i % 2 === 0) top.push(p); // duplicated vertex keeps the lick tip sharp
    }
    const pts: Pt[] = [...top];
    for (let i = N - 1; i >= 0; i--) {
      // inner layers start above the base, so the band's lower edge stays red, not white
      const d = ragged ? h * (i % 2 === 0 ? 0.04 : 0.16 + 0.08 * Math.sin(i * 1.3 + seed)) : -raise * h;
      pts.push({ x: B[i].x - Math.sin(S[i]) * Math.min(0, d), y: B[i].y + d });
    }
    const n = pts.length;
    ctx.beginPath();
    const m0 = mid(pts[n - 1], pts[0]);
    ctx.moveTo(m0.x, m0.y);
    for (let i = 0; i < n; i++) {
      const p0 = pts[i], p1 = pts[(i + 1) % n];
      ctx.quadraticCurveTo(p0.x, p0.y, (p0.x + p1.x) / 2, (p0.y + p1.y) / 2);
    }
    ctx.closePath();
    ctx.fillStyle = rgba(color, alpha);
    ctx.fill();
  };
  ctx.save();
  layer(1.12, mix(outer, '#3a0600', 0.5), 0.45, 0, 0, true);
  layer(0.96, outer, 0.88, 1, 0, true);
  layer(0.6, mix(inner, outer, 0.25), 0.7, 2, 0.1, false);
  // luminous hot tongues along the licks, then a soft glow over the band
  const spacing = total / Math.max(1, nL);
  for (let pass = 1 as 0 | 1; pass <= 1; pass++) {
    for (let i = 0; i < N; i += 2) {
      const hh = H[i] * 0.78;
      const wv = Math.min(spacing * 1.25, hh * 0.7);
      flamePass(P, B[i].x, B[i].y - h * 0.04, hh, wv, seed + i * 1.37, outer, inner, core, (Math.sin(S[i]) * hh) / (1.3 * Math.max(0.5, wv)), pass);
    }
  }
  ctx.globalCompositeOperation = 'lighter';
  for (let i = 1; i < N; i += 4) {
    const g = ctx.createRadialGradient(B[i].x, B[i].y - h * 0.3, 0, B[i].x, B[i].y - h * 0.3, h * 0.9);
    g.addColorStop(0, rgba(inner, 0.22));
    g.addColorStop(1, rgba(inner, 0));
    ctx.fillStyle = g;
    ctx.fillRect(B[i].x - h, B[i].y - h * 1.2, h * 2, h * 1.8);
  }
  ctx.restore();
}

/** Long bone a -> b as one outlined shape: slim shaft between knobbly two-lobed ends. */
export function boneLimb(P: P, a: Pt, b: Pt, w: number, color: string): void {
  const ctx = P.ctx;
  const ang = Math.atan2(b.y - a.y, b.x - a.x);
  const n = ang + Math.PI / 2;
  const m = mid(a, b);
  const cap = (p: Pt, q: Pt, wp: number, wq: number) => {
    ctx.moveTo(p.x + Math.cos(ang + Math.PI / 2) * wp / 2, p.y + Math.sin(ang + Math.PI / 2) * wp / 2);
    ctx.arc(p.x, p.y, wp / 2, ang + Math.PI / 2, ang + Math.PI * 1.5);
    ctx.arc(q.x, q.y, wq / 2, ang - Math.PI / 2, ang + Math.PI / 2);
    ctx.closePath();
  };
  const build = (g: number) => {
    cap(a, m, w * 0.62 + g * 2, w * 0.44 + g * 2);
    cap(m, b, w * 0.44 + g * 2, w * 0.6 + g * 2);
    for (const [p, dir] of [[a, 1], [b, -1]] as const) {
      const c = along(p, ang, dir * w * 0.1);
      for (const sd of [-1, 1]) {
        const q = along(c, n, sd * w * 0.24);
        const r = w * 0.36 + g;
        ctx.moveTo(q.x + r, q.y);
        ctx.arc(q.x, q.y, r, 0, TAU);
      }
    }
  };
  ctx.beginPath(); build(P.lw * 0.8);
  ctx.fillStyle = ol(color); ctx.fill();
  let nx = -Math.sin(ang), ny = Math.cos(ang);
  if (nx * P.lx * 0.6 + ny * -1 < 0) { nx = -nx; ny = -ny; }
  const g = ctx.createLinearGradient(m.x + nx * w * 0.6, m.y + ny * w * 0.6, m.x - nx * w * 0.6, m.y - ny * w * 0.6);
  g.addColorStop(0, shade(color, 0.32)); g.addColorStop(0.45, color); g.addColorStop(1, shade(color, -0.4));
  ctx.beginPath(); build(0);
  ctx.fillStyle = g; ctx.fill();
}

/** Adds a tapered capsule (a -> b) to the current path (clockwise, so several union cleanly). */
export function capsulePath(ctx: Ctx, a: Pt, b: Pt, wa: number, wb: number): void {
  const ang = Math.atan2(b.y - a.y, b.x - a.x);
  ctx.moveTo(a.x + Math.cos(ang + Math.PI / 2) * wa / 2, a.y + Math.sin(ang + Math.PI / 2) * wa / 2);
  ctx.arc(a.x, a.y, wa / 2, ang + Math.PI / 2, ang + Math.PI * 1.5);
  ctx.arc(b.x, b.y, wb / 2, ang - Math.PI / 2, ang + Math.PI / 2);
  ctx.closePath();
}

/** Column of vertebrae along a curve: one outlined shape with joint notches and optional spinous processes. */
export function vertebrae(P: P, pts: readonly Pt[], w0: number, w1: number, color: string, spines: boolean): void {
  const ctx = P.ctx;
  const n = pts.length;
  if (n < 2) return;
  const wAt = (i: number) => w0 + (w1 - w0) * (i / (n - 1));
  const build = (g: number) => {
    for (let i = 0; i < n - 1; i++) capsulePath(ctx, pts[i], pts[i + 1], wAt(i) * 0.86 + g * 2, wAt(i + 1) * 0.86 + g * 2);
    for (let i = 0; i < n; i++) { const r = wAt(i) * 0.56 + g; ctx.moveTo(pts[i].x + r, pts[i].y); ctx.arc(pts[i].x, pts[i].y, r, 0, TAU); }
    if (spines) for (let i = 0; i < n - 1; i++) {
      const a = pts[i], b = pts[i + 1];
      const ang = Math.atan2(b.y - a.y, b.x - a.x);
      const up = ang - Math.PI / 2;
      const m = mid(a, b);
      const w = wAt(i);
      const b0 = along(along(m, ang, -w * 0.45 - g), up, w * 0.3), b1 = along(along(m, ang, w * 0.25 + g), up, w * 0.3);
      const tip = along(along(m, ang, -w * 0.55), up, w * 1.15 + g * 1.5);
      ctx.moveTo(b0.x, b0.y); ctx.lineTo(tip.x, tip.y); ctx.lineTo(b1.x, b1.y); ctx.closePath();
    }
  };
  ctx.beginPath(); build(P.lw * 0.75);
  ctx.fillStyle = ol(color); ctx.fill();
  let y0 = Infinity, y1 = -Infinity;
  for (const p of pts) { y0 = Math.min(y0, p.y); y1 = Math.max(y1, p.y); }
  const g = ctx.createLinearGradient(0, y0 - w0, 0, y1 + w0);
  g.addColorStop(0, shade(color, 0.28)); g.addColorStop(0.5, color); g.addColorStop(1, shade(color, -0.35));
  ctx.beginPath(); build(0);
  ctx.fillStyle = g; ctx.fill();
  if (P.detail > 0) {
    ctx.strokeStyle = rgba(ol(color), 0.75);
    ctx.lineWidth = P.lw * 0.6;
    ctx.beginPath();
    for (let i = 0; i < n - 1; i++) {
      const a = pts[i], b = pts[i + 1];
      const ang = Math.atan2(b.y - a.y, b.x - a.x) + Math.PI / 2;
      const m = mid(a, b), w = wAt(i) * 0.42;
      ctx.moveTo(m.x + Math.cos(ang) * w, m.y + Math.sin(ang) * w);
      ctx.lineTo(m.x - Math.cos(ang) * w, m.y - Math.sin(ang) * w);
    }
    ctx.stroke();
  }
}

/** Faceted ice/crystal shard pointing in direction a from base point. */
export function crystalShard(P: P, base: Pt, a: number, len: number, wid: number, color: string): void {
  const tip = along(base, a, len);
  const l = along(base, a - Math.PI / 2, wid / 2), r = along(base, a + Math.PI / 2, wid / 2);
  const m = along(base, a, len * 0.45);
  const ml = along(m, a - Math.PI / 2, wid * 0.55), mr = along(m, a + Math.PI / 2, wid * 0.55);
  const ctx = P.ctx;
  // dark facet
  ctx.beginPath(); poly(ctx, [l, ml, tip, m]);
  ctx.fillStyle = shade(color, P.lx < 0 ? 0.35 : -0.25); ctx.fill();
  ctx.beginPath(); poly(ctx, [m, tip, mr, r]);
  ctx.fillStyle = shade(color, P.lx < 0 ? -0.25 : 0.35); ctx.fill();
  ctx.beginPath(); poly(ctx, [l, ml, tip, mr, r]);
  stroke(P, shade(color, -0.45), 0.9);
  // glint
  ctx.beginPath(); ctx.moveTo(m.x, m.y); ctx.lineTo(mid(m, tip, 0.7).x, mid(m, tip, 0.7).y);
  stroke(P, rgba('#ffffff', 0.85), 0.8);
}

/** Small leaf shape at p pointing in direction a. */
export function leaf(P: P, p: Pt, a: number, len: number, color: string, w = 1): void {
  const ctx = P.ctx;
  const tip = along(p, a, len);
  const m = along(p, a, len * 0.5);
  const c1 = along(m, a - Math.PI / 2, len * 0.32), c2 = along(m, a + Math.PI / 2, len * 0.32);
  ctx.beginPath();
  ctx.moveTo(p.x, p.y);
  ctx.quadraticCurveTo(c1.x, c1.y, tip.x, tip.y);
  ctx.quadraticCurveTo(c2.x, c2.y, p.x, p.y);
  ctx.fillStyle = litGrad(P, m.x, m.y, len * 0.5, color, 0.3, -0.25);
  ctx.fill();
  if (w > 0) stroke(P, ol(color), 0.7 * w);
  if (P.detail > 0 && len > 4) {
    ctx.beginPath(); ctx.moveTo(p.x, p.y); ctx.lineTo(mid(p, tip, 0.8).x, mid(p, tip, 0.8).y);
    stroke(P, rgba(shade(color, -0.4), 0.7), 0.5);
  }
}

/** Glowing eye dot. */
export function eyeGlow(P: P, x: number, y: number, r: number, color: string): void {
  const ctx = P.ctx;
  ctx.beginPath(); ctx.arc(x, y, r, 0, TAU);
  ctx.fillStyle = mix(color, '#ffffff', 0.45); ctx.fill();
  P.front.push(() => glow(P, x, y, r * 4, color, 0.55));
}

/** Simple speckle texture clipped to the current path (call after beginPath/path building). */
export function speckleClip(P: P, x0: number, y0: number, x1: number, y1: number, n: number, seed: number, color: string, rMin: number, rMax: number): void {
  if (P.detail === 0) return;
  const ctx = P.ctx;
  ctx.save();
  ctx.clip();
  ctx.fillStyle = color;
  for (let i = 0; i < n; i++) {
    const x = lerp(x0, x1, hash01(seed + i * 3)), y = lerp(y0, y1, hash01(seed + i * 3 + 1));
    const r = lerp(rMin, rMax, hash01(seed + i * 3 + 2));
    ctx.beginPath(); ctx.arc(x, y, r, 0, TAU); ctx.fill();
  }
  ctx.restore();
}
