// Creature frame renderer and cache (agent: battle-art).
// Each animation frame is painted once per (creature, pixel size, facing, pose, frame index) into an
// offscreen canvas, lit with a global rim-light / core-shadow pass, trimmed, and cached (LRU).
// Per-frame drawing is then a single drawImage per unit (plus a cached shadow sprite).
import type { CreatureDef } from '../../../shared/types';
import { clamp, frac, hash01, type P, type Pose, type PoseState } from './kit';
import { paintBody, bodyBox, shadowSpec } from './body';

export interface Frame { c: HTMLCanvasElement; ox: number; oy: number; }

// ----- frame timing -----------------------------------------------------------------------------

const ONE_SHOT_FRAMES: Record<Exclude<Pose, 'idle' | 'move'>, number> = { attack: 18, shoot: 18, cast: 14, hit: 9, dead: 12 };
const ONE_SHOT_SECONDS: Record<Exclude<Pose, 'idle' | 'move'>, number> = { attack: 0.7, shoot: 0.8, cast: 0.8, hit: 0.35, dead: 0.8 };

function isFlier(def: CreatureDef): boolean {
  return def.art.body === 'spirit' || def.art.mount === 'hawk' || def.art.body === 'dragon';
}

export function idlePeriod(def: CreatureDef): number {
  switch (def.art.body) {
    case 'spirit': return 2.4;
    case 'dragon': return 3.2;
    case 'tree': return 3.6;
    case 'golem': return 3.4;
    case 'brute': return 3.0;
    case 'plant': return 1.8;
    case 'beast': return 2.2;
    default: return def.art.mount === 'hawk' ? 2.4 : 2.8;
  }
}

function idleFrames(def: CreatureDef): number {
  if (def.art.traits.includes('flaming') || isFlier(def)) return 24;
  return 14;
}

export function gaitRate(def: CreatureDef): number {
  if (def.art.mount === 'horse' || def.art.mount === 'elk') return 1.7;
  if (def.art.mount === 'hawk') return 1.5;
  switch (def.art.body) {
    case 'beast': return 2.2;
    case 'dragon': return 1.3;
    case 'spirit': return 1.1;
    case 'tree': return 0.9;
    case 'plant': return 2.6;
    case 'golem': return 0.95;
    case 'brute': return 1.1;
    default: return 1.6;
  }
}

function moveFrames(def: CreatureDef): number {
  return isFlier(def) ? 16 : 12;
}

export interface FrameSpec { pose: Pose; fi: number; st: PoseState; }

/** Map the caller's (pose, t, poseT) to a quantized frame. */
export function frameSpec(def: CreatureDef, pose: Pose, t: number, poseT: number, desync: number): FrameSpec {
  if (pose === 'idle') {
    const per = idlePeriod(def);
    const n = idleFrames(def);
    const fi = Math.floor(frac(t / per + desync) * n) % n;
    const cyc = fi / n;
    return { pose, fi, st: { pose, k: 0, cyc, t: cyc * per, loop: per } };
  }
  if (pose === 'move') {
    const rate = gaitRate(def);
    const n = moveFrames(def);
    const fi = Math.floor(frac(poseT + t * rate) * n) % n;
    const cyc = fi / n;
    return { pose, fi, st: { pose, k: 0, cyc, t: cyc / rate, loop: 1 / rate } };
  }
  const n = ONE_SHOT_FRAMES[pose];
  const fi = Math.round(clamp(poseT, 0, 1) * (n - 1));
  const k = fi / (n - 1);
  return { pose, fi, st: { pose, k, cyc: 0, t: k * ONE_SHOT_SECONDS[pose], loop: 0 } };
}

// ----- scratch canvases -------------------------------------------------------------------------

interface Scratch { c: HTMLCanvasElement; x: CanvasRenderingContext2D; }
let scratch: Scratch[] | null = null;

function getScratch(w: number, h: number): Scratch[] {
  if (!scratch) {
    scratch = [0, 1, 2].map(() => {
      const c = document.createElement('canvas');
      const x = c.getContext('2d', { willReadFrequently: true })!;
      return { c, x };
    });
  }
  for (const s of scratch) {
    if (s.c.width !== w || s.c.height !== h) {
      s.c.width = w;
      s.c.height = h;
    } else {
      s.x.setTransform(1, 0, 0, 1, 0, 0);
      s.x.globalAlpha = 1;
      s.x.globalCompositeOperation = 'source-over';
      s.x.clearRect(0, 0, w, h);
    }
  }
  return scratch;
}

// ----- LRU cache ----------------------------------------------------------------------------------

const MAX_PIXELS = 14_000_000;
const frames = new Map<string, Frame>();
let cachedPixels = 0;

function cacheGet(key: string): Frame | undefined {
  const f = frames.get(key);
  if (f) {
    frames.delete(key);
    frames.set(key, f);
  }
  return f;
}

function cachePut(key: string, f: Frame): void {
  frames.set(key, f);
  cachedPixels += f.c.width * f.c.height;
  while (cachedPixels > MAX_PIXELS && frames.size > 1) {
    const oldest = frames.keys().next().value as string;
    const o = frames.get(oldest)!;
    cachedPixels -= o.c.width * o.c.height;
    frames.delete(oldest);
  }
}

/** Get (or paint) a frame. sizePx = nominal height in device pixels for scale 1.0. */
export function getFrame(def: CreatureDef, sizePx: number, facing: 1 | -1, spec: FrameSpec): Frame {
  const key = `${def.id}|${sizePx}|${facing}|${spec.pose}|${spec.fi}`;
  let f = cacheGet(key);
  if (!f) {
    f = paintFrame(def, sizePx, facing, spec.st);
    cachePut(key, f);
  }
  return f;
}

export function getTinted(def: CreatureDef, sizePx: number, facing: 1 | -1, spec: FrameSpec, tint: string): Frame {
  const key = `${def.id}|${sizePx}|${facing}|${spec.pose}|${spec.fi}|${tint}`;
  let f = cacheGet(key);
  if (!f) {
    const base = getFrame(def, sizePx, facing, spec);
    const c = document.createElement('canvas');
    c.width = base.c.width;
    c.height = base.c.height;
    const x = c.getContext('2d')!;
    x.drawImage(base.c, 0, 0);
    x.globalCompositeOperation = 'source-atop';
    x.globalAlpha = tint.startsWith('#') ? 0.62 : 1;
    x.fillStyle = tint;
    x.fillRect(0, 0, c.width, c.height);
    f = { c, ox: base.ox, oy: base.oy };
    cachePut(key, f);
  }
  return f;
}

// ----- painting ---------------------------------------------------------------------------------

function paintFrame(def: CreatureDef, sizePx: number, facing: 1 | -1, st: PoseState): Frame {
  const k = (sizePx * def.art.scale) / 100;
  const box = bodyBox(def);
  const pad = 6;
  const W = Math.ceil((box.x1 - box.x0) * k) + pad * 2;
  const H = Math.ceil((box.y1 - box.y0) * k) + pad * 2;
  const ox = facing === 1 ? -box.x0 * k + pad : box.x1 * k + pad;
  const oy = -box.y0 * k + pad;
  const [A, B, M] = getScratch(W, H);
  const lwPx = clamp(0.55 + k * 0.75, 0.75, 2.1);
  const P: P = {
    ctx: A.x, def, art: def.art, traits: new Set(def.art.traits), st,
    lw: lwPx / k, lx: -facing, detail: k < 0.34 ? 0 : k < 1.2 ? 1 : 2, k,
    back: [], front: [],
  };
  // FX closures remember the transform that was current when they were queued, so effects
  // pushed inside rotated/scaled sub-frames (heads, falling bodies, mounts) land in place.
  const capture = (): (() => void)[] => {
    const arr: (() => void)[] = [];
    arr.push = (...fns: (() => void)[]): number => {
      const m = P.ctx.getTransform();
      for (const f of fns) {
        Array.prototype.push.call(arr, () => {
          P.ctx.save();
          P.ctx.setTransform(m);
          f();
          P.ctx.restore();
        });
      }
      return arr.length;
    };
    return arr;
  };
  P.back = capture();
  P.front = capture();
  A.x.setTransform(k * facing, 0, 0, k, ox, oy);
  A.x.lineJoin = 'round';
  A.x.lineCap = 'round';
  paintBody(P);
  A.x.setTransform(1, 0, 0, 1, 0, 0);
  lightPass(A, M, W, H, k);

  // compose: back effects, lit body, front effects
  const fx = (list: (() => void)[]) => {
    if (!list.length) return;
    B.x.setTransform(k * facing, 0, 0, k, ox, oy);
    P.ctx = B.x;
    for (const f of list) f();
    B.x.setTransform(1, 0, 0, 1, 0, 0);
    B.x.globalCompositeOperation = 'source-over';
    B.x.globalAlpha = 1;
  };
  fx(P.back);
  B.x.drawImage(A.c, 0, 0);
  fx(P.front);
  return trim(B, W, H, ox, oy);
}

/** Rim light from the top-left, core shadow to the bottom-right, soft outer outline. */
function lightPass(A: Scratch, M: Scratch, W: number, H: number, k: number): void {
  const a = A.x, m = M.x;
  const d1 = Math.max(1, Math.round(k * 1.3));
  const d2 = Math.max(1, Math.round(k * 2.2));
  // rim light
  m.clearRect(0, 0, W, H);
  m.globalCompositeOperation = 'source-over';
  m.drawImage(A.c, 0, 0);
  m.globalCompositeOperation = 'source-in';
  m.fillStyle = '#fff2d2';
  m.fillRect(0, 0, W, H);
  m.globalCompositeOperation = 'destination-out';
  m.drawImage(A.c, d1, d1);
  a.globalCompositeOperation = 'source-atop';
  a.globalAlpha = 0.38;
  a.drawImage(M.c, 0, 0);
  // core shadow
  m.globalCompositeOperation = 'source-over';
  m.clearRect(0, 0, W, H);
  m.drawImage(A.c, 0, 0);
  m.globalCompositeOperation = 'source-in';
  m.fillStyle = '#1e1030';
  m.fillRect(0, 0, W, H);
  m.globalCompositeOperation = 'destination-out';
  m.drawImage(A.c, -d2, -d2);
  a.globalAlpha = 0.3;
  a.drawImage(M.c, 0, 0);
  // gentle overall light falloff (warm top-left, cool bottom-right)
  const g = a.createLinearGradient(0, 0, W * 0.6, H);
  g.addColorStop(0, 'rgba(255,236,200,0.10)');
  g.addColorStop(0.5, 'rgba(255,236,200,0)');
  g.addColorStop(1, 'rgba(30,20,60,0.16)');
  a.globalAlpha = 1;
  a.fillStyle = g;
  a.fillRect(0, 0, W, H);
  // soft dark outer outline for readability on busy grounds
  m.globalCompositeOperation = 'source-over';
  m.clearRect(0, 0, W, H);
  m.drawImage(A.c, 0, 0);
  m.globalCompositeOperation = 'source-in';
  m.fillStyle = 'rgba(28,16,12,0.55)';
  m.fillRect(0, 0, W, H);
  a.globalCompositeOperation = 'destination-over';
  const o = Math.max(1, Math.round(k * 0.7));
  a.drawImage(M.c, -o, 0);
  a.drawImage(M.c, o, 0);
  a.drawImage(M.c, 0, -o);
  a.drawImage(M.c, 0, o);
  a.globalCompositeOperation = 'source-over';
}

function trim(S: Scratch, W: number, H: number, ox: number, oy: number): Frame {
  const data = new Uint32Array(S.x.getImageData(0, 0, W, H).data.buffer);
  let x0 = W, y0 = H, x1 = -1, y1 = -1;
  for (let y = 0; y < H; y++) {
    const row = y * W;
    for (let x = 0; x < W; x++) {
      if (data[row + x] >>> 24 > 2) {
        if (x < x0) x0 = x;
        if (x > x1) x1 = x;
        if (y < y0) y0 = y;
        y1 = y;
      }
    }
  }
  const c = document.createElement('canvas');
  if (x1 < 0) {
    c.width = c.height = 1;
    return { c, ox: 0, oy: 0 };
  }
  x0 = Math.max(0, x0 - 1); y0 = Math.max(0, y0 - 1);
  x1 = Math.min(W - 1, x1 + 1); y1 = Math.min(H - 1, y1 + 1);
  c.width = x1 - x0 + 1;
  c.height = y1 - y0 + 1;
  c.getContext('2d')!.drawImage(S.c, x0, y0, c.width, c.height, 0, 0, c.width, c.height);
  return { c, ox: ox - x0, oy: oy - y0 };
}

// ----- shadow --------------------------------------------------------------------------------------

let shadowSprite: HTMLCanvasElement | null = null;
function getShadowSprite(): HTMLCanvasElement {
  if (!shadowSprite) {
    const c = document.createElement('canvas');
    c.width = 128;
    c.height = 128;
    const x = c.getContext('2d')!;
    const g = x.createRadialGradient(64, 64, 0, 64, 64, 64);
    g.addColorStop(0, 'rgba(20,12,8,0.62)');
    g.addColorStop(0.55, 'rgba(20,12,8,0.34)');
    g.addColorStop(1, 'rgba(20,12,8,0)');
    x.fillStyle = g;
    x.fillRect(0, 0, 128, 128);
    shadowSprite = c;
  }
  return shadowSprite;
}

/** Ground shadow under the creature (in the caller's coordinate space). */
export function drawShadow(ctx: CanvasRenderingContext2D, def: CreatureDef, pose: Pose, poseT: number, x: number, y: number, size: number, facing: 1 | -1, t: number): void {
  const s = shadowSpec(def, pose, poseT, t);
  const u = (size * def.art.scale) / 100;
  const rx = s.rx * u, ry = s.ry * u;
  const cx = x + (s.dx * facing + 2.5) * u;
  const cy = y + 1.5 * u;
  ctx.save();
  ctx.globalAlpha *= s.alpha;
  ctx.drawImage(getShadowSprite(), cx - rx, cy - ry, rx * 2, ry * 2);
  ctx.restore();
}

/** Stable per-position idle desync so a row of identical units does not breathe in lockstep. */
export function desyncFor(x: number, y: number): number {
  return hash01(Math.round(x / 6) * 7919 + Math.round(y / 6) * 104729);
}

export function clearCreatureCache(): void {
  frames.clear();
  cachedPixels = 0;
}
