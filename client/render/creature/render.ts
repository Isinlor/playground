// Creature frame renderer and cache (agent: battle-art; light pass rewritten by art-polish).
// Each animation frame is painted once per (creature, pixel size, facing, pose, frame index) into an
// offscreen canvas, lit with a global rim-light / core-shadow pass, trimmed, and cached (LRU).
// Per-frame drawing is then a single drawImage per unit (plus a cached shadow sprite).
// The light pass runs in one JS loop over the body's pixels (it used to be ~12 full-canvas composite
// operations on CPU canvases, ~7 ms per 120 px frame) and also yields the trim box, so frames without
// back/front effects skip the compose canvas and the second readback.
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

function getScratch(): Scratch[] {
  if (!scratch) {
    scratch = [0, 1].map(() => {
      const c = document.createElement('canvas');
      const x = c.getContext('2d', { willReadFrequently: true })!;
      return { c, x };
    });
  }
  return scratch;
}

/** Size and clear a scratch canvas (state reset to defaults). */
function prepScratch(s: Scratch, w: number, h: number): void {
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
  const [A, B] = getScratch();
  prepScratch(A, W, H);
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
  const lit = lightPass(A.x, W, H, k);
  if (!P.back.length && !P.front.length) return cropLit(lit, W, H, ox, oy);
  A.x.putImageData(lit.img, 0, 0);

  // compose: back effects, lit body, front effects
  prepScratch(B, W, H);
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

interface Lit { img: ImageData; x0: number; y0: number; x1: number; y1: number; }

let alphaPlane = new Uint8Array(0);

/**
 * Rim light from the top-left, core shadow to the bottom-right, a gentle warm-to-cool light falloff and
 * a soft dark outer outline, computed per pixel from the painted body (same maths as the former
 * composite-operation chain: rim/shadow strength = edge alpha x opacity, outline = 4 offset copies of the
 * silhouette at 55% drawn behind). Returns the lit pixels and their opaque bounding box.
 */
function lightPass(a: CanvasRenderingContext2D, W: number, H: number, k: number): Lit {
  const d1 = Math.max(1, Math.round(k * 1.3));
  const d2 = Math.max(1, Math.round(k * 2.2));
  const o = Math.max(1, Math.round(k * 0.7));
  const img = a.getImageData(0, 0, W, H);
  const px = img.data;
  const n = W * H;
  if (alphaPlane.length < n) alphaPlane = new Uint8Array(n);
  const al = alphaPlane;
  for (let i = 0, j = 3; i < n; i++, j += 4) al[i] = px[j];
  // light falloff along (0.6 W, H): warm (255,236,200) at 10% fading out by the middle, then fading in
  // towards a cool shade (30,20,60) at 16% at the far corner
  const gx = 0.6 * W, gy = H, gl = 1 / (gx * gx + gy * gy);
  const oW = o * W, d1o = d1 * W + d1, d2o = d2 * W + d2;
  let x0 = W, y0 = H, x1 = -1, y1 = -1;
  for (let y = 0; y < H; y++) {
    const row = y * W;
    const up = y >= o, dn = y + o < H, tl = y >= d1, br = y + d2 < H;
    const ty = (y + 0.5) * gy;
    let rx0 = W, rx1 = -1;
    for (let x = 0; x < W; x++) {
      const i = row + x;
      const a0 = al[i];
      let q = 1;
      if (a0 < 255) {
        // outline coverage from the four offset silhouettes (destination-over)
        const nl = x >= o ? al[i - o] : 0;
        const nr = x + o < W ? al[i + o] : 0;
        const nu = up ? al[i - oW] : 0;
        const nd = dn ? al[i + oW] : 0;
        if (a0 === 0 && (nl | nr | nu | nd) === 0) continue;
        q = (1 - nl * 0.0021568627) * (1 - nr * 0.0021568627) * (1 - nu * 0.0021568627) * (1 - nd * 0.0021568627);
      }
      const j = i << 2;
      const af = a0 * (1 / 255);
      let r = 0, g = 0, b = 0;
      if (a0 > 0) {
        r = px[j]; g = px[j + 1]; b = px[j + 2];
        // rim light where the pixel up-left (d1) is empty
        const s1 = 0.38 * af * (1 - (tl && x >= d1 ? al[i - d1o] : 0) * (1 / 255));
        r += (255 - r) * s1; g += (242 - g) * s1; b += (210 - b) * s1;
        // core shadow where the pixel down-right (d2) is empty
        const s2 = 0.3 * af * (1 - (br && x + d2 < W ? al[i + d2o] : 0) * (1 / 255));
        r += (30 - r) * s2; g += (16 - g) * s2; b += (48 - b) * s2;
        const t = ((x + 0.5) * gx + ty) * gl;
        if (t < 0.5) {
          const ga = 0.1 - 0.2 * t;
          r += (255 - r) * ga; g += (236 - g) * ga; b += (200 - b) * ga;
        } else {
          // canvas gradients interpolate straight (non-premultiplied) colour between the stops
          const u = t > 1 ? 1 : 2 * t - 1;
          const ga = 0.16 * u;
          r += (255 - 225 * u - r) * ga; g += (236 - 216 * u - g) * ga; b += (200 - 140 * u - b) * ga;
        }
      }
      let ao = 255;
      if (a0 < 255) {
        // composite the outline (28,16,12) behind: premultiplied sum, then back to straight colour
        const aOut = 1 - (1 - af) * q;
        const e = aOut - af;
        const inv = 1 / aOut;
        r = (r * af + 28 * e) * inv; g = (g * af + 16 * e) * inv; b = (b * af + 12 * e) * inv;
        ao = Math.round(aOut * 255);
      }
      px[j] = r + 0.5; px[j + 1] = g + 0.5; px[j + 2] = b + 0.5; px[j + 3] = ao;
      if (ao > 2) {
        if (x < rx0) rx0 = x;
        rx1 = x;
      }
    }
    if (rx1 >= 0) {
      if (rx0 < x0) x0 = rx0;
      if (rx1 > x1) x1 = rx1;
      if (y < y0) y0 = y;
      y1 = y;
    }
  }
  return { img, x0, y0, x1, y1 };
}

/** Crop the lit body (no effects layers) straight into its frame canvas. */
function cropLit(L: Lit, W: number, H: number, ox: number, oy: number): Frame {
  const c = document.createElement('canvas');
  if (L.x1 < 0) {
    c.width = c.height = 1;
    return { c, ox: 0, oy: 0 };
  }
  const x0 = Math.max(0, L.x0 - 1), y0 = Math.max(0, L.y0 - 1);
  const x1 = Math.min(W - 1, L.x1 + 1), y1 = Math.min(H - 1, L.y1 + 1);
  c.width = x1 - x0 + 1;
  c.height = y1 - y0 + 1;
  c.getContext('2d')!.putImageData(L.img, -x0, -y0, x0, y0, c.width, c.height);
  return { c, ox: ox - x0, oy: oy - y0 };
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
