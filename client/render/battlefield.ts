// Painted battlefields: per-terrain sky, layered distant scenery (mountains, hills, forests, dunes,
// volcanoes, sea), a perspective ground painted with soft dabs and strokes, small decor, framing
// props at the side edges, plus one-hex obstacles (boulders, stumps, dead trees, ice crystals,
// lava rocks, bones...). Agent: battle-art. Everything is procedural canvas code; results are cached.
//
// Layout: the sky + scenery band fills the top 18% of the canvas; the ground plane fills the rest.
// Ground detail is kept low-contrast at hex scale so the battle grid stays readable; larger props
// are confined to the far field near the horizon and to the left/right edges.
import type { TerrainId } from '../../shared/types';
import { Rng, hashSeed } from '../../shared/rng';
import { ValueNoise, hexToRgb, makeCanvas, mix, rgba, shade, type Ctx } from './paint';

const TAU = Math.PI * 2;
const clamp01 = (v: number): number => (v < 0 ? 0 : v > 1 ? 1 : v);

interface Pt { x: number; y: number; }

// ----- palettes ----------------------------------------------------------------------------------------

interface Pal {
  skyTop: string; skyMid: string; skyLow: string;
  cloud: string; cloudShade: string; cloudA: number;
  /** distant mountains: lit face, shadow face, snow (null = bare) */
  mtn: string; mtnShadow: string; snow: string | null;
  hill: string; forest: string; trunk: string;
  g0: string; g1: string; g2: string; patch: string; haze: string;
  /** painterly dab colors for the ground */
  dabs: string[];
  tuft: string; stone: string;
}

const PAL: Record<TerrainId, Pal> = {
  grass: {
    skyTop: '#4d8ed2', skyMid: '#8fbfe6', skyLow: '#e2eee6', cloud: '#fbfdff', cloudShade: '#b4c3d6', cloudA: 0.92,
    mtn: '#93abc6', mtnShadow: '#7088ab', snow: '#eef3fa', hill: '#7aa266', forest: '#3f6e35', trunk: '#4a3a28',
    g0: '#4f7d35', g1: '#64913f', g2: '#7ca64c', patch: '#9aa84e', haze: '#cddfc8',
    dabs: ['#a9c35f', '#3e6d33', '#86b259', '#56873b', '#c3c66b', '#6f9e48'],
    tuft: '#3f6c2a', stone: '#9a968a',
  },
  dirt: {
    skyTop: '#5d94c9', skyMid: '#a8c6df', skyLow: '#f1e3c8', cloud: '#fffaf0', cloudShade: '#cbbca8', cloudA: 0.85,
    mtn: '#c4aa8c', mtnShadow: '#7f6c66', snow: null, hill: '#a3885f', forest: '#666a36', trunk: '#4e3a26',
    g0: '#6a4f34', g1: '#836444', g2: '#9c7d55', patch: '#7b7a42', haze: '#dccdb2',
    dabs: ['#b39460', '#5e442c', '#9c8a58', '#795b3c', '#c6aa76', '#8c7a4a'],
    tuft: '#6f7434', stone: '#8c8070',
  },
  sand: {
    skyTop: '#4c92d6', skyMid: '#9ac7ea', skyLow: '#f6ecd2', cloud: '#ffffff', cloudShade: '#d4ccc0', cloudA: 0.7,
    mtn: '#d8bd8e', mtnShadow: '#b38e66', snow: null, hill: '#e2c690', forest: '#7c8a40', trunk: '#6e5434',
    g0: '#c09858', g1: '#d3b073', g2: '#e4c890', patch: '#c49d62', haze: '#f3e4c0',
    dabs: ['#f0dcaa', '#b88f52', '#e2c48a', '#c9a268', '#f6e6bc', '#d8b77c'],
    tuft: '#8a8a48', stone: '#b89c72',
  },
  snow: {
    skyTop: '#7aa2cc', skyMid: '#b5cce3', skyLow: '#eef3f8', cloud: '#ffffff', cloudShade: '#c2cfde', cloudA: 0.85,
    mtn: '#a7b9cf', mtnShadow: '#6f87a8', snow: '#f8fbff', hill: '#cbd8e6', forest: '#2e4e44', trunk: '#4a3a30',
    g0: '#b4c4d8', g1: '#cfdbe8', g2: '#eaf0f6', patch: '#bccde0', haze: '#e4ecf4',
    dabs: ['#ffffff', '#a6bad6', '#dfe8f2', '#c0d0e6', '#f4f8fc', '#b4c6de'],
    tuft: '#7f8f78', stone: '#7d8794',
  },
  swamp: {
    skyTop: '#6d8884', skyMid: '#a1b0a2', skyLow: '#d6d8c0', cloud: '#e6eadc', cloudShade: '#a6ae9e', cloudA: 0.7,
    mtn: '#909c8e', mtnShadow: '#77846f', snow: null, hill: '#76846a', forest: '#3a4830', trunk: '#3a3226',
    g0: '#3d492c', g1: '#525d38', g2: '#677245', patch: '#4a5e46', haze: '#c4ccb4',
    dabs: ['#6e7a44', '#2e3a24', '#5e6e3e', '#46573a', '#7e8650', '#38482e'],
    tuft: '#5d6e34', stone: '#6f7066',
  },
  rough: {
    skyTop: '#6894c2', skyMid: '#a7bfd8', skyLow: '#e8dfcc', cloud: '#fffaf0', cloudShade: '#c6bdb0', cloudA: 0.85,
    mtn: '#c4af96', mtnShadow: '#6d6172', snow: null, hill: '#918369', forest: '#5e6438', trunk: '#4a3a2a',
    g0: '#655943', g1: '#7d6f55', g2: '#968767', patch: '#7a7850', haze: '#d8d0c0',
    dabs: ['#a89a78', '#544a38', '#8e8062', '#706448', '#b8aa88', '#7e7a56'],
    tuft: '#6e7438', stone: '#8a8478',
  },
  lava: {
    skyTop: '#1c0f13', skyMid: '#55211f', skyLow: '#c0532b', cloud: '#3e2828', cloudShade: '#9a4026', cloudA: 0.9,
    mtn: '#43292a', mtnShadow: '#22151a', snow: null, hill: '#2e2020', forest: '#1e1616', trunk: '#1a1212',
    g0: '#211918', g1: '#2f2523', g2: '#423531', patch: '#4e2a1e', haze: '#6e3428',
    dabs: ['#4a3a34', '#141010', '#3a2c28', '#5a3226', '#2a201e', '#53403a'],
    tuft: '#4a3a2e', stone: '#4a403c',
  },
  water: {
    skyTop: '#4c94d8', skyMid: '#92c5ea', skyLow: '#e6f2f4', cloud: '#ffffff', cloudShade: '#bac9d8', cloudA: 0.9,
    mtn: '#8aabc2', mtnShadow: '#6a8aa6', snow: null, hill: '#6f9a62', forest: '#3d6a3d', trunk: '#4a3a28',
    g0: '#b89a62', g1: '#cfb37b', g2: '#e3d0a0', patch: '#9ab05a', haze: '#e8eee4',
    dabs: ['#f0e0b4', '#a88a56', '#dcc496', '#c4a872', '#f6ecc8', '#b9a070'],
    tuft: '#6f9a44', stone: '#9a948a',
  },
};

/** Everything a scenery painter needs. B = band unit (hz / 100), u = ground unit (1000 px wide reference). */
interface Scene {
  ctx: Ctx; terrain: TerrainId; pal: Pal; w: number; h: number; hz: number; u: number; B: number;
  rng: Rng; noise: ValueNoise;
}

// ----- background --------------------------------------------------------------------------------------

const bgCache = new Map<string, HTMLCanvasElement>();
const BG_CACHE_MAX = 6;

/** Painted battlefield background (sky/horizon + ground) for a terrain. */
export function battleBackground(terrain: TerrainId, width: number, height: number, seed: number): HTMLCanvasElement {
  const w = Math.max(1, Math.round(width)), h = Math.max(1, Math.round(height));
  const key = `${terrain}|${w}|${h}|${seed}`;
  const hit = bgCache.get(key);
  if (hit) {
    bgCache.delete(key);
    bgCache.set(key, hit);
    return hit;
  }
  const [c, ctx] = makeCanvas(w, h);
  paintBackground(ctx, terrain in PAL ? terrain : 'grass', w, h, seed);
  bgCache.set(key, c);
  while (bgCache.size > BG_CACHE_MAX) bgCache.delete(bgCache.keys().next().value as string);
  return c;
}

function paintBackground(ctx: Ctx, terrain: TerrainId, w: number, h: number, seed: number): void {
  const pal = PAL[terrain];
  const rng = new Rng(hashSeed('battle-bg', terrain, seed));
  const hz = Math.round(h * 0.18);
  const S: Scene = {
    ctx, terrain, pal, w, h, hz, u: Math.min(w, h * 1.7) / 1000, B: Math.max(0.2, hz / 100),
    rng, noise: new ValueNoise(rng.int(1, 1e9)),
  };
  ctx.lineCap = 'round';
  ctx.lineJoin = 'round';
  paintSky(S);
  paintFar(S);
  paintGround(S, seed);
  paintNear(S);
  horizonHaze(S);
  paintDabs(S);
  paintLight(S);
  paintDecor(S);
  paintFraming(S);
  // light from the top-left, cooler shade toward the bottom-right
  const lg = ctx.createLinearGradient(0, 0, w, h);
  lg.addColorStop(0, terrain === 'lava' ? 'rgba(255,140,60,0.08)' : 'rgba(255,244,214,0.12)');
  lg.addColorStop(0.55, 'rgba(255,255,255,0)');
  lg.addColorStop(1, 'rgba(20,16,40,0.15)');
  ctx.fillStyle = lg;
  ctx.fillRect(0, 0, w, h);
  // soft vignette
  const vg = ctx.createRadialGradient(w / 2, h * 0.58, Math.min(w, h) * 0.38, w / 2, h * 0.58, Math.hypot(w, h) * 0.62);
  vg.addColorStop(0, 'rgba(0,0,0,0)');
  vg.addColorStop(1, terrain === 'snow' ? 'rgba(30,40,70,0.22)' : 'rgba(20,12,6,0.32)');
  ctx.fillStyle = vg;
  ctx.fillRect(0, 0, w, h);
  grain(ctx, w, h, hashSeed('grain', seed), terrain === 'snow' ? 0.03 : 0.045);
}

// ----- small path helpers ---------------------------------------------------------------------------------

function polyPath(ctx: Ctx, pts: readonly Pt[], close = true): void {
  ctx.beginPath();
  pts.forEach((p, i) => (i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y)));
  if (close) ctx.closePath();
}

/** Points from a to b with random perpendicular jitter (for ridges, spines, crests). */
function jagged(rng: Rng, a: Pt, b: Pt, n: number, amp: number): Pt[] {
  const pts: Pt[] = [a];
  const nx = -(b.y - a.y), ny = b.x - a.x;
  const len = Math.hypot(nx, ny) || 1;
  for (let i = 1; i < n; i++) {
    const t = i / n;
    const off = rng.range(-1, 1) * amp;
    pts.push({ x: a.x + (b.x - a.x) * t + (nx / len) * off, y: a.y + (b.y - a.y) * t + (ny / len) * off });
  }
  pts.push(b);
  return pts;
}

function disc(ctx: Ctx, x: number, y: number, r: number): void {
  ctx.beginPath();
  ctx.arc(x, y, Math.max(0.1, r), 0, TAU);
}

/** Soft radial blob (painterly glow, shadow or haze). */
function softBlob(ctx: Ctx, x: number, y: number, rx: number, ry: number, color: string, a: number, additive = false): void {
  if (rx <= 0 || ry <= 0) return;
  ctx.save();
  if (additive) ctx.globalCompositeOperation = 'lighter';
  ctx.translate(x, y);
  ctx.scale(1, ry / rx);
  const g = ctx.createRadialGradient(0, 0, 0, 0, 0, rx);
  g.addColorStop(0, rgba(color, a));
  g.addColorStop(0.5, rgba(color, a * 0.55));
  g.addColorStop(1, rgba(color, 0));
  ctx.fillStyle = g;
  ctx.fillRect(-rx, -rx, rx * 2, rx * 2);
  ctx.restore();
}

// ----- sky -------------------------------------------------------------------------------------------------

function paintSky(S: Scene): void {
  const { ctx, pal, w, hz, rng, terrain } = S;
  const bottom = hz + Math.ceil(4 * S.B);
  const g = ctx.createLinearGradient(0, 0, 0, bottom);
  g.addColorStop(0, pal.skyTop);
  g.addColorStop(0.55, pal.skyMid);
  g.addColorStop(1, pal.skyLow);
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, w, bottom);
  const lava = terrain === 'lava';
  // sun glow in the top-left corner
  const sx = w * 0.13, sy = hz * 0.1, R = Math.max(hz * 2.6, w * 0.32);
  const sg = ctx.createRadialGradient(sx, sy, 0, sx, sy, R);
  sg.addColorStop(0, lava ? 'rgba(255,150,80,0.22)' : 'rgba(255,249,226,0.62)');
  sg.addColorStop(0.3, lava ? 'rgba(255,120,60,0.06)' : 'rgba(255,246,220,0.2)');
  sg.addColorStop(1, 'rgba(255,246,220,0)');
  ctx.fillStyle = sg;
  ctx.fillRect(0, 0, w, bottom);
  if (lava) {
    // the whole lower sky glows with the light of the lava plains
    const lg = ctx.createLinearGradient(0, hz * 0.2, 0, bottom);
    lg.addColorStop(0, 'rgba(255,90,30,0)');
    lg.addColorStop(1, 'rgba(255,120,50,0.32)');
    ctx.fillStyle = lg;
    ctx.fillRect(0, 0, w, bottom);
  }
  // clouds, spread evenly so none of them pile up
  const n = Math.max(3, Math.round(w / (hz * 1.9)));
  for (let i = 0; i < n; i++) {
    if (!lava && rng.next() < 0.18) continue;
    const cx = ((i + rng.range(0.15, 0.85)) / n) * w * 1.08 - w * 0.04;
    const cy = hz * rng.range(0.14, 0.5);
    const cw = hz * rng.range(0.9, 1.8) * (lava ? 1.5 : 1);
    cumulus(S, cx, cy, cw, cw * rng.range(0.3, 0.42));
  }
}

/** Painterly cumulus: shaded underside, sunlit puffs, highlights, and a softly flattened base.
 *  Lava smoke clouds are lit from below instead. */
function cumulus(S: Scene, x: number, y: number, cw: number, ch: number): void {
  const { pal, rng } = S;
  const lava = S.terrain === 'lava';
  const pad = Math.ceil(ch * 0.9);
  const W = Math.ceil(cw + pad * 2), H = Math.ceil(ch * 1.8 + pad);
  const [c, x2] = makeCanvas(W, H);
  const ox = W / 2, base = H - pad * 0.55; // local cloud base line
  const puffs: [number, number, number][] = [];
  const n = 7 + rng.int(0, 4);
  for (let i = 0; i < n; i++) {
    const t = i / (n - 1);
    const hump = Math.sin(t * Math.PI);
    const r = ch * (0.3 + 0.4 * hump) * rng.range(0.8, 1.2);
    puffs.push([ox + (t - 0.5) * cw * 0.84 + rng.range(-0.03, 0.03) * cw, base - r * 0.55 - hump * ch * 0.25, r]);
  }
  for (let i = 0; i < 3; i++) {
    const t = rng.range(0.28, 0.72);
    const r = ch * rng.range(0.32, 0.46);
    puffs.push([ox + (t - 0.5) * cw * 0.6, base - ch * 0.62 - r * 0.2, r]);
  }
  const a = pal.cloudA;
  const body = pal.cloud, shadeC = pal.cloudShade;
  const hiC = lava ? '#5a3c38' : '#ffffff';
  // 1) underside tone (offset down-right)
  for (const [px, py, r] of puffs) {
    const g = x2.createRadialGradient(px + r * 0.1, py + r * 0.25, 0, px + r * 0.1, py + r * 0.25, r * 1.05);
    g.addColorStop(0, rgba(shadeC, a));
    g.addColorStop(0.7, rgba(shadeC, a * 0.85));
    g.addColorStop(1, rgba(shadeC, 0));
    x2.fillStyle = g;
    disc(x2, px + r * 0.1, py + r * 0.25, r * 1.05);
    x2.fill();
  }
  // 2) puff bodies lit from the top-left (smoke: lit from below, so bodies stay dark on top)
  for (const [px, py, r] of puffs) {
    const lx = lava ? px : px - r * 0.38, ly = lava ? py - r * 0.1 : py - r * 0.45;
    const g = x2.createRadialGradient(lx, ly, r * 0.08, px, py, r * 0.95);
    g.addColorStop(0, rgba(lava ? body : mix(body, '#ffffff', 0.5), a));
    g.addColorStop(0.65, rgba(body, a * 0.95));
    g.addColorStop(1, rgba(body, 0));
    x2.fillStyle = g;
    disc(x2, px, py - (lava ? 0 : r * 0.06), r * 0.95);
    x2.fill();
  }
  // 3) sunny highlights on the upper-left of the top puffs
  if (!lava) {
    for (const [px, py, r] of puffs) {
      if (py > base - ch * 0.4) continue;
      const g = x2.createRadialGradient(px - r * 0.35, py - r * 0.4, 0, px - r * 0.35, py - r * 0.4, r * 0.55);
      g.addColorStop(0, rgba(hiC, 0.55 * a));
      g.addColorStop(1, rgba(hiC, 0));
      x2.fillStyle = g;
      disc(x2, px - r * 0.35, py - r * 0.4, r * 0.55);
      x2.fill();
    }
  } else {
    // glowing undersides of smoke
    x2.globalCompositeOperation = 'source-atop';
    const ug = x2.createLinearGradient(0, base - ch * 0.5, 0, base);
    ug.addColorStop(0, 'rgba(255,110,40,0)');
    ug.addColorStop(1, 'rgba(255,120,50,0.5)');
    x2.fillStyle = ug;
    x2.fillRect(0, 0, W, H);
    x2.globalCompositeOperation = 'source-over';
  }
  // 4) flatten the base softly
  x2.globalCompositeOperation = 'destination-in';
  const fg = x2.createLinearGradient(0, base - ch * 0.25, 0, base + ch * 0.08);
  fg.addColorStop(0, 'rgba(0,0,0,1)');
  fg.addColorStop(1, 'rgba(0,0,0,0)');
  x2.fillStyle = fg;
  x2.fillRect(0, 0, W, H);
  S.ctx.drawImage(c, x - ox, y - base + ch * 0.5);
}

// ----- scenery primitives -----------------------------------------------------------------------------------

interface BandOpts {
  lit: string; shadow: string; snow: string | null; snowFrac: number; haze: string; hazeK: number;
  /** extra haze (or glow) toward the foot of the band */
  foot: string; footK: number;
  /** ridge sharpness (1 = soft hills, 3 = jagged peaks) and horizontal feature size */
  sharp: number; freq: number; peakMin: number;
}

/** A continuous mountain range painted per pixel: ridged silhouette, faces lit from the left with
 *  vertical gullies, a noisy snow line (more snow on sunlit faces) and atmospheric haze. */
function mountainBand(S: Scene, baseY: number, H: number, o: BandOpts): void {
  const { ctx, w, B } = S;
  const n = new ValueNoise(S.rng.int(1, 1e9));
  const fx = o.freq / B;
  const W = w + 2;
  const top = new Float32Array(W);
  let minTop = baseY;
  for (let x = 0; x < W; x++) {
    const env = n.fbm(x * fx * 0.3 + 7.1, 1.3, 2);
    let r = n.fbm(x * fx + 3.3, 9.7, 4);
    r = Math.pow(1 - Math.abs(r * 2 - 1), o.sharp);
    const v = clamp01((0.55 * r + 0.45 * env) * (0.55 + 0.75 * env));
    top[x] = baseY - H * (o.peakMin + (1 - o.peakMin) * v);
    if (top[x] < minTop) minTop = top[x];
  }
  const y0 = Math.floor(minTop), bh = Math.max(1, Math.ceil(baseY - y0) + 1);
  const [c, cx] = makeCanvas(w, bh);
  const img = cx.createImageData(w, bh);
  const d = img.data;
  const L = hexToRgb(mix(o.lit, o.haze, o.hazeK)), D = hexToRgb(mix(o.shadow, o.haze, o.hazeK * 0.85));
  const SL = hexToRgb(mix(o.snow ?? '#ffffff', o.haze, o.hazeK * 0.5)), SD = hexToRgb(mix(mix(o.snow ?? '#ffffff', o.shadow, 0.45), o.haze, o.hazeK * 0.6));
  const F = hexToRgb(o.foot);
  // Facet shading: the slope of the silhouette, smoothed over a window that widens with depth below
  // the ridge, tells whether a face turns toward the light (left) or away from it. This yields
  // triangular sunlit/shadowed faces under every peak, broken up by a little gully texture.
  const pre = new Float64Array(W + 1);
  for (let x = 0; x < W; x++) pre[x + 1] = pre[x] + top[x];
  const smoothTop = (x: number, r: number): number => {
    const a = Math.max(0, Math.min(W - 1, x - r)), b = Math.max(0, Math.min(W - 1, x + r));
    return (pre[b + 1] - pre[a]) / (b - a + 1);
  };
  const gf = 0.07 / B;
  for (let x = 0; x < w; x++) {
    const t0 = top[x + 1];
    const snowLine = o.snowFrac * (0.55 + 0.9 * n.fbm(x * 0.03 / B + 40, 2.2, 2));
    for (let y = Math.max(0, Math.floor(t0) - y0); y < bh; y++) {
      const wy = y + y0;
      const depthPx = Math.max(0, wy - t0);
      const below = depthPx / H;
      const r = Math.max(1, Math.round(1.5 * B + depthPx * 0.8));
      const sl = (smoothTop(x + 1 + r, r) - smoothTop(x + 1 - r, r)) / (2 * r);
      const g = n.fbm(x * gf, wy * gf * 0.55 + 50, 2);
      let t = clamp01(0.5 - sl * 1.1 + (g - 0.5) * 0.45);
      t = clamp01(t * 0.88 + 0.12 * (1 - below)); // tops catch a little more light
      let rr = D[0] + (L[0] - D[0]) * t, gg = D[1] + (L[1] - D[1]) * t, bb = D[2] + (L[2] - D[2]) * t;
      if (o.snow) {
        // snow lies higher on shadowed faces and runs down the gullies in streaks
        const line = snowLine * (0.6 + 0.7 * t) + Math.max(0, g - 0.58) * 0.9 * o.snowFrac;
        // steep shadowed cliffs shed their snow and show dark rock
        const sk = clamp01((line - below) * 12) * (0.3 + 0.7 * clamp01((t + (g - 0.5) * 0.5 - 0.18) * 3.2));
        if (sk > 0) {
          rr += (SD[0] + (SL[0] - SD[0]) * t - rr) * sk;
          gg += (SD[1] + (SL[1] - SD[1]) * t - gg) * sk;
          bb += (SD[2] + (SL[2] - SD[2]) * t - bb) * sk;
        }
      }
      const fk = o.footK * Math.pow(clamp01(below), 1.6);
      rr += (F[0] - rr) * fk; gg += (F[1] - gg) * fk; bb += (F[2] - bb) * fk;
      const i = (y * w + x) * 4;
      d[i] = rr; d[i + 1] = gg; d[i + 2] = bb;
      d[i + 3] = 255 * clamp01(wy + 1 - t0); // anti-aliased ridge line
    }
  }
  cx.putImageData(img, 0, 0);
  ctx.drawImage(c, 0, y0);
}

/** Rolling ridge from noise, filled down to `bottom`, with a lit crest. Returns crest heights. */
function hills(S: Scene, baseY: number, amp: number, color: string, freq: number, off: number, bottom: number, rimA = 0.22): (x: number) => number {
  const { ctx, w, noise } = S;
  const f = freq / S.B;
  const yAt = (x: number) => baseY - noise.fbm(x * f + off, off * 0.7, 3) * amp;
  const step = Math.max(2, Math.round(w / 320));
  ctx.beginPath();
  ctx.moveTo(-2, bottom);
  for (let x = -2; x <= w + step; x += step) ctx.lineTo(x, yAt(x));
  ctx.lineTo(w + step, bottom);
  ctx.closePath();
  const g = ctx.createLinearGradient(0, baseY - amp, 0, bottom);
  g.addColorStop(0, shade(color, 0.14));
  g.addColorStop(1, shade(color, -0.12));
  ctx.fillStyle = g;
  ctx.fill();
  ctx.beginPath();
  for (let x = -2; x <= w + step; x += step) (x <= -2 ? ctx.moveTo(x, yAt(x)) : ctx.lineTo(x, yAt(x)));
  ctx.strokeStyle = rgba('#fff6dc', rimA);
  ctx.lineWidth = Math.max(1, S.B * 0.9);
  ctx.stroke();
  return yAt;
}

type TreeKind = 'round' | 'conifer' | 'poplar' | 'bush' | 'dead' | 'willow' | 'palm' | 'snowpine';

/** Small painted tree for distant scenery. s = total height in px. */
function sceneTree(S: Scene, kind: TreeKind, x: number, by: number, s: number, leaf: string): void {
  const { ctx, rng, pal } = S;
  const trunk = mix(pal.trunk, leaf, 0.25);
  switch (kind) {
    case 'round':
    case 'bush': {
      const bush = kind === 'bush';
      if (!bush) {
        ctx.fillStyle = trunk;
        ctx.fillRect(x - s * 0.05, by - s * 0.42, s * 0.1, s * 0.42);
      }
      const cy = by - s * (bush ? 0.32 : 0.68);
      const spread = bush ? 0.42 : 0.24;
      const blobs: [number, number, number][] = [];
      const n = 4 + rng.int(0, 3);
      for (let i = 0; i < n; i++) {
        const a = rng.range(0, TAU), d = rng.range(0.2, 1) * spread * s;
        blobs.push([x + Math.cos(a) * d, cy + Math.sin(a) * d * 0.55, s * rng.range(0.2, bush ? 0.3 : 0.32)]);
      }
      blobs.push([x - s * 0.04, cy - s * (bush ? 0.08 : 0.14), s * (bush ? 0.26 : 0.3)]);
      ctx.fillStyle = shade(leaf, -0.3);
      for (const [bx, b2, r] of blobs) { disc(ctx, bx + r * 0.14, b2 + r * 0.18, r); ctx.fill(); }
      for (const [bx, b2, r] of blobs) {
        const g = ctx.createRadialGradient(bx - r * 0.45, b2 - r * 0.5, r * 0.1, bx, b2, r);
        g.addColorStop(0, shade(leaf, 0.28));
        g.addColorStop(0.55, leaf);
        g.addColorStop(1, shade(leaf, -0.18));
        ctx.fillStyle = g;
        disc(ctx, bx, b2, r * 0.92);
        ctx.fill();
      }
      break;
    }
    case 'conifer':
    case 'snowpine': {
      ctx.fillStyle = trunk;
      ctx.fillRect(x - s * 0.04, by - s * 0.16, s * 0.08, s * 0.16);
      const tiers = 4;
      for (let i = 0; i < tiers; i++) {
        const t0 = i / tiers;
        const yb = by - s * (0.1 + t0 * 0.66), yt = yb - s * 0.36;
        const hw = s * 0.27 * (1 - t0 * 0.62);
        ctx.beginPath();
        ctx.moveTo(x - hw, yb);
        ctx.quadraticCurveTo(x - hw * 0.35, yb - s * 0.06, x, yt);
        ctx.quadraticCurveTo(x + hw * 0.35, yb - s * 0.06, x + hw, yb);
        ctx.quadraticCurveTo(x, yb + s * 0.035, x - hw, yb);
        const g = ctx.createLinearGradient(x - hw, 0, x + hw, 0);
        g.addColorStop(0, shade(leaf, 0.22));
        g.addColorStop(0.5, leaf);
        g.addColorStop(1, shade(leaf, -0.28));
        ctx.fillStyle = g;
        ctx.fill();
        if (kind === 'snowpine') {
          ctx.beginPath();
          ctx.moveTo(x - hw * 0.85, yb - s * 0.015);
          ctx.quadraticCurveTo(x - hw * 0.3, yb - s * 0.09, x, yt + s * 0.02);
          ctx.quadraticCurveTo(x + hw * 0.2, yb - s * 0.12, x + hw * 0.55, yb - s * 0.06);
          ctx.quadraticCurveTo(x, yb - s * 0.05, x - hw * 0.85, yb - s * 0.015);
          ctx.fillStyle = 'rgba(250,252,255,0.92)';
          ctx.fill();
        }
      }
      break;
    }
    case 'poplar': {
      ctx.fillStyle = trunk;
      ctx.fillRect(x - s * 0.035, by - s * 0.2, s * 0.07, s * 0.2);
      ctx.beginPath();
      ctx.ellipse(x, by - s * 0.58, s * 0.13, s * 0.44, 0, 0, TAU);
      const g = ctx.createLinearGradient(x - s * 0.13, 0, x + s * 0.13, 0);
      g.addColorStop(0, shade(leaf, 0.25));
      g.addColorStop(0.5, leaf);
      g.addColorStop(1, shade(leaf, -0.3));
      ctx.fillStyle = g;
      ctx.fill();
      break;
    }
    case 'dead': {
      ctx.strokeStyle = leaf;
      const limb = (x0: number, y0: number, a: number, len: number, wd: number, depth: number): void => {
        const x1 = x0 + Math.cos(a) * len, y1 = y0 + Math.sin(a) * len;
        ctx.lineWidth = Math.max(0.6, wd);
        ctx.beginPath();
        ctx.moveTo(x0, y0);
        ctx.quadraticCurveTo((x0 + x1) / 2 + Math.sin(a) * len * 0.15, (y0 + y1) / 2, x1, y1);
        ctx.stroke();
        if (depth > 0) {
          limb(x1, y1, a - rng.range(0.35, 0.7), len * 0.62, wd * 0.6, depth - 1);
          limb(x1, y1, a + rng.range(0.3, 0.65), len * 0.58, wd * 0.6, depth - 1);
        }
      };
      limb(x, by, -Math.PI / 2 + rng.range(-0.1, 0.1), s * 0.45, s * 0.07, 3);
      break;
    }
    case 'willow': {
      ctx.fillStyle = trunk;
      ctx.beginPath();
      ctx.moveTo(x - s * 0.08, by);
      ctx.quadraticCurveTo(x - s * 0.02, by - s * 0.3, x - s * 0.05, by - s * 0.55);
      ctx.lineTo(x + s * 0.05, by - s * 0.55);
      ctx.quadraticCurveTo(x + s * 0.04, by - s * 0.3, x + s * 0.09, by);
      ctx.fill();
      const cy = by - s * 0.62;
      for (let i = 0; i < 5; i++) {
        const bx = x + (i - 2) * s * 0.12, r = s * rng.range(0.16, 0.22);
        const g = ctx.createRadialGradient(bx - r * 0.4, cy - r * 0.5, r * 0.1, bx, cy, r);
        g.addColorStop(0, shade(leaf, 0.22));
        g.addColorStop(1, shade(leaf, -0.15));
        ctx.fillStyle = g;
        disc(ctx, bx, cy - Math.sin((i / 4) * Math.PI) * s * 0.08, r);
        ctx.fill();
      }
      // hanging fronds
      ctx.strokeStyle = shade(leaf, -0.1);
      ctx.lineWidth = Math.max(0.7, s * 0.03);
      for (let i = 0; i < 9; i++) {
        const fx = x + (i / 8 - 0.5) * s * 0.62;
        ctx.beginPath();
        ctx.moveTo(fx, cy);
        ctx.quadraticCurveTo(fx + s * 0.03, cy + s * 0.2, fx - s * 0.02, cy + s * rng.range(0.28, 0.45));
        ctx.stroke();
      }
      break;
    }
    case 'palm': {
      const lean = rng.range(-0.25, 0.3) * s;
      const top = { x: x + lean, y: by - s * 0.82 };
      ctx.strokeStyle = trunk;
      ctx.lineWidth = Math.max(1, s * 0.06);
      ctx.beginPath();
      ctx.moveTo(x, by);
      ctx.quadraticCurveTo(x + lean * 0.1, by - s * 0.45, top.x, top.y);
      ctx.stroke();
      for (let i = 0; i < 7; i++) {
        const a = -Math.PI + (i / 6) * Math.PI + rng.range(-0.15, 0.15);
        const len = s * rng.range(0.32, 0.42);
        const tip = { x: top.x + Math.cos(a) * len, y: top.y + Math.sin(a) * len * 0.55 + len * 0.35 };
        ctx.beginPath();
        ctx.moveTo(top.x, top.y);
        ctx.quadraticCurveTo(top.x + Math.cos(a) * len * 0.6, top.y + Math.sin(a) * len * 0.6 - len * 0.12, tip.x, tip.y);
        ctx.quadraticCurveTo(top.x + Math.cos(a) * len * 0.5, top.y + Math.sin(a) * len * 0.5 + len * 0.02, top.x, top.y);
        ctx.fillStyle = i % 2 ? leaf : shade(leaf, 0.15);
        ctx.fill();
      }
      break;
    }
  }
}

/** A row of scenery trees with noise-driven clumps and clearings, drawn back to front. */
function treeRow(S: Scene, y0: number, y1: number, sMin: number, sMax: number, density: number, kinds: readonly TreeKind[], weights: readonly number[], leaf: string, hazeK: number, clump = 1): void {
  const items: { x: number; by: number; s: number; kind: TreeKind; c: string }[] = [];
  let x = -sMax;
  const off = S.rng.range(0, 100);
  while (x < S.w + sMax) {
    const s = S.rng.range(sMin, sMax);
    const d = S.noise.fbm(x / (S.B * 90 * clump) + off, y0 * 0.013, 2);
    if (d < density) {
      items.push({
        x: x + S.rng.range(-0.2, 0.2) * s, by: S.rng.range(y0, y1), s: s * (0.75 + 0.5 * clamp01((density - d) * 4)),
        kind: S.rng.weighted(kinds, weights), c: mix(shade(leaf, S.rng.range(-0.12, 0.1)), S.pal.haze, hazeK),
      });
    }
    x += s * S.rng.range(0.28, 0.55);
  }
  items.sort((a, b) => a.by - b.by);
  for (const it of items) sceneTree(S, it.kind, it.x, it.by, it.s, it.c);
}

/** Flat-topped buttes: sheer banded cliffs over spreading talus slopes, lit from the left. */
function mesas(S: Scene, baseY: number, count: number, color: string, hazeK: number): void {
  const { ctx, rng, w, pal, B } = S;
  for (let i = 0; i < count; i++) {
    const x = ((i + rng.range(0.15, 0.85)) / count) * w;
    const mw = rng.range(70, 140) * B, mh = rng.range(24, 44) * B;
    const tw = mw * rng.range(0.24, 0.34);
    const c = mix(color, pal.haze, hazeK);
    const top = baseY - mh, cliffY = top + mh * 0.48;
    ctx.beginPath();
    ctx.moveTo(x - mw * 0.66, baseY);
    ctx.quadraticCurveTo(x - tw * 1.2, baseY - mh * 0.3, x - tw * 1.08, cliffY);
    ctx.lineTo(x - tw * 1.02, top + mh * 0.07);
    ctx.lineTo(x - tw * 0.92, top);
    ctx.lineTo(x + tw * 0.94, top + B * 0.6);
    ctx.lineTo(x + tw * 1.03, top + mh * 0.09);
    ctx.lineTo(x + tw * 1.1, cliffY);
    ctx.quadraticCurveTo(x + tw * 1.25, baseY - mh * 0.3, x + mw * 0.7, baseY);
    ctx.closePath();
    const g = ctx.createLinearGradient(0, top, 0, baseY);
    g.addColorStop(0, shade(c, 0.06));
    g.addColorStop(0.5, c);
    g.addColorStop(1, mix(shade(c, 0.12), pal.haze, 0.35));
    ctx.fillStyle = g;
    ctx.fill();
    ctx.save();
    ctx.clip();
    // shadowed right side (cliff and talus)
    ctx.beginPath();
    ctx.moveTo(x + tw * 0.35, top);
    ctx.lineTo(x + tw * 1.3, top);
    ctx.lineTo(x + mw * 0.75, baseY + 1);
    ctx.lineTo(x + tw * 0.75, baseY + 1);
    ctx.quadraticCurveTo(x + tw * 0.55, cliffY, x + tw * 0.35, top);
    ctx.fillStyle = rgba(shade(c, -0.4), 0.5);
    ctx.fill();
    // rock bands across the cliff
    ctx.strokeStyle = rgba(shade(c, -0.35), 0.4);
    ctx.lineWidth = Math.max(1, B * 0.7);
    for (let k = 1; k < 4; k++) {
      const y = top + (cliffY - top) * (k / 4) + rng.range(-0.6, 0.6) * B;
      ctx.beginPath();
      ctx.moveTo(x - tw * 1.2, y);
      ctx.lineTo(x + tw * 1.2, y + rng.range(-0.6, 0.6) * B);
      ctx.stroke();
    }
    // erosion streaks down the talus
    ctx.strokeStyle = rgba(shade(c, -0.25), 0.3);
    for (let k = 0; k < 7; k++) {
      const sx = x + rng.range(-1.05, 1.05) * tw;
      ctx.beginPath();
      ctx.moveTo(sx, cliffY + rng.range(0, 3) * B);
      ctx.lineTo(sx + (sx - x) * rng.range(0.5, 1.1), baseY);
      ctx.stroke();
    }
    ctx.restore();
    // sunlit cap edge
    ctx.fillStyle = rgba(shade(c, 0.32), 0.8);
    ctx.fillRect(x - tw * 0.92, top - B * 0.4, tw * 1.8, Math.max(1, B * 1.1));
  }
}

/** Rows of dunes with sunlit windward slopes and shadowed lee faces. */
function duneRows(S: Scene, baseY: number, rows: number, color: string): void {
  const { ctx, rng, w, pal, B } = S;
  for (let layer = 0; layer < rows; layer++) {
    const c = mix(color, pal.haze, 0.45 - layer * 0.18);
    let x = -rng.range(0, 80) * B;
    const by = baseY + layer * 4 * B;
    while (x < w) {
      const dw = rng.range(110, 230) * B, dh = rng.range(8, 18) * B * (1 - layer * 0.15);
      const peak = x + dw * rng.range(0.4, 0.62);
      ctx.beginPath();
      ctx.moveTo(x, by);
      ctx.quadraticCurveTo(peak - dw * 0.2, by - dh * 1.05, peak, by - dh);
      ctx.quadraticCurveTo(peak + dw * 0.1, by - dh * 0.7, x + dw, by);
      ctx.closePath();
      const g = ctx.createLinearGradient(0, by - dh, 0, by);
      g.addColorStop(0, shade(c, 0.12));
      g.addColorStop(1, shade(c, -0.04));
      ctx.fillStyle = g;
      ctx.fill();
      // lee shadow
      ctx.beginPath();
      ctx.moveTo(peak, by - dh);
      ctx.quadraticCurveTo(peak + dw * 0.1, by - dh * 0.7, x + dw, by);
      ctx.quadraticCurveTo(peak + dw * 0.12, by - dh * 0.2, peak + dw * 0.02, by - dh * 0.6);
      ctx.closePath();
      ctx.fillStyle = rgba(shade(c, -0.3), 0.45);
      ctx.fill();
      // bright crest line
      ctx.beginPath();
      ctx.moveTo(peak - dw * 0.25, by - dh * 0.72);
      ctx.quadraticCurveTo(peak - dw * 0.1, by - dh * 1.02, peak, by - dh);
      ctx.strokeStyle = rgba('#fff8e6', 0.5);
      ctx.lineWidth = Math.max(1, B * 0.8);
      ctx.stroke();
      x += dw * rng.range(0.55, 0.85);
    }
  }
}

/** Volcano with a glowing crater, lava rivulets and a drifting smoke plume. */
function volcano(S: Scene, cx: number, baseY: number, H: number, hw: number, active: boolean): void {
  const { ctx, rng, pal, B } = S;
  const topW = hw * 0.15;
  const topY = baseY - H;
  ctx.beginPath();
  ctx.moveTo(cx - hw, baseY);
  ctx.quadraticCurveTo(cx - hw * 0.32, baseY - H * 0.52, cx - topW, topY);
  ctx.lineTo(cx - topW * 0.3, topY + H * 0.03);
  ctx.lineTo(cx + topW * 0.4, topY + H * 0.015);
  ctx.lineTo(cx + topW, topY + H * 0.02);
  ctx.quadraticCurveTo(cx + hw * 0.34, baseY - H * 0.5, cx + hw, baseY);
  ctx.closePath();
  const g = ctx.createLinearGradient(cx - hw, 0, cx + hw, 0);
  g.addColorStop(0, shade(pal.mtn, 0.18));
  g.addColorStop(0.45, pal.mtn);
  g.addColorStop(1, pal.mtnShadow);
  ctx.fillStyle = g;
  ctx.fill();
  ctx.save();
  ctx.clip();
  // red sky glow on the lit flank
  const rg = ctx.createLinearGradient(0, topY, 0, baseY);
  rg.addColorStop(0, 'rgba(255,120,60,0.18)');
  rg.addColorStop(1, 'rgba(255,90,40,0)');
  ctx.fillStyle = rg;
  ctx.fillRect(cx - hw, topY, hw * 2, H);
  // ridges
  ctx.strokeStyle = rgba(pal.mtnShadow, 0.5);
  ctx.lineWidth = Math.max(1, B * 0.8);
  for (let i = 0; i < 5; i++) {
    const sx = cx + rng.range(-0.8, 0.8) * topW;
    const q = jagged(rng, { x: sx, y: topY + H * 0.05 }, { x: cx + rng.range(-0.75, 0.75) * hw, y: baseY }, 5, H * 0.04);
    polyPath(ctx, q, false);
    ctx.stroke();
  }
  ctx.restore();
  if (active) {
    // lava rivulets: wide soft glow + hot core, tapering downhill
    for (let r = 0; r < 3; r++) {
      const sx = cx + (r - 1) * topW * 0.6;
      const ex = cx + (r - 1) * hw * rng.range(0.25, 0.45);
      const q = jagged(rng, { x: sx, y: topY + H * 0.03 }, { x: ex, y: baseY - H * rng.range(0.05, 0.3) }, 6, H * 0.035);
      for (const [wd, col] of [[3.2, 'rgba(255,90,30,0.28)'], [1.1, 'rgba(255,190,90,0.95)']] as const) {
        polyPath(ctx, q, false);
        ctx.strokeStyle = col;
        ctx.lineWidth = Math.max(1, wd * B);
        ctx.stroke();
      }
    }
    softBlob(ctx, cx, topY, hw * 0.45, hw * 0.3, '#ff8a3a', 0.55, true);
  }
  // smoke plume drifting to the right
  const puffs = active ? 7 : 4;
  for (let i = 0; i < puffs; i++) {
    const t = i / (puffs - 1);
    const px = cx + t * t * hw * 0.9, py = topY - t * H * 0.85 - 4 * B;
    const r = (8 + t * 26) * B;
    softBlob(ctx, px, py, r, r * 0.8, '#2a1c1e', 0.55 - t * 0.25);
    if (active) softBlob(ctx, px, py + r * 0.35, r * 0.8, r * 0.4, '#ff7a3a', 0.12 * (1 - t), true);
  }
}

// ----- far scenery (behind the ground plane) ------------------------------------------------------------------------

function paintFar(S: Scene): void {
  const { pal, hz, B, terrain, rng, w } = S;
  const band = (o: Partial<BandOpts>): BandOpts => ({
    lit: pal.mtn, shadow: pal.mtnShadow, snow: null, snowFrac: 0, haze: pal.skyLow, hazeK: 0.4,
    foot: pal.skyLow, footK: 0.5, sharp: 2, freq: 0.012, peakMin: 0.2, ...o,
  });
  switch (terrain) {
    case 'grass': {
      mountainBand(S, hz - 4 * B, 64 * B, band({ snow: pal.snow, snowFrac: 0.16, hazeK: 0.38, haze: mix(pal.skyLow, pal.skyMid, 0.5), sharp: 2.2 }));
      hills(S, hz - 2 * B, 26 * B, mix(pal.hill, pal.skyLow, 0.35), 0.006, 11, hz + 6 * B, 0.25);
      treeRow(S, hz - 12 * B, hz - 4 * B, 7 * B, 11 * B, 0.52, ['round', 'conifer'], [3, 1], pal.forest, 0.42);
      hills(S, hz + 2 * B, 14 * B, mix(pal.hill, pal.skyLow, 0.12), 0.01, 47, hz + 8 * B, 0.3);
      break;
    }
    case 'dirt': {
      mountainBand(S, hz - 2 * B, 40 * B, band({ hazeK: 0.45, sharp: 1.5, freq: 0.009 }));
      mesas(S, hz, Math.max(2, Math.round(w / (380 * B))), mix(pal.mtn, pal.hill, 0.5), 0.25);
      hills(S, hz + 2 * B, 14 * B, mix(pal.hill, pal.skyLow, 0.2), 0.008, 31, hz + 8 * B, 0.25);
      treeRow(S, hz - 6 * B, hz, 6 * B, 10 * B, 0.35, ['round', 'bush'], [1, 2], pal.forest, 0.3);
      break;
    }
    case 'sand': {
      mesas(S, hz - 4 * B, Math.max(1, Math.round(w / (520 * B))), pal.mtn, 0.5);
      hills(S, hz - 2 * B, 12 * B, mix(pal.hill, pal.skyLow, 0.45), 0.004, 19, hz + 8 * B, 0.2);
      duneRows(S, hz - 8 * B, 3, pal.hill);
      break;
    }
    case 'snow': {
      mountainBand(S, hz - 2 * B, 74 * B, band({ snow: pal.snow, snowFrac: 0.42, hazeK: 0.38, haze: mix(pal.skyLow, pal.skyMid, 0.5), sharp: 2.6, freq: 0.01 }));
      mountainBand(S, hz + 2 * B, 42 * B, band({ snow: pal.snow, snowFrac: 0.5, hazeK: 0.1, sharp: 2.2, freq: 0.016, footK: 0.35 }));
      hills(S, hz + 3 * B, 10 * B, pal.hill, 0.009, 63, hz + 8 * B, 0.35);
      treeRow(S, hz - 9 * B, hz - 3 * B, 8 * B, 13 * B, 0.5, ['snowpine'], [1], mix(pal.forest, pal.skyLow, 0.35), 0.25);
      break;
    }
    case 'swamp': {
      hills(S, hz - 6 * B, 16 * B, mix(pal.mtn, pal.skyLow, 0.35), 0.005, 23, hz + 6 * B, 0.12);
      treeRow(S, hz - 14 * B, hz - 8 * B, 14 * B, 22 * B, 0.55, ['willow', 'dead', 'round'], [2, 1, 1], mix(pal.forest, pal.skyLow, 0.6), 0.35);
      mist(S, hz - 12 * B, 16 * B, 0.5);
      treeRow(S, hz - 6 * B, hz - 1 * B, 16 * B, 26 * B, 0.48, ['willow', 'dead', 'round'], [2, 2, 1], mix(pal.forest, pal.skyLow, 0.3), 0.2);
      mist(S, hz - 4 * B, 14 * B, 0.45);
      break;
    }
    case 'rough': {
      mountainBand(S, hz - 3 * B, 70 * B, band({ hazeK: 0.4, sharp: 2.8, freq: 0.013 }));
      mountainBand(S, hz + 2 * B, 34 * B, band({ hazeK: 0.12, sharp: 2.4, freq: 0.02, footK: 0.3 }));
      hills(S, hz + 3 * B, 9 * B, pal.hill, 0.01, 77, hz + 8 * B, 0.22);
      break;
    }
    case 'lava': {
      const n = Math.max(2, Math.round(w / (420 * B)));
      for (let i = 0; i < n; i++) {
        const x = ((i + rng.range(0.25, 0.75)) / n) * w;
        volcano(S, x, hz - 2 * B, rng.range(52, 78) * B, rng.range(90, 130) * B, i % 2 === 0 || n === 1);
      }
      mountainBand(S, hz + 2 * B, 30 * B, band({ hazeK: 0.05, sharp: 2.6, freq: 0.018, foot: '#d0502a', footK: 0.55, haze: pal.skyMid }));
      // lava glow along the base of the ridges
      const lg = S.ctx.createLinearGradient(0, hz - 10 * B, 0, hz + 4 * B);
      lg.addColorStop(0, 'rgba(255,100,40,0)');
      lg.addColorStop(1, 'rgba(255,110,40,0.3)');
      S.ctx.fillStyle = lg;
      S.ctx.fillRect(0, hz - 10 * B, w, 14 * B);
      break;
    }
    case 'water': {
      // distant headlands across the bay
      mountainBand(S, hz - 1 * B, 30 * B, band({ hazeK: 0.5, sharp: 1.4, freq: 0.007, peakMin: 0.05 }));
      break;
    }
  }
}

function mist(S: Scene, y: number, hgt: number, a: number): void {
  const g = S.ctx.createLinearGradient(0, y - hgt / 2, 0, y + hgt / 2);
  g.addColorStop(0, rgba(S.pal.haze, 0));
  g.addColorStop(0.55, rgba(S.pal.haze, a));
  g.addColorStop(1, rgba(S.pal.haze, 0));
  S.ctx.fillStyle = g;
  S.ctx.fillRect(0, y - hgt / 2, S.w, hgt);
}

// ----- near scenery (stands on the far edge of the field) -------------------------------------------------------------

function paintNear(S: Scene): void {
  const { pal, hz, B, terrain } = S;
  switch (terrain) {
    case 'grass':
      treeRow(S, hz - 1 * B, hz + 3 * B, 14 * B, 24 * B, 0.64, ['round', 'poplar', 'conifer', 'bush'], [5, 1, 1, 2], pal.forest, 0.1, 1.4);
      break;
    case 'dirt':
      treeRow(S, hz, hz + 4 * B, 12 * B, 20 * B, 0.3, ['round', 'bush', 'dead'], [2, 3, 1], shade(pal.forest, 0.05), 0.1, 1.6);
      break;
    case 'sand':
      treeRow(S, hz + 1 * B, hz + 4 * B, 14 * B, 24 * B, 0.22, ['palm', 'bush'], [2, 3], pal.forest, 0.1, 2);
      break;
    case 'snow':
      treeRow(S, hz - 2 * B, hz + 3 * B, 14 * B, 26 * B, 0.52, ['snowpine'], [1], pal.forest, 0.08, 1.3);
      break;
    case 'swamp':
      treeRow(S, hz + 0 * B, hz + 4 * B, 18 * B, 30 * B, 0.4, ['willow', 'dead', 'bush'], [3, 1, 2], pal.forest, 0.08, 1.5);
      break;
    case 'rough':
      treeRow(S, hz + 1 * B, hz + 4 * B, 8 * B, 14 * B, 0.32, ['bush', 'dead', 'conifer'], [3, 1, 1], pal.forest, 0.1, 1.5);
      break;
    case 'lava':
      treeRow(S, hz + 1 * B, hz + 4 * B, 12 * B, 22 * B, 0.3, ['dead'], [1], '#140c0c', 0.05, 1.5);
      break;
    case 'water':
      sea(S);
      break;
  }
}

/** Open sea from the horizon down to a sandy shoreline, with waves, glints and foam. */
function sea(S: Scene): void {
  const { ctx, w, hz, B, noise, rng } = S;
  const shoreY = (x: number): number => hz + (22 + noise.fbm(x * 0.004 / B, 3.3, 3) * 22) * B;
  const step = Math.max(2, Math.round(w / 260));
  ctx.beginPath();
  ctx.moveTo(-2, hz - 1);
  for (let x = -2; x <= w + step; x += step) ctx.lineTo(x, shoreY(x));
  ctx.lineTo(w + step, hz - 1);
  ctx.closePath();
  const g = ctx.createLinearGradient(0, hz - 1, 0, hz + 34 * B);
  g.addColorStop(0, '#5f9cc0');
  g.addColorStop(0.35, '#2f78a8');
  g.addColorStop(0.75, '#3a96b4');
  g.addColorStop(1, '#7ccfc6');
  ctx.fillStyle = g;
  ctx.fill();
  ctx.save();
  ctx.clip();
  // sky reflection near the horizon
  const rg = ctx.createLinearGradient(0, hz - 1, 0, hz + 6 * B);
  rg.addColorStop(0, rgba(S.pal.skyLow, 0.6));
  rg.addColorStop(1, rgba(S.pal.skyLow, 0));
  ctx.fillStyle = rg;
  ctx.fillRect(0, hz - 1, w, 7 * B);
  // wave crests: short light dashes over darker troughs, larger toward the shore
  for (let i = 0; i < 260 * (w / 1000); i++) {
    const d = Math.pow(rng.next(), 0.8);
    const y = hz + 1 + d * 32 * B;
    const x = rng.next() * w;
    const len = (3 + d * 10) * B * rng.range(0.6, 1.3);
    ctx.strokeStyle = rgba('#1f5e88', 0.25);
    ctx.lineWidth = Math.max(1, (0.6 + d) * B * 0.6);
    ctx.beginPath(); ctx.moveTo(x - len, y + B * 0.8); ctx.quadraticCurveTo(x, y - B * 0.2, x + len, y + B * 0.8); ctx.stroke();
    ctx.strokeStyle = rgba('#e8fbff', 0.18 + d * 0.3);
    ctx.lineWidth = Math.max(1, (0.4 + d * 0.8) * B * 0.5);
    ctx.beginPath(); ctx.moveTo(x - len * 0.7, y); ctx.quadraticCurveTo(x, y - B * 0.9, x + len * 0.7, y); ctx.stroke();
  }
  // sun glitter path under the sun (top-left)
  for (let i = 0; i < 70; i++) {
    const y = hz + Math.pow(rng.next(), 1.4) * 20 * B;
    const x = w * 0.13 + (rng.next() - 0.5) * w * (0.06 + (y - hz) / (60 * B) * 0.12);
    softBlob(ctx, x, y, 4 * B, 0.8 * B, '#fff8e0', 0.5, true);
  }
  ctx.restore();
  // wet sand band and foam lines along the shore
  ctx.beginPath();
  for (let x = -2; x <= w + step; x += step) (x <= -2 ? ctx.moveTo(x, shoreY(x)) : ctx.lineTo(x, shoreY(x)));
  for (let x = w + step; x >= -2; x -= step) ctx.lineTo(x, shoreY(x) + 7 * B);
  ctx.closePath();
  const wg = ctx.createLinearGradient(0, hz + 16 * B, 0, hz + 40 * B);
  wg.addColorStop(0, rgba(shade(S.pal.g0, -0.25), 0.5));
  wg.addColorStop(1, rgba(shade(S.pal.g0, -0.25), 0.25));
  ctx.fillStyle = wg;
  ctx.fill();
  for (const [dy, a, wd] of [[0, 0.85, 1.6], [-3.2, 0.4, 1], [2.6, 0.3, 0.8]] as const) {
    ctx.beginPath();
    for (let x = -2; x <= w + step; x += step) {
      const y = shoreY(x) + dy * B + Math.sin(x * 0.045 / B + dy) * 0.8 * B;
      if (x <= -2) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    }
    ctx.strokeStyle = rgba('#ffffff', a);
    ctx.lineWidth = Math.max(1, wd * B);
    ctx.stroke();
  }
}

function horizonHaze(S: Scene): void {
  const { ctx, hz, B, pal, w, terrain } = S;
  const top = hz - 5 * B, bot = hz + (terrain === 'water' ? 3 : 12) * B;
  const g = ctx.createLinearGradient(0, top, 0, bot);
  g.addColorStop(0, rgba(pal.haze, 0));
  g.addColorStop(0.45, rgba(pal.haze, terrain === 'swamp' ? 0.5 : 0.28));
  g.addColorStop(1, rgba(pal.haze, 0));
  ctx.fillStyle = g;
  ctx.fillRect(0, top, w, bot - top);
}

// ----- ground ----------------------------------------------------------------------------------------------------

function paintGround(S: Scene, seed: number): void {
  const { ctx, terrain, pal, w, h, hz } = S;
  const res = 3;
  const gw = Math.ceil(w / res), gh = Math.ceil((h - hz) / res) + 1;
  const [gc, gctx] = makeCanvas(gw, gh);
  const img = gctx.createImageData(gw, gh);
  const d = img.data;
  const n1 = new ValueNoise(hashSeed('g1', terrain, seed));
  const n2 = new ValueNoise(hashSeed('g2', terrain, seed));
  const c0 = hexToRgb(pal.g0), c1 = hexToRgb(pal.g1), c2 = hexToRgb(pal.g2), cp = hexToRgb(pal.patch), ch = hexToRgb(pal.haze);
  const scale = 1000 / Math.min(w, h * 1.7);
  const lava = terrain === 'lava', snow = terrain === 'snow', swamp = terrain === 'swamp';
  for (let y = 0; y < gh; y++) {
    const depth = Math.min(1, (y * res) / Math.max(1, h - hz)); // 0 at the horizon .. 1 at the bottom
    const persp = 0.25 + 0.75 * depth;
    const v = 7 / (depth + 0.16);
    const haze = Math.pow(1 - depth, 4) * 0.42;
    for (let x = 0; x < gw; x++) {
      const px = (x * res - w / 2) * scale;
      const uu = px / (persp * 130);
      const n = n1.fbm(uu + 50, v * 0.55, 4);
      const m = n2.fbm(uu * 0.45 + 9, v * 0.22, 3);
      // gentle tonal variation around the mid tone (low contrast keeps the hex grid readable)
      const t = clamp01(0.5 + (n - 0.5) * 1.5);
      let r: number, g: number, b: number;
      if (t < 0.5) {
        const k = t * 2;
        r = c0[0] + (c1[0] - c0[0]) * k; g = c0[1] + (c1[1] - c0[1]) * k; b = c0[2] + (c1[2] - c0[2]) * k;
      } else {
        const k = (t - 0.5) * 2;
        r = c1[0] + (c2[0] - c1[0]) * k; g = c1[1] + (c2[1] - c1[1]) * k; b = c1[2] + (c2[2] - c1[2]) * k;
      }
      // broad color patches (dry grass, moss, mud, gravel...)
      const pk = clamp01((m - 0.54) * 3.2) * 0.45;
      r += (cp[0] - r) * pk; g += (cp[1] - g) * pk; b += (cp[2] - b) * pk;
      if (swamp) {
        const wet = clamp01((0.42 - m) * 4) * 0.45;
        r *= 1 - wet * 0.42; g *= 1 - wet * 0.3; b *= 1 - wet * 0.15;
      }
      if (snow) {
        const tr = Math.max(0, 0.46 - n) * 0.55;
        r -= 34 * tr; g -= 16 * tr;
      }
      if (lava) {
        // faint warm glow in the low places of the crust
        const ridgeV = 1 - Math.abs(m * 2 - 1);
        const glowK = clamp01((ridgeV - 0.93) / 0.07) * 0.5;
        r += (200 - r) * glowK * 0.5; g += (70 - g) * glowK * 0.3; b += (30 - b) * glowK * 0.2;
      }
      r += (ch[0] - r) * haze; g += (ch[1] - g) * haze; b += (ch[2] - b) * haze;
      const i = (y * gw + x) * 4;
      d[i] = r; d[i + 1] = g; d[i + 2] = b; d[i + 3] = 255;
    }
  }
  gctx.putImageData(img, 0, 0);
  ctx.save();
  ctx.imageSmoothingEnabled = true;
  ctx.imageSmoothingQuality = 'high';
  ctx.drawImage(gc, 0, 0, gw, gh, 0, hz, gw * res, gh * res);
  ctx.restore();
}

/** Painterly ground: many soft, perspective-scaled dabs and short strokes in neighboring tones. */
function paintDabs(S: Scene): void {
  const { ctx, terrain, pal, w, h, hz, u, rng } = S;
  const gh = h - hz;
  const area = (w * gh) / (u * u * 1e4); // dabs per 100x100 reference px
  const cols = pal.dabs;
  const flatK = terrain === 'snow' || terrain === 'sand' || terrain === 'water' ? 0.24 : 0.32;
  // broad soft color dabs
  for (let i = 0; i < area * 9; i++) {
    const depth = Math.pow(rng.next(), 0.8);
    const y = hz + depth * gh, x = rng.next() * w;
    const s = (0.25 + 0.75 * depth) * u;
    const rx = rng.range(10, 30) * s;
    ctx.globalAlpha = rng.range(0.04, 0.09);
    ctx.fillStyle = cols[rng.int(0, cols.length - 1)];
    ctx.beginPath();
    ctx.ellipse(x, y, rx, rx * flatK * rng.range(0.7, 1.3), rng.range(-0.12, 0.12), 0, TAU);
    ctx.fill();
  }
  // short directional strokes
  const n = area * (terrain === 'grass' || terrain === 'swamp' ? 34 : terrain === 'lava' ? 10 : 18);
  for (let i = 0; i < n; i++) {
    const depth = Math.pow(rng.next(), 0.75);
    const y = hz + depth * gh, x = rng.next() * w;
    const s = (0.25 + 0.75 * depth) * u;
    const c = cols[rng.int(0, cols.length - 1)];
    ctx.globalAlpha = rng.range(0.14, 0.3);
    ctx.strokeStyle = c;
    switch (terrain) {
      case 'grass':
      case 'swamp': {
        // grass blades leaning slightly with the wind
        const len = rng.range(3, 7) * s, lean = rng.range(-0.25, 0.45) * len;
        ctx.lineWidth = Math.max(0.7, 1.1 * s);
        ctx.beginPath();
        ctx.moveTo(x, y);
        ctx.quadraticCurveTo(x + lean * 0.2, y - len * 0.6, x + lean, y - len);
        ctx.stroke();
        break;
      }
      case 'sand':
      case 'water':
      case 'snow': {
        // wind ripples: shallow arcs
        const len = rng.range(6, 16) * s;
        ctx.lineWidth = Math.max(0.7, 1 * s);
        ctx.beginPath();
        ctx.moveTo(x - len, y);
        ctx.quadraticCurveTo(x, y - len * 0.16, x + len, y + len * 0.04);
        ctx.stroke();
        break;
      }
      default: {
        // smudges and grit
        const len = rng.range(3, 9) * s;
        ctx.lineWidth = Math.max(0.7, rng.range(0.8, 1.8) * s);
        ctx.beginPath();
        ctx.moveTo(x - len / 2, y);
        ctx.lineTo(x + len / 2, y + rng.range(-0.3, 0.3) * s);
        ctx.stroke();
      }
    }
  }
  ctx.globalAlpha = 1;
}

/** Sun pools and drifting cloud shadows: broad, very soft value shifts. */
function paintLight(S: Scene): void {
  const { ctx, w, h, hz, rng, terrain } = S;
  const gh = h - hz;
  if (terrain === 'lava') {
    // heat glow pooling in a few low areas
    for (let i = 0; i < 4; i++) softBlob(ctx, rng.range(0.05, 0.95) * w, hz + rng.range(0.2, 0.95) * gh, rng.range(0.12, 0.25) * w, rng.range(0.04, 0.08) * h, '#ff5a20', 0.07, true);
    return;
  }
  for (let i = 0; i < 3; i++) {
    softBlob(ctx, rng.range(0.05, 0.95) * w, hz + rng.range(0.15, 0.9) * gh, rng.range(0.18, 0.32) * w, rng.range(0.05, 0.1) * h, '#2a2a40', terrain === 'snow' ? 0.06 : 0.08);
  }
  for (let i = 0; i < 3; i++) {
    softBlob(ctx, rng.range(0.0, 0.7) * w, hz + rng.range(0.1, 0.7) * gh, rng.range(0.16, 0.3) * w, rng.range(0.05, 0.09) * h, '#fff2c8', terrain === 'snow' ? 0.08 : 0.1, true);
  }
}

// ----- decor ---------------------------------------------------------------------------------------------------

interface Decor { x: number; y: number; s: number; kind: string; r: number; }

function paintDecor(S: Scene): void {
  const { ctx, terrain, pal, w, h, hz, u, rng } = S;
  const items: Decor[] = [];
  const area = (w * (h - hz)) / (1000 * 600 * u * u * 0.6);
  const add = (kind: string, count: number, minDepth = 0.04): void => {
    for (let i = 0; i < count * area; i++) {
      const depth = minDepth + (1 - minDepth) * Math.pow(rng.next(), 0.8);
      items.push({ x: rng.next() * w, y: hz + depth * (h - hz), s: (0.3 + 0.7 * depth) * u, kind, r: rng.next() });
    }
  };
  switch (terrain) {
    case 'grass': add('tuft', 120); add('flowers', 26); add('stone', 12); add('clover', 24); break;
    case 'dirt': add('pebble', 80); add('drytuft', 50); add('stone', 14); add('crack', 12); break;
    case 'sand': add('pebble', 34); add('drytuft', 16); add('shell', 8); add('stone', 8); break;
    case 'snow': add('drift', 34); add('ice', 10); add('stone', 10); add('twig', 12); add('sparkle', 60); break;
    case 'swamp': add('puddle', 20); add('reed', 34); add('tuft', 60); add('lily', 10); break;
    case 'rough': add('pebble', 110); add('stone', 26); add('drytuft', 34); add('crack', 16); break;
    case 'lava': add('lavacrack', 10); add('pebble', 50); add('ember', 26); add('stone', 12); break;
    case 'water': add('pebble', 34); add('shell', 16); add('tuft', 30, 0.45); add('stone', 8); break;
  }
  // flat things (puddles, cracks) first, then upright things back to front
  items.sort((a, b) => (flat(a.kind) === flat(b.kind) ? a.y - b.y : flat(a.kind) ? -1 : 1));
  for (const it of items) drawDecor(ctx, it, pal, terrain);
}

function flat(kind: string): boolean {
  return kind === 'puddle' || kind === 'crack' || kind === 'lavacrack' || kind === 'drift' || kind === 'ice' || kind === 'lily' || kind === 'clover';
}

function drawDecor(ctx: Ctx, it: Decor, pal: Pal, terrain: TerrainId): void {
  const { x, y, s, r } = it;
  ctx.save();
  ctx.lineCap = 'round';
  ctx.lineJoin = 'round';
  switch (it.kind) {
    case 'tuft':
    case 'drytuft': {
      const c = it.kind === 'tuft' ? shade(pal.tuft, (r - 0.5) * 0.3) : mix(pal.tuft, '#c8b070', 0.35 + r * 0.3);
      const n = 5 + Math.floor(r * 5);
      ctx.globalAlpha = 0.85;
      for (let i = 0; i < n; i++) {
        const u = i / (n - 1) - 0.5;
        const a = -Math.PI / 2 + u * 1.5 + Math.sin(i * 7.1 + r * 20) * 0.12;
        const len = (6 + ((i * 37 + r * 50) % 6)) * s * (1 - Math.abs(u) * 0.5);
        ctx.strokeStyle = i % 2 ? c : shade(c, 0.22);
        ctx.lineWidth = Math.max(0.7, 1.4 * s);
        const bx = x + u * 3 * s;
        ctx.beginPath();
        ctx.moveTo(bx, y);
        ctx.quadraticCurveTo(bx + Math.cos(a) * len * 0.3, y + Math.sin(a) * len * 0.65, bx + Math.cos(a) * len, y + Math.sin(a) * len);
        ctx.stroke();
      }
      break;
    }
    case 'flowers': {
      const cols = ['#f6f2e4', '#f4d24c', '#ec8fa6', '#bba4ec', '#f6f2e4'];
      const c = cols[Math.floor(r * cols.length)];
      const n = 3 + Math.floor(r * 4);
      for (let k = 0; k < n; k++) {
        const fx = x + Math.sin(k * 2.4 + r * 9) * 6 * s, fy = y + Math.cos(k * 1.7 + r * 5) * 2 * s;
        ctx.strokeStyle = shade(pal.tuft, 0.1);
        ctx.lineWidth = Math.max(0.6, 0.8 * s);
        ctx.beginPath(); ctx.moveTo(fx, fy); ctx.lineTo(fx + 0.6 * s, fy - 5 * s); ctx.stroke();
        ctx.fillStyle = shade(c, -0.25);
        disc(ctx, fx + 0.9 * s, fy - 4.6 * s, 1.7 * s); ctx.fill();
        ctx.fillStyle = c;
        disc(ctx, fx + 0.6 * s, fy - 5.1 * s, 1.5 * s); ctx.fill();
      }
      break;
    }
    case 'clover': {
      ctx.fillStyle = rgba(shade(pal.g2, 0.12), 0.35);
      for (let k = 0; k < 6; k++) {
        ctx.beginPath(); ctx.ellipse(x + (k % 3) * 4 * s, y + Math.floor(k / 3) * 2.5 * s, 2.4 * s, 1.3 * s, 0, 0, TAU); ctx.fill();
      }
      break;
    }
    case 'pebble':
    case 'stone': {
      const big = it.kind === 'stone';
      const rx = (big ? 5 + r * 6 : 1.5 + r * 2.5) * s, ry = rx * 0.6;
      const c = shade(pal.stone, (r - 0.5) * 0.3);
      ctx.fillStyle = 'rgba(0,0,0,0.2)';
      ctx.beginPath(); ctx.ellipse(x + rx * 0.3, y + ry * 0.35, rx * 1.05, ry * 0.7, 0, 0, TAU); ctx.fill();
      const g = ctx.createRadialGradient(x - rx * 0.35, y - ry * 0.6, 0, x, y - ry * 0.2, rx * 1.1);
      g.addColorStop(0, shade(c, 0.3));
      g.addColorStop(1, shade(c, -0.25));
      ctx.fillStyle = g;
      ctx.beginPath(); ctx.ellipse(x, y - ry * 0.3, rx, ry, 0, 0, TAU); ctx.fill();
      if (big) {
        ctx.strokeStyle = rgba(shade(c, -0.5), 0.5);
        ctx.lineWidth = Math.max(0.6, 0.8 * s);
        ctx.stroke();
        if (terrain === 'snow') {
          ctx.fillStyle = 'rgba(255,255,255,0.9)';
          ctx.beginPath(); ctx.ellipse(x - rx * 0.1, y - ry * 0.75, rx * 0.75, ry * 0.4, 0, Math.PI, TAU); ctx.fill();
        } else if (terrain === 'grass' || terrain === 'swamp') {
          ctx.fillStyle = rgba('#6f8a3a', 0.55);
          ctx.beginPath(); ctx.ellipse(x - rx * 0.3, y - ry * 0.7, rx * 0.4, ry * 0.25, -0.2, 0, TAU); ctx.fill();
        }
      }
      break;
    }
    case 'crack': {
      const len = (14 + r * 22) * s;
      const pts: [number, number][] = [[x - len / 2, y]];
      for (let k = 1; k <= 5; k++) pts.push([x - len / 2 + (len * k) / 5, y + Math.sin(k * 2.3 + r * 9) * 2.2 * s]);
      ctx.strokeStyle = rgba(shade(pal.g0, -0.45), 0.45);
      ctx.lineWidth = Math.max(0.6, 1.1 * s);
      linePts(ctx, pts); ctx.stroke();
      ctx.strokeStyle = rgba(shade(pal.g2, 0.2), 0.3);
      ctx.translate(0, 1.2 * s);
      linePts(ctx, pts); ctx.stroke();
      break;
    }
    case 'lavacrack': {
      // an irregular fissure in the cooled crust: dark rim, soft glow and a thin hot core that taper
      // toward the ends, plus a couple of short side branches
      const rr = new Rng(Math.floor(r * 1e9));
      const len = (34 + r * 44) * s;
      const main = fissure(rr, x, y, len);
      const parts: [number, number][][] = [main];
      for (let b = 0; b < 2; b++) {
        const at = main[2 + rr.int(0, main.length - 5)];
        parts.push(fissure(rr, at[0] + len * 0.12, at[1] + rr.range(-2, 2) * s, len * rr.range(0.25, 0.4)));
      }
      parts.forEach((pts, i) => taper(ctx, pts, (i ? 2.6 : 4) * s, 'rgba(12,7,6,0.6)'));
      ctx.globalCompositeOperation = 'lighter';
      parts.forEach((pts, i) => {
        taper(ctx, pts, (i ? 4 : 6.5) * s, 'rgba(255,80,20,0.16)');
        taper(ctx, pts, (i ? 0.9 : 1.5) * s, 'rgba(255,175,80,0.85)');
      });
      break;
    }
    case 'ember': {
      softBlob(ctx, x, y, 4 * s, 4 * s, '#ffb050', 0.8, true);
      break;
    }
    case 'sparkle': {
      ctx.fillStyle = 'rgba(255,255,255,0.75)';
      disc(ctx, x, y, Math.max(0.5, 0.7 * s)); ctx.fill();
      break;
    }
    case 'drift': {
      const rx = (16 + r * 26) * s, ry = rx * 0.22;
      const g = ctx.createLinearGradient(x, y - ry, x, y + ry);
      g.addColorStop(0, 'rgba(255,255,255,0.8)');
      g.addColorStop(1, 'rgba(176,196,222,0.45)');
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.moveTo(x - rx, y + ry * 0.5);
      ctx.quadraticCurveTo(x - rx * 0.3, y - ry * 1.6, x + rx * 0.2, y - ry * 0.8);
      ctx.quadraticCurveTo(x + rx * 0.7, y - ry * 0.2, x + rx, y + ry * 0.5);
      ctx.closePath();
      ctx.fill();
      ctx.strokeStyle = 'rgba(150,175,210,0.35)';
      ctx.lineWidth = Math.max(0.6, 0.8 * s);
      ctx.beginPath(); ctx.moveTo(x + rx * 0.2, y - ry * 0.8); ctx.quadraticCurveTo(x + rx * 0.7, y - ry * 0.2, x + rx, y + ry * 0.5); ctx.stroke();
      break;
    }
    case 'ice': {
      const rx = (10 + r * 16) * s, ry = rx * 0.3;
      ctx.fillStyle = 'rgba(170,215,240,0.4)';
      ctx.beginPath(); ctx.ellipse(x, y, rx, ry, 0, 0, TAU); ctx.fill();
      ctx.strokeStyle = 'rgba(255,255,255,0.65)';
      ctx.lineWidth = Math.max(0.6, s);
      ctx.beginPath(); ctx.moveTo(x - rx * 0.5, y - ry * 0.2); ctx.lineTo(x - rx * 0.1, y - ry * 0.4); ctx.stroke();
      break;
    }
    case 'twig': {
      ctx.strokeStyle = 'rgba(80,60,40,0.65)';
      ctx.lineWidth = Math.max(0.6, 1.1 * s);
      ctx.beginPath(); ctx.moveTo(x, y); ctx.lineTo(x + 6 * s, y - 7 * s); ctx.moveTo(x + 3 * s, y - 3.5 * s); ctx.lineTo(x + 7 * s, y - 4 * s); ctx.stroke();
      break;
    }
    case 'puddle': {
      const rx = (16 + r * 30) * s, ry = rx * 0.28;
      ctx.fillStyle = 'rgba(30,40,30,0.22)';
      ctx.beginPath(); ctx.ellipse(x + 1.5 * s, y + 1.5 * s, rx * 1.04, ry * 1.1, 0, 0, TAU); ctx.fill();
      const g = ctx.createLinearGradient(x, y - ry, x, y + ry);
      g.addColorStop(0, '#6a8a80');
      g.addColorStop(1, '#2e4038');
      ctx.fillStyle = g;
      ctx.beginPath(); ctx.ellipse(x, y, rx, ry, 0, 0, TAU); ctx.fill();
      ctx.strokeStyle = 'rgba(210,228,210,0.35)';
      ctx.lineWidth = Math.max(0.6, s);
      ctx.beginPath(); ctx.ellipse(x - rx * 0.2, y - ry * 0.3, rx * 0.4, ry * 0.25, 0, Math.PI * 1.1, Math.PI * 1.9); ctx.stroke();
      break;
    }
    case 'lily': {
      ctx.fillStyle = rgba('#6f9a4a', 0.75);
      ctx.beginPath(); ctx.ellipse(x, y, 4 * s, 1.8 * s, 0, 0.3, TAU - 0.1); ctx.lineTo(x, y); ctx.fill();
      if (r > 0.6) { ctx.fillStyle = '#f0c8d8'; disc(ctx, x + s, y - s, 1.4 * s); ctx.fill(); }
      break;
    }
    case 'reed': {
      const n = 3 + Math.floor(r * 3);
      for (let i = 0; i < n; i++) {
        const hgt = (14 + ((i * 13 + r * 40) % 10)) * s, bx = x + (i - n / 2) * 2 * s;
        ctx.strokeStyle = shade('#6d7a3a', (i % 2) * 0.15);
        ctx.lineWidth = Math.max(0.7, 1.2 * s);
        ctx.beginPath(); ctx.moveTo(bx, y); ctx.quadraticCurveTo(bx + 1.5 * s, y - hgt * 0.6, bx + (i - n / 2) * 1.2 * s, y - hgt); ctx.stroke();
        if (i % 2 === 0) {
          ctx.fillStyle = '#5a3e26';
          ctx.beginPath(); ctx.ellipse(bx + (i - n / 2) * 1.1 * s, y - hgt + 3 * s, 1.3 * s, 3 * s, 0.1, 0, TAU); ctx.fill();
        }
      }
      break;
    }
    case 'shell': {
      ctx.fillStyle = r > 0.5 ? '#f2e2d0' : '#e8c0b0';
      ctx.beginPath(); ctx.moveTo(x - 2.5 * s, y); ctx.quadraticCurveTo(x, y - 4 * s, x + 2.5 * s, y); ctx.closePath(); ctx.fill();
      ctx.strokeStyle = 'rgba(120,90,70,0.6)';
      ctx.lineWidth = Math.max(0.5, 0.6 * s);
      ctx.stroke();
      break;
    }
  }
  ctx.restore();
}

/** Random-walk crack line, mostly horizontal (flattened by perspective). */
function fissure(rng: Rng, x: number, y: number, len: number): [number, number][] {
  const n = 7 + rng.int(0, 4);
  const step = len / n;
  let a = rng.range(-0.35, 0.35);
  let px = x - len / 2, py = y;
  const pts: [number, number][] = [];
  for (let i = 0; i <= n; i++) {
    pts.push([px, py]);
    a = Math.max(-1.1, Math.min(1.1, a + rng.range(-0.8, 0.8)));
    px += Math.cos(a) * step;
    py += Math.sin(a) * step * 0.38;
  }
  return pts;
}

/** Stroke a polyline whose width swells in the middle and tapers at both ends. */
function taper(ctx: Ctx, pts: [number, number][], wMax: number, color: string): void {
  ctx.strokeStyle = color;
  for (let i = 0; i < pts.length - 1; i++) {
    const t = (i + 0.5) / (pts.length - 1);
    ctx.lineWidth = Math.max(0.5, wMax * (0.2 + 0.8 * Math.sin(Math.PI * t)));
    ctx.beginPath();
    ctx.moveTo(pts[i][0], pts[i][1]);
    ctx.lineTo(pts[i + 1][0], pts[i + 1][1]);
    ctx.stroke();
  }
}

function linePts(ctx: Ctx, pts: [number, number][]): void {
  ctx.beginPath();
  pts.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
}

// ----- framing props along the left/right edges --------------------------------------------------------------------

/** Larger props hugging the side edges (outside the usual hex grid area), cut off by the frame. */
function paintFraming(S: Scene): void {
  const { w, h, hz, rng, terrain } = S;
  const gh = h - hz;
  const props: { x: number; y: number; s: number; kind: string }[] = [];
  for (const side of [-1, 1]) {
    const n = 3 + rng.int(0, 2);
    for (let i = 0; i < n; i++) {
      const depth = 0.12 + (i / (n - 1 || 1)) * 0.85 + rng.range(-0.05, 0.05);
      const y = hz + clamp01(depth) * gh;
      const s = (0.45 + 0.55 * depth) * h * 0.1 * rng.range(0.8, 1.2);
      const edge = side < 0 ? rng.range(-0.4, 0.5) * s : w - rng.range(-0.4, 0.5) * s;
      props.push({ x: edge, y, s, kind: rng.next() < 0.55 ? 'bush' : 'rock' });
    }
  }
  props.sort((a, b) => a.y - b.y);
  for (const p of props) framingProp(S, p.kind, p.x, p.y, p.s, terrain);
}

function framingProp(S: Scene, kind: string, x: number, y: number, s: number, terrain: TerrainId): void {
  const { ctx, pal, rng } = S;
  softBlob(ctx, x + s * 0.15, y + s * 0.05, s * 0.75, s * 0.2, '#0a0814', 0.35);
  const rocky = kind === 'rock' || terrain === 'lava' || terrain === 'snow' && rng.next() < 0.5;
  if (rocky) {
    const base = terrain === 'lava' ? '#2e2624' : terrain === 'sand' ? '#b89464' : terrain === 'snow' ? '#7a8494' : pal.stone;
    const blobs: [number, number, number, number][] = [[-0.15, -0.28, 0.42, 0.3], [0.25, -0.18, 0.3, 0.2], [-0.45, -0.1, 0.22, 0.14]];
    for (const [bx, by, rx, ry] of blobs) {
      const cx = x + bx * s, cy = y + by * s;
      const pts: Pt[] = [];
      for (let i = 0; i < 8; i++) {
        const a = (i / 8) * TAU, k = 0.82 + rng.next() * 0.28, yy = Math.sin(a) > 0.3 ? 0.5 : 1;
        pts.push({ x: cx + Math.cos(a) * rx * s * k, y: cy + Math.sin(a) * ry * s * k * yy });
      }
      polyPath(ctx, pts);
      const g = ctx.createRadialGradient(cx - rx * s * 0.4, cy - ry * s * 0.6, 0, cx, cy, rx * s * 1.2);
      g.addColorStop(0, shade(base, 0.3));
      g.addColorStop(0.5, base);
      g.addColorStop(1, shade(base, -0.35));
      ctx.fillStyle = g;
      ctx.fill();
      ctx.strokeStyle = rgba(shade(base, -0.55), 0.7);
      ctx.lineWidth = Math.max(1, s * 0.02);
      ctx.stroke();
      if (terrain === 'snow') {
        ctx.save(); ctx.clip();
        ctx.fillStyle = 'rgba(248,251,255,0.95)';
        ctx.beginPath(); ctx.ellipse(cx - rx * s * 0.1, cy - ry * s * 0.9, rx * s * 0.95, ry * s * 0.55, 0, 0, TAU); ctx.fill();
        ctx.restore();
      } else if (terrain === 'lava') {
        ctx.save(); ctx.globalCompositeOperation = 'lighter';
        ctx.strokeStyle = 'rgba(255,140,50,0.7)'; ctx.lineWidth = Math.max(1, s * 0.015);
        ctx.beginPath(); ctx.moveTo(cx - rx * s * 0.5, cy); ctx.lineTo(cx, cy + ry * s * 0.2); ctx.lineTo(cx + rx * s * 0.4, cy - ry * s * 0.1); ctx.stroke();
        ctx.restore();
      } else if (terrain === 'grass' || terrain === 'swamp') {
        ctx.save(); ctx.clip();
        softBlob(ctx, cx - rx * s * 0.3, cy - ry * s * 0.8, rx * s * 0.6, ry * s * 0.4, '#6f9a3a', 0.6);
        ctx.restore();
      }
    }
    return;
  }
  // leafy (or dry / snowy) bush
  const leaf = terrain === 'sand' || terrain === 'dirt' || terrain === 'rough' ? mix(pal.tuft, '#8a7a40', 0.3)
    : terrain === 'swamp' ? '#4a5a30' : terrain === 'water' ? '#5a8a44' : terrain === 'snow' ? '#3e5a48' : '#4a7f36';
  const blobs: [number, number, number][] = [];
  for (let i = 0; i < 7; i++) blobs.push([x + rng.range(-0.5, 0.5) * s, y - s * rng.range(0.12, 0.45), s * rng.range(0.18, 0.3)]);
  blobs.sort((a, b) => a[1] - b[1]);
  ctx.fillStyle = shade(leaf, -0.32);
  for (const [bx, by, r] of blobs) { disc(ctx, bx + r * 0.15, by + r * 0.2, r); ctx.fill(); }
  for (const [bx, by, r] of blobs) {
    const g = ctx.createRadialGradient(bx - r * 0.45, by - r * 0.5, r * 0.1, bx, by, r);
    g.addColorStop(0, shade(leaf, 0.3));
    g.addColorStop(0.55, leaf);
    g.addColorStop(1, shade(leaf, -0.22));
    ctx.fillStyle = g;
    disc(ctx, bx, by, r * 0.92);
    ctx.fill();
    // leaf flecks
    ctx.fillStyle = rgba(shade(leaf, 0.45), 0.5);
    for (let k = 0; k < 4; k++) {
      ctx.beginPath(); ctx.ellipse(bx - r * 0.35 + k * r * 0.18, by - r * 0.4 + (k % 2) * r * 0.15, r * 0.12, r * 0.06, -0.5, 0, TAU); ctx.fill();
    }
  }
  if (terrain === 'snow') {
    ctx.fillStyle = 'rgba(248,251,255,0.92)';
    for (const [bx, by, r] of blobs) { ctx.beginPath(); ctx.ellipse(bx - r * 0.1, by - r * 0.55, r * 0.7, r * 0.32, 0, 0, TAU); ctx.fill(); }
  } else if (terrain === 'grass' || terrain === 'water') {
    const fc = rng.next() < 0.5 ? '#f4eedc' : '#e88aa0';
    ctx.fillStyle = fc;
    for (let k = 0; k < 6; k++) { disc(ctx, x + rng.range(-0.45, 0.45) * s, y - s * rng.range(0.2, 0.6), s * 0.035); ctx.fill(); }
  }
}

const grainTiles = new Map<string, HTMLCanvasElement>();
function grain(ctx: Ctx, w: number, h: number, seed: number, alpha: number): void {
  const key = `${seed % 4}|${alpha}`;
  let tile = grainTiles.get(key);
  if (!tile) {
    const [c, g] = makeCanvas(128, 128);
    const img = g.createImageData(128, 128);
    const rng = new Rng(seed % 4 + 7);
    for (let i = 0; i < img.data.length; i += 4) {
      const v = rng.next();
      const on = v > 0.5;
      img.data[i] = img.data[i + 1] = img.data[i + 2] = on ? 255 : 0;
      img.data[i + 3] = Math.round(Math.abs(v - 0.5) * 2 * alpha * 255);
    }
    g.putImageData(img, 0, 0);
    tile = c;
    grainTiles.set(key, tile);
  }
  const pat = ctx.createPattern(tile, 'repeat');
  if (!pat) return;
  ctx.fillStyle = pat;
  ctx.fillRect(0, 0, w, h);
}

// ----- obstacles ------------------------------------------------------------------------------------------

type ObstacleKind = 'boulder' | 'mossy' | 'stump' | 'bush' | 'deadtree' | 'sandstone' | 'bones' | 'ice' | 'snowrock' | 'frosttree' | 'swamptree' | 'reeds' | 'crag' | 'lavarock' | 'obsidian' | 'charbones' | 'wetrock' | 'driftwood';

const OBSTACLES: Record<TerrainId, ObstacleKind[]> = {
  grass: ['mossy', 'stump', 'bush', 'boulder'],
  dirt: ['boulder', 'stump', 'deadtree'],
  sand: ['sandstone', 'bones', 'boulder'],
  snow: ['ice', 'snowrock', 'frosttree'],
  swamp: ['swamptree', 'stump', 'reeds'],
  rough: ['crag', 'boulder', 'bones'],
  lava: ['lavarock', 'obsidian', 'charbones'],
  water: ['wetrock', 'driftwood', 'boulder'],
};

interface ObSprite { c: HTMLCanvasElement; ox: number; oy: number; s: number; }
const obCache = new Map<string, ObSprite>();

/** Draw a battlefield obstacle (rock, tree, crystal, bones...) centered on a hex at (cx, cy). size = hex radius. */
export function drawBattleObstacle(ctx: CanvasRenderingContext2D, terrain: TerrainId, cx: number, cy: number, size: number, seed: number): void {
  const list = OBSTACLES[terrain] ?? OBSTACLES.grass;
  const hs = hashSeed('obstacle', seed);
  const kind = list[hs % list.length];
  const variant = (hs >>> 8) % 3;
  const flip = ((hs >>> 12) & 1) === 1;
  const tr = ctx.getTransform();
  const dpr = Math.max(0.5, Math.min(4, Math.round(Math.hypot(tr.a, tr.b) * 4) / 4));
  const px = Math.max(4, Math.round(size * dpr));
  const key = `${terrain}|${kind}|${variant}|${flip ? 1 : 0}|${px}`;
  let sp = obCache.get(key);
  if (!sp) {
    sp = renderObstacle(terrain, kind, variant, flip, px);
    obCache.set(key, sp);
    if (obCache.size > 160) obCache.delete(obCache.keys().next().value as string);
  }
  const k = size / sp.s;
  ctx.drawImage(sp.c, cx - sp.ox * k, cy - sp.oy * k, sp.c.width * k, sp.c.height * k);
}

function renderObstacle(terrain: TerrainId, kind: ObstacleKind, variant: number, flip: boolean, R: number): ObSprite {
  // canvas: 3.2R wide, 4R tall; anchor (hex center) at (1.6R, 3.1R)
  const W = Math.ceil(R * 3.2), H = Math.ceil(R * 4);
  const [c, ctx] = makeCanvas(W, H);
  const ox = W / 2, oy = R * 3.1;
  const rng = new Rng(hashSeed(kind, variant, terrain));
  ctx.translate(ox, oy);
  if (flip) ctx.scale(-1, 1);
  ctx.lineJoin = 'round';
  ctx.lineCap = 'round';
  // contact shadow (light from the top-left: shadow falls bottom-right)
  const shadowW = kind === 'deadtree' || kind === 'frosttree' || kind === 'swamptree' ? 0.75 : 0.95;
  const sg = ctx.createRadialGradient(R * 0.12, R * 0.32, 0, R * 0.12, R * 0.32, R * shadowW);
  sg.addColorStop(0, 'rgba(10,8,20,0.42)');
  sg.addColorStop(1, 'rgba(10,8,20,0)');
  ctx.save();
  ctx.scale(1, 0.42);
  ctx.fillStyle = sg;
  ctx.beginPath(); ctx.arc(R * 0.12, R * 0.32 / 0.42, R * shadowW, 0, Math.PI * 2); ctx.fill();
  ctx.restore();
  const s = R / 25; // drawing unit: obstacle art is authored for a 25px hex radius (fills about one hex)
  ctx.scale(s, s);
  const lw = Math.max(0.8, 1.1 / Math.max(0.6, s * 0.9));
  const O: ObCtx = { ctx, rng, lw, flipped: flip };
  switch (kind) {
    case 'boulder': rocks(O, '#8f887c', variant, null); break;
    case 'mossy': rocks(O, '#8a8678', variant, 'moss'); break;
    case 'snowrock': rocks(O, '#7f8896', variant, 'snow'); break;
    case 'wetrock': rocks(O, '#7a7a74', variant, 'weed'); break;
    case 'sandstone': sandstone(O, variant); break;
    case 'crag': crag(O, '#857a6e', variant); break;
    case 'stump': stump(O, terrain === 'swamp', variant); break;
    case 'bush': bush(O, variant); break;
    case 'deadtree': deadTree(O, '#6a5240', variant, null); break;
    case 'frosttree': deadTree(O, '#5f5a5a', variant, 'frost'); break;
    case 'swamptree': deadTree(O, '#4f4a36', variant, 'moss'); break;
    case 'reeds': reeds(O, variant); break;
    case 'ice': iceCrystals(O, variant); break;
    case 'bones': bones(O, '#e2d8bf', variant, false); break;
    case 'charbones': bones(O, '#b8aa94', variant, true); break;
    case 'lavarock': lavaRock(O, variant); break;
    case 'obsidian': obsidian(O, variant); break;
    case 'driftwood': driftwood(O, variant); break;
  }
  return { c, ox, oy, s: R };
}

interface ObCtx { ctx: Ctx; rng: Rng; lw: number; flipped: boolean; }

function olc(c: string): string { return mix(shade(c, -0.55), '#2a1408', 0.2); }

function blob(O: ObCtx, pts: [number, number][], base: string, hi = 0.3, lo = -0.32, tension = 1): void {
  const ctx = O.ctx;
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const [x, y] of pts) { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
  ctx.beginPath();
  smooth(ctx, pts, tension);
  const cx = (x0 + x1) / 2, cy = (y0 + y1) / 2, r = Math.max(x1 - x0, y1 - y0) / 2;
  const lx = O.flipped ? 0.45 : -0.45;
  const g = ctx.createRadialGradient(cx + lx * r, cy - r * 0.5, r * 0.05, cx, cy, r * 1.2);
  g.addColorStop(0, shade(base, hi));
  g.addColorStop(0.5, base);
  g.addColorStop(1, shade(base, lo));
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = olc(base);
  ctx.lineWidth = O.lw;
  ctx.stroke();
}

function smooth(ctx: Ctx, pts: [number, number][], tension = 1): void {
  const n = pts.length;
  const p = (i: number) => pts[((i % n) + n) % n];
  ctx.moveTo(p(0)[0], p(0)[1]);
  for (let i = 0; i < n; i++) {
    const p0 = p(i - 1), p1 = p(i), p2 = p(i + 1), p3 = p(i + 2);
    const t = tension / 6;
    ctx.bezierCurveTo(p1[0] + (p2[0] - p0[0]) * t, p1[1] + (p2[1] - p0[1]) * t, p2[0] - (p3[0] - p1[0]) * t, p2[1] - (p3[1] - p1[1]) * t, p2[0], p2[1]);
  }
  ctx.closePath();
}

function rockPts(rng: Rng, cx: number, cy: number, rx: number, ry: number, n = 8): [number, number][] {
  const pts: [number, number][] = [];
  for (let i = 0; i < n; i++) {
    const a = (i / n) * Math.PI * 2;
    const k = 0.82 + rng.next() * 0.3;
    // flatter bottom
    const yy = Math.sin(a) > 0.3 ? 0.55 : 1;
    pts.push([cx + Math.cos(a) * rx * k, cy + Math.sin(a) * ry * k * yy]);
  }
  return pts;
}

function rocks(O: ObCtx, base: string, variant: number, extra: 'moss' | 'snow' | 'weed' | null): void {
  const { ctx, rng } = O;
  const layout: [number, number, number, number][][] = [
    [[-6, -12, 20, 15], [12, -6, 12, 9], [-18, -3, 9, 6]],
    [[0, -15, 18, 18], [-15, -4, 11, 8]],
    [[-9, -9, 15, 11], [9, -11, 14, 13], [1, -2, 10, 6]],
  ];
  const set = layout[variant % layout.length].slice().sort((a, b) => a[1] - b[1]);
  for (const [x, y, rx, ry] of set) {
    const c = shade(base, rng.range(-0.08, 0.08));
    const pts = rockPts(rng, x, y, rx, ry);
    blob(O, pts, c, 0.32, -0.34, 0.8);
    // facets / cracks
    ctx.strokeStyle = rgba(shade(c, -0.45), 0.6);
    ctx.lineWidth = O.lw * 0.8;
    ctx.beginPath();
    ctx.moveTo(x - rx * 0.2, y - ry * 0.7);
    ctx.lineTo(x + rx * 0.05, y - ry * 0.1);
    ctx.lineTo(x + rx * 0.35, y + ry * 0.2);
    ctx.stroke();
    ctx.strokeStyle = rgba(shade(c, 0.45), 0.6);
    ctx.beginPath();
    ctx.moveTo(x - rx * 0.6, y - ry * 0.35);
    ctx.quadraticCurveTo(x - rx * 0.4, y - ry * 0.85, x, y - ry * 0.92);
    ctx.stroke();
    if (extra === 'moss') {
      ctx.save();
      ctx.beginPath(); smooth(ctx, pts, 0.8); ctx.clip();
      const mg = ctx.createRadialGradient(x - rx * 0.3, y - ry, 0, x - rx * 0.3, y - ry, rx * 0.9);
      mg.addColorStop(0, 'rgba(110,150,60,0.9)');
      mg.addColorStop(1, 'rgba(110,150,60,0)');
      ctx.fillStyle = mg;
      ctx.fillRect(x - rx * 1.4, y - ry * 1.4, rx * 2.4, ry * 1.6);
      ctx.restore();
    } else if (extra === 'snow') {
      ctx.save();
      ctx.beginPath(); smooth(ctx, pts, 0.8); ctx.clip();
      ctx.fillStyle = '#f6f9fc';
      ctx.beginPath();
      ctx.moveTo(x - rx * 1.2, y - ry * 0.25);
      ctx.quadraticCurveTo(x - rx * 0.4, y - ry * 0.55, x, y - ry * 0.3);
      ctx.quadraticCurveTo(x + rx * 0.5, y - ry * 0.1, x + rx * 1.2, y - ry * 0.45);
      ctx.lineTo(x + rx * 1.2, y - ry * 1.5);
      ctx.lineTo(x - rx * 1.2, y - ry * 1.5);
      ctx.closePath();
      ctx.fill();
      ctx.restore();
    } else if (extra === 'weed') {
      ctx.strokeStyle = 'rgba(70,110,60,0.85)';
      ctx.lineWidth = O.lw * 1.4;
      for (let i = 0; i < 4; i++) {
        const bx = x - rx * 0.7 + i * rx * 0.45;
        ctx.beginPath(); ctx.moveTo(bx, y + ry * 0.5); ctx.quadraticCurveTo(bx + 2, y + ry * 0.1, bx - 1, y - ry * 0.2); ctx.stroke();
      }
    }
  }
  // grass tufts at the foot
  if (extra !== 'snow') tufts(O, -20, 2, 3, extra === 'weed' ? '#5f8a44' : '#56783a');
}

function tufts(O: ObCtx, x: number, y: number, n: number, c: string): void {
  const ctx = O.ctx;
  ctx.strokeStyle = c;
  ctx.lineWidth = O.lw * 1.1;
  for (let k = 0; k < n; k++) {
    const bx = x + k * 14 + O.rng.range(-2, 2);
    for (let i = 0; i < 4; i++) {
      const a = -Math.PI / 2 + (i - 1.5) * 0.35;
      ctx.beginPath(); ctx.moveTo(bx + i, y); ctx.lineTo(bx + i + Math.cos(a) * 7, y + Math.sin(a) * 7); ctx.stroke();
    }
  }
}

function sandstone(O: ObCtx, variant: number): void {
  const { ctx } = O;
  const base = '#c99a62';
  // a weathered pillar with stacked bands, plus a fallen block
  const hgt = 34 + variant * 6;
  ctx.beginPath();
  ctx.moveTo(-14, 2); ctx.lineTo(-12, -hgt * 0.5); ctx.lineTo(-15, -hgt * 0.7); ctx.lineTo(-10, -hgt); ctx.lineTo(8, -hgt - 2); ctx.lineTo(12, -hgt * 0.72); ctx.lineTo(9, -hgt * 0.45); ctx.lineTo(13, 2);
  ctx.closePath();
  const g = ctx.createLinearGradient(-15, 0, 13, 0);
  g.addColorStop(0, shade(base, 0.25)); g.addColorStop(0.55, base); g.addColorStop(1, shade(base, -0.3));
  ctx.fillStyle = g; ctx.fill();
  ctx.strokeStyle = olc(base); ctx.lineWidth = O.lw; ctx.stroke();
  ctx.strokeStyle = rgba(shade(base, -0.35), 0.6);
  ctx.lineWidth = O.lw * 0.8;
  for (let i = 1; i < 5; i++) {
    const y = -hgt * (i / 5);
    ctx.beginPath(); ctx.moveTo(-13, y); ctx.quadraticCurveTo(0, y + 2, 11, y - 1); ctx.stroke();
  }
  blob(O, rockPts(O.rng, 18, -3, 9, 6, 6), shade(base, -0.05), 0.3, -0.3, 0.5);
  blob(O, rockPts(O.rng, -20, -1, 5, 3.5, 6), shade(base, 0.05), 0.3, -0.3, 0.5);
}

function crag(O: ObCtx, base: string, variant: number): void {
  const { ctx, rng } = O;
  const spires: [number, number, number][] = variant === 0 ? [[-8, 40, 11], [8, 30, 10], [-20, 18, 7]] : variant === 1 ? [[0, 44, 13], [14, 22, 8]] : [[-10, 30, 10], [6, 38, 11], [18, 16, 7]];
  spires.sort((a, b) => b[1] - a[1]);
  for (const [x, hgt, wd] of spires) {
    const c = shade(base, rng.range(-0.1, 0.06));
    ctx.beginPath();
    ctx.moveTo(x - wd, 2);
    ctx.lineTo(x - wd * 0.7, -hgt * 0.5);
    ctx.lineTo(x - wd * 0.25, -hgt);
    ctx.lineTo(x + wd * 0.3, -hgt * 0.85);
    ctx.lineTo(x + wd * 0.8, -hgt * 0.35);
    ctx.lineTo(x + wd, 2);
    ctx.closePath();
    const g = ctx.createLinearGradient(x - wd, 0, x + wd, 0);
    g.addColorStop(0, shade(c, 0.28)); g.addColorStop(0.45, c); g.addColorStop(1, shade(c, -0.35));
    ctx.fillStyle = g; ctx.fill();
    ctx.strokeStyle = olc(c); ctx.lineWidth = O.lw; ctx.stroke();
    ctx.strokeStyle = rgba(shade(c, -0.45), 0.55);
    ctx.lineWidth = O.lw * 0.8;
    ctx.beginPath(); ctx.moveTo(x - wd * 0.25, -hgt); ctx.lineTo(x, -hgt * 0.4); ctx.lineTo(x + wd * 0.2, 0); ctx.stroke();
  }
  blob(O, rockPts(rng, -18, 0, 6, 4, 6), shade(base, 0.05), 0.3, -0.3, 0.6);
}

function stump(O: ObCtx, mossy: boolean, variant: number): void {
  const { ctx } = O;
  const bark = mossy ? '#5a4a32' : '#6e5236';
  // roots
  for (const [x, a] of [[-12, 0.5], [12, -0.5], [-4, 0.2], [6, -0.15]] as const) {
    ctx.beginPath();
    ctx.moveTo(x * 0.7, -4);
    ctx.quadraticCurveTo(x * 1.3, -1, x * 1.8 + a * 6, 3);
    ctx.strokeStyle = olc(bark); ctx.lineWidth = O.lw * 5.5; ctx.stroke();
    ctx.strokeStyle = shade(bark, 0.05); ctx.lineWidth = O.lw * 3.6; ctx.stroke();
  }
  const hgt = 18 + variant * 4;
  // trunk
  ctx.beginPath();
  ctx.moveTo(-13, 0); ctx.lineTo(-12, -hgt); ctx.lineTo(-6, -hgt - 3); ctx.lineTo(-2, -hgt + 1); ctx.lineTo(4, -hgt - 5); ctx.lineTo(12, -hgt); ctx.lineTo(13, 0);
  ctx.quadraticCurveTo(0, 4, -13, 0);
  const g = ctx.createLinearGradient(-13, 0, 13, 0);
  g.addColorStop(0, shade(bark, 0.25)); g.addColorStop(0.5, bark); g.addColorStop(1, shade(bark, -0.35));
  ctx.fillStyle = g; ctx.fill();
  ctx.strokeStyle = olc(bark); ctx.lineWidth = O.lw; ctx.stroke();
  // bark grooves
  ctx.strokeStyle = rgba(shade(bark, -0.5), 0.65);
  ctx.lineWidth = O.lw * 0.9;
  for (let i = 0; i < 4; i++) {
    const x = -9 + i * 6;
    ctx.beginPath(); ctx.moveTo(x, -hgt + 3); ctx.quadraticCurveTo(x + 1.5, -hgt * 0.5, x - 0.5, -1); ctx.stroke();
  }
  // cut top with rings
  ctx.beginPath(); ctx.ellipse(0, -hgt, 12, 4, 0, 0, Math.PI * 2);
  ctx.fillStyle = '#c9a774'; ctx.fill();
  ctx.strokeStyle = olc('#c9a774'); ctx.lineWidth = O.lw * 0.9; ctx.stroke();
  ctx.strokeStyle = 'rgba(120,80,40,0.55)';
  ctx.lineWidth = O.lw * 0.6;
  for (let r = 3; r < 11; r += 3) { ctx.beginPath(); ctx.ellipse(0.5, -hgt, r, r * 0.33, 0, 0, Math.PI * 2); ctx.stroke(); }
  if (mossy) {
    ctx.fillStyle = 'rgba(100,140,60,0.8)';
    ctx.beginPath(); ctx.ellipse(-8, -hgt * 0.4, 5, 7, 0.2, 0, Math.PI * 2); ctx.fill();
  }
  // mushrooms
  for (const [x, y, r] of [[9, -4, 3.2], [13, -2, 2.2]] as const) {
    ctx.fillStyle = '#e8dcc0'; ctx.fillRect(x - 0.7, y - 3, 1.4, 3);
    ctx.beginPath(); ctx.ellipse(x, y - 3, r, r * 0.6, 0, Math.PI, Math.PI * 2);
    ctx.fillStyle = mossy ? '#c8b070' : '#c0503a'; ctx.fill();
    ctx.strokeStyle = 'rgba(60,30,20,0.6)'; ctx.lineWidth = O.lw * 0.6; ctx.stroke();
  }
}

function bush(O: ObCtx, variant: number): void {
  const { ctx, rng } = O;
  const leaf = '#4f8a3a';
  const clusters: [number, number, number][] = [[-12, -10, 11], [10, -11, 11], [0, -19, 13], [-4, -6, 10], [8, -4, 9]];
  for (const [x, y, r] of clusters) {
    const pts: [number, number][] = [];
    for (let i = 0; i < 9; i++) {
      const a = (i / 9) * Math.PI * 2;
      const k = 0.85 + rng.next() * 0.25;
      pts.push([x + Math.cos(a) * r * k, y + Math.sin(a) * r * 0.85 * k]);
    }
    blob(O, pts, shade(leaf, rng.range(-0.08, 0.06)), 0.32, -0.35, 1);
    // leaf highlights
    ctx.fillStyle = rgba(shade(leaf, 0.45), 0.55);
    for (let i = 0; i < 4; i++) {
      ctx.beginPath(); ctx.ellipse(x - r * 0.3 + i * 2.5, y - r * 0.4 + (i % 2) * 2, 2.2, 1.2, -0.5, 0, Math.PI * 2); ctx.fill();
    }
  }
  // berries / flowers
  const col = variant === 1 ? '#e8e0f0' : variant === 2 ? '#f0c040' : '#c0303a';
  for (let i = 0; i < 7; i++) {
    ctx.fillStyle = col;
    ctx.beginPath(); ctx.arc(rng.range(-18, 16), rng.range(-26, -4), 1.6, 0, Math.PI * 2); ctx.fill();
  }
}

function deadTree(O: ObCtx, bark: string, variant: number, extra: 'frost' | 'moss' | null): void {
  const { ctx, rng } = O;
  const hgt = 64 + variant * 6;
  // roots + trunk as a tapered twisted ribbon
  const branch = (x0: number, y0: number, a: number, len: number, w: number, depth: number) => {
    const x1 = x0 + Math.cos(a) * len, y1 = y0 + Math.sin(a) * len;
    const mx = (x0 + x1) / 2 + Math.cos(a + Math.PI / 2) * len * 0.12, my = (y0 + y1) / 2 + Math.sin(a + Math.PI / 2) * len * 0.12;
    ctx.beginPath(); ctx.moveTo(x0, y0); ctx.quadraticCurveTo(mx, my, x1, y1);
    ctx.strokeStyle = olc(bark); ctx.lineWidth = w + O.lw * 1.6; ctx.stroke();
    ctx.strokeStyle = shade(bark, 0.08); ctx.lineWidth = w; ctx.stroke();
    ctx.strokeStyle = rgba(shade(bark, 0.35), 0.55); ctx.lineWidth = Math.max(0.6, w * 0.3);
    ctx.beginPath(); ctx.moveTo(x0 - 0.2 * w, y0); ctx.quadraticCurveTo(mx - 0.25 * w, my, x1 - 0.2 * w, y1); ctx.stroke();
    if (extra === 'frost' && depth < 2) {
      ctx.strokeStyle = 'rgba(245,250,255,0.9)'; ctx.lineWidth = Math.max(0.6, w * 0.28);
      ctx.beginPath(); ctx.moveTo(x0, y0 - w * 0.35); ctx.quadraticCurveTo(mx, my - w * 0.35, x1, y1 - w * 0.3); ctx.stroke();
    }
    if (depth > 0) {
      const n = depth > 1 ? 2 : 2 + (rng.next() < 0.5 ? 1 : 0);
      for (let i = 0; i < n; i++) {
        const na = a + (i - (n - 1) / 2) * 0.7 + rng.range(-0.2, 0.2);
        branch(x1, y1, na, len * rng.range(0.55, 0.72), Math.max(1, w * 0.6), depth - 1);
      }
    }
  };
  for (const [a, len] of [[0.25, 14], [2.85, 13], [1.2, 8]] as const) {
    ctx.beginPath(); ctx.moveTo(0, -4); ctx.quadraticCurveTo(Math.cos(a) * len * 0.5, -2, Math.cos(a) * len, 2 + Math.sin(a) * 2);
    ctx.strokeStyle = olc(bark); ctx.lineWidth = O.lw * 6.5; ctx.stroke();
    ctx.strokeStyle = bark; ctx.lineWidth = O.lw * 4.6; ctx.stroke();
  }
  // trunk
  ctx.beginPath();
  ctx.moveTo(-7, 2);
  ctx.bezierCurveTo(-6, -hgt * 0.3, -2, -hgt * 0.45, -4, -hgt * 0.62);
  ctx.lineTo(3, -hgt * 0.62);
  ctx.bezierCurveTo(4, -hgt * 0.45, 5, -hgt * 0.3, 7, 2);
  ctx.closePath();
  const g = ctx.createLinearGradient(-7, 0, 7, 0);
  g.addColorStop(0, shade(bark, 0.25)); g.addColorStop(0.5, bark); g.addColorStop(1, shade(bark, -0.35));
  ctx.fillStyle = g; ctx.fill();
  ctx.strokeStyle = olc(bark); ctx.lineWidth = O.lw; ctx.stroke();
  // knot hole
  ctx.fillStyle = shade(bark, -0.6);
  ctx.beginPath(); ctx.ellipse(1, -hgt * 0.35, 1.8, 2.8, 0, 0, Math.PI * 2); ctx.fill();
  branch(-0.5, -hgt * 0.6, -Math.PI / 2 - 0.35, hgt * 0.3, 4.6, 2);
  branch(0, -hgt * 0.58, -Math.PI / 2 + 0.55, hgt * 0.26, 3.8, 2);
  branch(-2, -hgt * 0.38, -Math.PI + 0.4, hgt * 0.2, 2.6, 1);
  if (extra === 'moss') {
    // hanging moss strands
    ctx.strokeStyle = 'rgba(110,130,70,0.85)';
    ctx.lineWidth = O.lw * 1.4;
    for (let i = 0; i < 7; i++) {
      const x = rng.range(-18, 18), y = -hgt * rng.range(0.6, 0.9);
      ctx.beginPath(); ctx.moveTo(x, y); ctx.quadraticCurveTo(x + 2, y + 6, x, y + rng.range(8, 16)); ctx.stroke();
    }
    ctx.fillStyle = 'rgba(100,130,60,0.7)';
    ctx.beginPath(); ctx.ellipse(-4, -6, 6, 4, 0, 0, Math.PI * 2); ctx.fill();
  }
  if (extra === 'frost') {
    ctx.fillStyle = '#f2f6fa';
    ctx.beginPath(); ctx.ellipse(0, 1, 15, 4, 0, Math.PI, Math.PI * 2); ctx.fill();
  }
}

function reeds(O: ObCtx, variant: number): void {
  const { ctx, rng } = O;
  // dark pool with a clump of cattails
  ctx.beginPath(); ctx.ellipse(0, -1, 22, 7, 0, 0, Math.PI * 2);
  const g = ctx.createLinearGradient(0, -8, 0, 6);
  g.addColorStop(0, '#5f7f74'); g.addColorStop(1, '#2a3a32');
  ctx.fillStyle = g; ctx.fill();
  ctx.strokeStyle = 'rgba(30,40,24,0.7)'; ctx.lineWidth = O.lw; ctx.stroke();
  ctx.strokeStyle = 'rgba(220,235,220,0.35)'; ctx.lineWidth = O.lw;
  ctx.beginPath(); ctx.ellipse(-6, -3, 9, 2.4, 0, Math.PI * 1.1, Math.PI * 1.9); ctx.stroke();
  const n = 9 + variant * 2;
  for (let i = 0; i < n; i++) {
    const x = -14 + (i / (n - 1)) * 28 + rng.range(-2, 2);
    const h = rng.range(24, 44);
    const lean = rng.range(-5, 5);
    ctx.beginPath(); ctx.moveTo(x, 0); ctx.quadraticCurveTo(x + lean * 0.3, -h * 0.6, x + lean, -h);
    ctx.strokeStyle = olc('#6d7a3a'); ctx.lineWidth = O.lw * 2.6; ctx.stroke();
    ctx.strokeStyle = i % 2 ? '#7d8a44' : '#93a052'; ctx.lineWidth = O.lw * 1.4; ctx.stroke();
    if (i % 3 === 0) {
      ctx.beginPath(); ctx.ellipse(x + lean * 0.9, -h + 5, 2, 5, lean * 0.03, 0, Math.PI * 2);
      ctx.fillStyle = '#5a3a22'; ctx.fill();
      ctx.strokeStyle = olc('#5a3a22'); ctx.lineWidth = O.lw * 0.7; ctx.stroke();
    }
  }
  // lily pads
  for (const [x, y] of [[-17, 2], [15, 1]] as const) {
    ctx.beginPath(); ctx.ellipse(x, y, 5, 2, 0, 0.3, Math.PI * 2 - 0.1); ctx.lineTo(x, y);
    ctx.fillStyle = '#6f9a4a'; ctx.fill();
  }
}

function iceCrystals(O: ObCtx, variant: number): void {
  const { ctx } = O;
  const shards: [number, number, number, number][] = variant === 0
    ? [[-10, -0.25, 30, 9], [4, 0.12, 40, 11], [14, 0.45, 24, 8], [-18, -0.6, 18, 7]]
    : variant === 1 ? [[0, 0, 44, 12], [-12, -0.4, 26, 9], [12, 0.38, 28, 9]]
    : [[-8, -0.15, 34, 10], [8, 0.25, 30, 10], [-1, 0.05, 20, 8], [16, 0.6, 16, 6]];
  // base snow mound
  ctx.beginPath(); ctx.ellipse(0, 0, 22, 6, 0, 0, Math.PI * 2);
  ctx.fillStyle = '#e8f0f8'; ctx.fill();
  ctx.strokeStyle = 'rgba(120,150,190,0.7)'; ctx.lineWidth = O.lw; ctx.stroke();
  const sorted = shards.slice().sort((a, b) => a[2] - b[2]).reverse();
  for (const [x, a, len, wd] of sorted) {
    const ang = -Math.PI / 2 + a;
    const tip: [number, number] = [x + Math.cos(ang) * len, -2 + Math.sin(ang) * len];
    const nx = Math.cos(ang + Math.PI / 2), ny = Math.sin(ang + Math.PI / 2);
    const l: [number, number] = [x + nx * wd / 2, -2 + ny * wd / 2];
    const r: [number, number] = [x - nx * wd / 2, -2 - ny * wd / 2];
    const m: [number, number] = [x + Math.cos(ang) * len * 0.72, -2 + Math.sin(ang) * len * 0.72];
    const ml: [number, number] = [m[0] + nx * wd * 0.45, m[1] + ny * wd * 0.45];
    const mr: [number, number] = [m[0] - nx * wd * 0.45, m[1] - ny * wd * 0.45];
    // two faces: lit and shaded
    const face = (pts: [number, number][], c0: string, c1: string) => {
      ctx.beginPath(); pts.forEach(([px, py], i) => (i ? ctx.lineTo(px, py) : ctx.moveTo(px, py))); ctx.closePath();
      const g = ctx.createLinearGradient(x, 0, tip[0], tip[1]);
      g.addColorStop(0, c0); g.addColorStop(1, c1);
      ctx.fillStyle = g; ctx.fill();
    };
    const lit = O.flipped ? r : l, litM = O.flipped ? mr : ml;
    const dark = O.flipped ? l : r, darkM = O.flipped ? ml : mr;
    face([[x, -2], lit, litM, tip], 'rgba(150,215,245,0.95)', 'rgba(235,250,255,0.98)');
    face([[x, -2], dark, darkM, tip], 'rgba(70,140,200,0.95)', 'rgba(160,215,245,0.95)');
    ctx.beginPath(); ctx.moveTo(l[0], l[1]); ctx.lineTo(ml[0], ml[1]); ctx.lineTo(tip[0], tip[1]); ctx.lineTo(mr[0], mr[1]); ctx.lineTo(r[0], r[1]);
    ctx.strokeStyle = 'rgba(40,90,150,0.85)'; ctx.lineWidth = O.lw; ctx.stroke();
    ctx.beginPath(); ctx.moveTo(x, -2); ctx.lineTo(tip[0], tip[1]);
    ctx.strokeStyle = 'rgba(255,255,255,0.75)'; ctx.lineWidth = O.lw * 0.8; ctx.stroke();
  }
  // sparkle
  ctx.fillStyle = 'rgba(255,255,255,0.95)';
  for (const [x, y] of [[-4, -30], [10, -18]] as const) {
    ctx.beginPath(); ctx.moveTo(x, y - 4); ctx.lineTo(x + 1, y - 1); ctx.lineTo(x + 4, y); ctx.lineTo(x + 1, y + 1); ctx.lineTo(x, y + 4); ctx.lineTo(x - 1, y + 1); ctx.lineTo(x - 4, y); ctx.lineTo(x - 1, y - 1); ctx.closePath(); ctx.fill();
  }
}

function bones(O: ObCtx, bone: string, variant: number, charred: boolean): void {
  const { ctx } = O;
  const ol = olc(bone);
  const boneLine = (x0: number, y0: number, x1: number, y1: number, w: number) => {
    ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1);
    ctx.strokeStyle = ol; ctx.lineWidth = w + O.lw * 1.6; ctx.stroke();
    ctx.strokeStyle = bone; ctx.lineWidth = w; ctx.stroke();
    for (const [x, y] of [[x0, y0], [x1, y1]]) {
      ctx.beginPath(); ctx.arc(x, y, w * 0.75, 0, Math.PI * 2);
      ctx.fillStyle = bone; ctx.fill(); ctx.strokeStyle = ol; ctx.lineWidth = O.lw * 0.8; ctx.stroke();
    }
  };
  // great ribcage arching out of the ground
  const ribs = 5;
  for (let i = 0; i < ribs; i++) {
    const x = -16 + i * 7;
    const h = 22 - Math.abs(i - 2) * 3 + variant * 2;
    ctx.beginPath(); ctx.moveTo(x - 3, 1); ctx.quadraticCurveTo(x + 6, -h * 1.1, x + 9, -h * 0.25);
    ctx.strokeStyle = ol; ctx.lineWidth = O.lw * 5; ctx.stroke();
    ctx.strokeStyle = shade(bone, -0.04 * i); ctx.lineWidth = O.lw * 3.2; ctx.stroke();
  }
  // spine
  ctx.beginPath(); ctx.moveTo(-20, 0); ctx.quadraticCurveTo(-2, -4, 20, -1);
  ctx.strokeStyle = ol; ctx.lineWidth = O.lw * 5; ctx.stroke();
  ctx.strokeStyle = bone; ctx.lineWidth = O.lw * 3.4; ctx.stroke();
  // horned skull at the front
  ctx.save();
  ctx.translate(20, -4);
  ctx.beginPath();
  ctx.moveTo(-4, 2); ctx.quadraticCurveTo(-5, -7, 3, -8); ctx.quadraticCurveTo(12, -7, 14, -1); ctx.quadraticCurveTo(10, 3, 2, 4); ctx.closePath();
  const g = ctx.createRadialGradient(0, -6, 1, 4, -2, 12);
  g.addColorStop(0, shade(bone, 0.25)); g.addColorStop(1, shade(bone, -0.25));
  ctx.fillStyle = g; ctx.fill(); ctx.strokeStyle = ol; ctx.lineWidth = O.lw; ctx.stroke();
  ctx.fillStyle = '#2a1a12';
  ctx.beginPath(); ctx.ellipse(3, -3.5, 2.2, 1.8, 0, 0, Math.PI * 2); ctx.fill();
  ctx.beginPath(); ctx.moveTo(-1, -6); ctx.quadraticCurveTo(-8, -14, -4, -20);
  ctx.strokeStyle = ol; ctx.lineWidth = O.lw * 4; ctx.stroke();
  ctx.strokeStyle = shade(bone, -0.1); ctx.lineWidth = O.lw * 2.4; ctx.stroke();
  ctx.restore();
  boneLine(-22, 3, -8, 5, 2.4);
  if (charred) {
    const eg = ctx.createRadialGradient(0, -2, 0, 0, -2, 18);
    eg.addColorStop(0, 'rgba(255,120,40,0.45)');
    eg.addColorStop(1, 'rgba(255,80,20,0)');
    ctx.globalCompositeOperation = 'lighter';
    ctx.fillStyle = eg;
    ctx.beginPath(); ctx.arc(0, -2, 18, 0, Math.PI * 2); ctx.fill();
    ctx.globalCompositeOperation = 'source-over';
    ctx.fillStyle = 'rgba(40,24,20,0.35)';
    ctx.beginPath(); ctx.ellipse(-4, -6, 10, 6, 0, 0, Math.PI * 2); ctx.fill();
  }
}

function lavaRock(O: ObCtx, variant: number): void {
  const { ctx, rng } = O;
  const base = '#3a302e';
  const set: [number, number, number, number][] = variant === 0 ? [[-6, -12, 19, 15], [12, -6, 11, 9]] : variant === 1 ? [[0, -14, 18, 17], [-15, -4, 10, 7]] : [[-9, -9, 14, 11], [9, -11, 14, 13]];
  set.sort((a, b) => a[1] - b[1]);
  for (const [x, y, rx, ry] of set) {
    const pts = rockPts(rng, x, y, rx, ry, 7);
    blob(O, pts, shade(base, rng.range(-0.05, 0.08)), 0.28, -0.4, 0.4);
    // glowing fissures
    const crack: [number, number][] = [[x - rx * 0.6, y - ry * 0.2], [x - rx * 0.15, y - ry * 0.05], [x + rx * 0.1, y + ry * 0.35], [x + rx * 0.45, y + ry * 0.2]];
    for (const [w, c] of [[4.5, 'rgba(255,90,20,0.35)'], [1.6, 'rgba(255,190,80,0.95)']] as const) {
      ctx.beginPath(); crack.forEach(([px, py], i) => (i ? ctx.lineTo(px, py) : ctx.moveTo(px, py)));
      ctx.strokeStyle = c; ctx.lineWidth = O.lw * w; ctx.stroke();
    }
  }
  const gg = ctx.createRadialGradient(0, 0, 0, 0, 0, 26);
  gg.addColorStop(0, 'rgba(255,110,30,0.35)');
  gg.addColorStop(1, 'rgba(255,80,20,0)');
  ctx.globalCompositeOperation = 'lighter';
  ctx.fillStyle = gg;
  ctx.beginPath(); ctx.ellipse(0, 0, 26, 9, 0, 0, Math.PI * 2); ctx.fill();
  ctx.globalCompositeOperation = 'source-over';
}

function obsidian(O: ObCtx, variant: number): void {
  const { ctx } = O;
  const spikes: [number, number, number, number][] = variant === 0 ? [[-8, -0.3, 30, 10], [5, 0.1, 40, 12], [15, 0.5, 22, 8]] : variant === 1 ? [[0, 0, 42, 13], [-12, -0.5, 24, 9]] : [[-10, -0.2, 32, 11], [9, 0.3, 30, 10], [-1, 0, 18, 8]];
  for (const [x, a, len, wd] of spikes.slice().sort((p, q) => q[2] - p[2])) {
    const ang = -Math.PI / 2 + a;
    const tip: [number, number] = [x + Math.cos(ang) * len, Math.sin(ang) * len];
    const nx = Math.cos(ang + Math.PI / 2), ny = Math.sin(ang + Math.PI / 2);
    ctx.beginPath();
    ctx.moveTo(x + nx * wd / 2, ny * wd / 2);
    ctx.lineTo(tip[0], tip[1]);
    ctx.lineTo(x - nx * wd / 2, -ny * wd / 2);
    ctx.closePath();
    const g = ctx.createLinearGradient(x - wd, 0, x + wd, 0);
    g.addColorStop(0, '#5a4a66'); g.addColorStop(0.5, '#2a2030'); g.addColorStop(1, '#140e18');
    ctx.fillStyle = g; ctx.fill();
    ctx.strokeStyle = '#0c080e'; ctx.lineWidth = O.lw; ctx.stroke();
    ctx.beginPath(); ctx.moveTo(x - nx * wd * 0.1, -ny * wd * 0.1); ctx.lineTo(tip[0], tip[1]);
    ctx.strokeStyle = 'rgba(200,170,230,0.55)'; ctx.lineWidth = O.lw * 0.8; ctx.stroke();
  }
  ctx.globalCompositeOperation = 'lighter';
  const gg = ctx.createRadialGradient(0, 0, 0, 0, 0, 20);
  gg.addColorStop(0, 'rgba(255,100,30,0.4)');
  gg.addColorStop(1, 'rgba(255,80,20,0)');
  ctx.fillStyle = gg;
  ctx.beginPath(); ctx.ellipse(0, 0, 20, 7, 0, 0, Math.PI * 2); ctx.fill();
  ctx.globalCompositeOperation = 'source-over';
}

function driftwood(O: ObCtx, variant: number): void {
  const { ctx } = O;
  const wood = '#a89880';
  const log = (x0: number, y0: number, x1: number, y1: number, w: number) => {
    ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1);
    ctx.strokeStyle = olc(wood); ctx.lineWidth = w + O.lw * 1.8; ctx.stroke();
    ctx.strokeStyle = wood; ctx.lineWidth = w; ctx.stroke();
    ctx.strokeStyle = 'rgba(255,250,240,0.5)'; ctx.lineWidth = w * 0.25;
    ctx.beginPath(); ctx.moveTo(x0, y0 - w * 0.25); ctx.lineTo(x1, y1 - w * 0.25); ctx.stroke();
    ctx.beginPath(); ctx.ellipse(x1, y1, w * 0.3, w * 0.5, 0, 0, Math.PI * 2);
    ctx.fillStyle = '#d8c8a8'; ctx.fill();
  };
  log(-22, -2, 18, -8 - variant * 2, 8);
  log(-12, 2, 22, 0, 6);
  ctx.beginPath(); ctx.moveTo(-4, -6); ctx.quadraticCurveTo(-8, -16, -2, -22);
  ctx.strokeStyle = olc(wood); ctx.lineWidth = O.lw * 4; ctx.stroke();
  ctx.strokeStyle = wood; ctx.lineWidth = O.lw * 2.4; ctx.stroke();
  // seaweed
  ctx.strokeStyle = 'rgba(70,110,60,0.85)';
  ctx.lineWidth = O.lw * 1.5;
  for (let i = 0; i < 3; i++) { ctx.beginPath(); ctx.moveTo(-6 + i * 8, -4); ctx.quadraticCurveTo(-4 + i * 8, 2, -7 + i * 8, 5); ctx.stroke(); }
}
