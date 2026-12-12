// Painted battlefields: per-terrain sky + distant scenery band, perspective ground texture and decor,
// plus one-hex obstacles (boulders, stumps, dead trees, ice crystals, lava rocks, bones...).
// Agent: battle-art. Everything is procedural canvas code; results are cached.
import type { TerrainId } from '../../shared/types';
import { Rng, hashSeed } from '../../shared/rng';
import { ValueNoise, hexToRgb, makeCanvas, mix, rgba, shade, type Ctx } from './paint';

// ----- palettes ----------------------------------------------------------------------------------------

interface Pal {
  skyTop: string; skyLow: string; cloud: string; cloudA: number;
  far1: string; far2: string; far3: string;
  g0: string; g1: string; g2: string; patch: string;
  haze: string;
  tuft: string; stone: string;
}

const PAL: Record<TerrainId, Pal> = {
  grass: {
    skyTop: '#6fa6d8', skyLow: '#d9ecf2', cloud: '#ffffff', cloudA: 0.75,
    far1: '#9db7c4', far2: '#7a9a86', far3: '#4f7a48',
    g0: '#4f7f36', g1: '#6c9a45', g2: '#8cb35a', patch: '#a3a850', haze: '#c8dccb',
    tuft: '#3f6c2a', stone: '#9a968a',
  },
  dirt: {
    skyTop: '#7aa6cc', skyLow: '#efe2c4', cloud: '#fff8ec', cloudA: 0.65,
    far1: '#b8a894', far2: '#a08466', far3: '#6e6a3c',
    g0: '#6e5236', g1: '#8a6a46', g2: '#a3835a', patch: '#7d7a42', haze: '#d9cbb0',
    tuft: '#6f7434', stone: '#8c8070',
  },
  sand: {
    skyTop: '#6aa8dc', skyLow: '#f4ead0', cloud: '#ffffff', cloudA: 0.5,
    far1: '#e2cfa4', far2: '#d6b67c', far3: '#c49a5e',
    g0: '#c09a5c', g1: '#d6b678', g2: '#e8cf98', patch: '#c7a066', haze: '#f2e2bc',
    tuft: '#8a8a48', stone: '#b89c72',
  },
  snow: {
    skyTop: '#8eb0d4', skyLow: '#eef3f8', cloud: '#ffffff', cloudA: 0.7,
    far1: '#c9d8e8', far2: '#a9bdd3', far3: '#5f7488',
    g0: '#b9c9dc', g1: '#d8e3ee', g2: '#f4f8fb', patch: '#c4d4e6', haze: '#e6eef6',
    tuft: '#7f8f78', stone: '#7d8794',
  },
  swamp: {
    skyTop: '#7f9690', skyLow: '#d2d6bc', cloud: '#e8ecdc', cloudA: 0.55,
    far1: '#a6b0a0', far2: '#7f8c78', far3: '#4d5c44',
    g0: '#3f4a2c', g1: '#56603a', g2: '#6f7848', patch: '#4b5e46', haze: '#c4ccb4',
    tuft: '#5d6e34', stone: '#6f7066',
  },
  rough: {
    skyTop: '#7ea2c6', skyLow: '#e6dcc8', cloud: '#fffaf0', cloudA: 0.65,
    far1: '#b4aca6', far2: '#968a80', far3: '#6e6656',
    g0: '#6a5c46', g1: '#837358', g2: '#9c8c6c', patch: '#7c7a52', haze: '#d8d0c0',
    tuft: '#6e7438', stone: '#8a8478',
  },
  lava: {
    skyTop: '#2a1418', skyLow: '#b0482a', cloud: '#5a3a36', cloudA: 0.55,
    far1: '#5a2a26', far2: '#3c1e1e', far3: '#2a1818',
    g0: '#231b1a', g1: '#342826', g2: '#4a3a34', patch: '#5a2a1e', haze: '#7a3a2a',
    tuft: '#4a3a2e', stone: '#4a403c',
  },
  water: {
    skyTop: '#62a2dc', skyLow: '#e2f0f4', cloud: '#ffffff', cloudA: 0.75,
    far1: '#9cc4d8', far2: '#4f8fb4', far3: '#3a7aa4',
    g0: '#b89a62', g1: '#d2b67e', g2: '#e6d4a4', patch: '#9ab05a', haze: '#e8eee4',
    tuft: '#6f9a44', stone: '#9a948a',
  },
};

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
  const u = Math.min(w, h * 1.7) / 1000; // unit scale for decor sizes
  paintSky(ctx, terrain, pal, w, hz, rng, u);
  paintFar(ctx, terrain, pal, w, hz, rng, u);
  paintGround(ctx, terrain, pal, w, h, hz, seed);
  if (terrain === 'water') paintShore(ctx, pal, w, h, hz, rng, u);
  paintDecor(ctx, terrain, pal, w, h, hz, rng, u);
  // light from the top-left, cooler shade toward the bottom-right
  const lg = ctx.createLinearGradient(0, 0, w, h);
  lg.addColorStop(0, terrain === 'lava' ? 'rgba(255,140,60,0.08)' : 'rgba(255,244,214,0.13)');
  lg.addColorStop(0.55, 'rgba(255,255,255,0)');
  lg.addColorStop(1, 'rgba(20,16,40,0.16)');
  ctx.fillStyle = lg;
  ctx.fillRect(0, 0, w, h);
  // soft vignette
  const vg = ctx.createRadialGradient(w / 2, h * 0.55, Math.min(w, h) * 0.35, w / 2, h * 0.55, Math.hypot(w, h) * 0.62);
  vg.addColorStop(0, 'rgba(0,0,0,0)');
  vg.addColorStop(1, terrain === 'snow' ? 'rgba(30,40,70,0.22)' : 'rgba(20,12,6,0.32)');
  ctx.fillStyle = vg;
  ctx.fillRect(0, 0, w, h);
  // fine painterly grain
  grain(ctx, w, h, hashSeed('grain', seed), terrain === 'snow' ? 0.035 : 0.05);
}

// ----- sky + distant scenery -------------------------------------------------------------------------------

function paintSky(ctx: Ctx, terrain: TerrainId, pal: Pal, w: number, hz: number, rng: Rng, u: number): void {
  const top = hz + 30 * u;
  const g = ctx.createLinearGradient(0, 0, 0, top);
  g.addColorStop(0, pal.skyTop);
  g.addColorStop(0.75, mix(pal.skyTop, pal.skyLow, 0.75));
  g.addColorStop(1, pal.skyLow);
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, w, top);
  // sun glow in the top-left
  const sx = w * 0.16, sy = hz * 0.25;
  const sg = ctx.createRadialGradient(sx, sy, 0, sx, sy, hz * 2.2);
  sg.addColorStop(0, terrain === 'lava' ? 'rgba(255,150,80,0.35)' : 'rgba(255,250,225,0.55)');
  sg.addColorStop(1, 'rgba(255,250,225,0)');
  ctx.fillStyle = sg;
  ctx.fillRect(0, 0, w, top);
  // clouds (smoke plumes over lava)
  const n = Math.round(4 + w / 260);
  for (let i = 0; i < n; i++) {
    const cx = rng.range(-0.05, 1.05) * w, cy = rng.range(0.12, 0.62) * hz;
    const cw = rng.range(60, 150) * u * (terrain === 'lava' ? 1.4 : 1), ch = cw * rng.range(0.22, 0.34);
    cloud(ctx, cx, cy, cw, ch, pal.cloud, pal.cloudA * rng.range(0.55, 1), rng);
  }
}

function cloud(ctx: Ctx, x: number, y: number, w: number, h: number, color: string, a: number, rng: Rng): void {
  const puffs = 5 + Math.floor(rng.next() * 4);
  for (let i = 0; i < puffs; i++) {
    const px = x + (i / (puffs - 1) - 0.5) * w * 0.9 + rng.range(-0.05, 0.05) * w;
    const py = y - Math.sin((i / (puffs - 1)) * Math.PI) * h * 0.5 + rng.range(-0.1, 0.1) * h;
    const r = h * rng.range(0.55, 0.9) * (0.7 + Math.sin((i / (puffs - 1)) * Math.PI) * 0.5);
    const g = ctx.createRadialGradient(px - r * 0.3, py - r * 0.35, r * 0.1, px, py, r);
    g.addColorStop(0, rgba(color, a));
    g.addColorStop(0.6, rgba(color, a * 0.75));
    g.addColorStop(1, rgba(color, 0));
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.arc(px, py, r, 0, Math.PI * 2);
    ctx.fill();
  }
  // flat shaded base
  const bg = ctx.createLinearGradient(0, y, 0, y + h * 0.6);
  bg.addColorStop(0, rgba(shade(color, -0.12), a * 0.35));
  bg.addColorStop(1, rgba(shade(color, -0.12), 0));
  ctx.fillStyle = bg;
  ctx.beginPath();
  ctx.ellipse(x, y + h * 0.15, w * 0.5, h * 0.35, 0, 0, Math.PI * 2);
  ctx.fill();
}

/** Ridge line silhouette from noise, filled down to `bottom`, lit from the left. */
function ridge(ctx: Ctx, w: number, base: number, amp: number, bottom: number, color: string, noise: ValueNoise, freq: number, sharp: number, off: number): number[] {
  const step = Math.max(2, Math.round(w / 220));
  const ys: number[] = [];
  ctx.beginPath();
  ctx.moveTo(0, bottom);
  for (let x = 0; x <= w + step; x += step) {
    let n = noise.fbm(x * freq + off, off * 0.37, 4);
    if (sharp > 0) n = Math.pow(1 - Math.abs(n * 2 - 1), 1 + sharp) * 0.9 + n * 0.1;
    const y = base - n * amp;
    ys.push(y);
    ctx.lineTo(x, y);
  }
  ctx.lineTo(w, bottom);
  ctx.closePath();
  const g = ctx.createLinearGradient(0, base - amp, 0, bottom);
  g.addColorStop(0, shade(color, 0.12));
  g.addColorStop(1, shade(color, -0.08));
  ctx.fillStyle = g;
  ctx.fill();
  return ys;
}

function paintFar(ctx: Ctx, terrain: TerrainId, pal: Pal, w: number, hz: number, rng: Rng, u: number): void {
  const noise = new ValueNoise(rng.int(1, 1e9));
  const bottom = hz + 40 * u;
  const step = Math.max(2, Math.round(w / 220));
  switch (terrain) {
    case 'grass':
    case 'dirt':
    case 'rough': {
      const sharp = terrain === 'rough' ? 1.6 : terrain === 'dirt' ? 0.4 : 0;
      ridge(ctx, w, hz - 6 * u, hz * (terrain === 'rough' ? 0.62 : 0.42), bottom, pal.far1, noise, 0.004 / u, sharp, 10);
      const ys = ridge(ctx, w, hz + 2 * u, hz * (terrain === 'rough' ? 0.4 : 0.26), bottom, pal.far2, noise, 0.007 / u, sharp * 0.6, 50);
      if (terrain === 'grass') treeLine(ctx, w, hz + 4 * u, pal.far3, rng, u, false);
      else if (terrain === 'dirt') { mesaShapes(ctx, w, hz, pal, rng, u); treeLine(ctx, w, hz + 6 * u, pal.far3, rng, u * 0.7, false, 0.35); }
      else rockSpires(ctx, w, hz, pal, rng, u);
      void ys; void step;
      break;
    }
    case 'sand': {
      ridge(ctx, w, hz - 2 * u, hz * 0.3, bottom, pal.far1, noise, 0.003 / u, 0, 20);
      dunes(ctx, w, hz, pal, rng, u);
      break;
    }
    case 'snow': {
      const peaks = ridge(ctx, w, hz - 4 * u, hz * 0.85, bottom, pal.far1, noise, 0.005 / u, 2.2, 30);
      snowCaps(ctx, w, peaks, step, hz, pal);
      ridge(ctx, w, hz + 4 * u, hz * 0.3, bottom, pal.far2, noise, 0.008 / u, 0.8, 70);
      treeLine(ctx, w, hz + 6 * u, pal.far3, rng, u, true);
      break;
    }
    case 'swamp': {
      ridge(ctx, w, hz, hz * 0.22, bottom, pal.far1, noise, 0.004 / u, 0, 15);
      treeLine(ctx, w, hz + 4 * u, pal.far2, rng, u, false, 0.8);
      deadTreeLine(ctx, w, hz + 8 * u, pal.far3, rng, u);
      // low mist
      const mg = ctx.createLinearGradient(0, hz - 20 * u, 0, hz + 30 * u);
      mg.addColorStop(0, rgba(pal.haze, 0));
      mg.addColorStop(0.6, rgba(pal.haze, 0.55));
      mg.addColorStop(1, rgba(pal.haze, 0));
      ctx.fillStyle = mg;
      ctx.fillRect(0, hz - 20 * u, w, 50 * u);
      break;
    }
    case 'lava': {
      volcanoes(ctx, w, hz, pal, rng, u);
      ridge(ctx, w, hz + 4 * u, hz * 0.3, bottom, pal.far2, noise, 0.006 / u, 1.2, 40);
      break;
    }
    case 'water': {
      // open sea with a far island
      ridge(ctx, w, hz - 4 * u, hz * 0.25, hz + 2 * u, pal.far1, noise, 0.004 / u, 0.6, 25);
      const sg = ctx.createLinearGradient(0, hz - 2 * u, 0, hz + 60 * u);
      sg.addColorStop(0, mix(pal.far2, pal.skyLow, 0.35));
      sg.addColorStop(1, pal.far3);
      ctx.fillStyle = sg;
      ctx.fillRect(0, hz - 2 * u, w, 62 * u);
      // glints
      for (let i = 0; i < 70; i++) {
        const x = rng.next() * w, y = hz + Math.pow(rng.next(), 1.6) * 56 * u;
        const len = (4 + rng.next() * 10) * u * (0.5 + (y - hz) / (60 * u));
        ctx.strokeStyle = `rgba(255,255,255,${0.18 + rng.next() * 0.3})`;
        ctx.lineWidth = Math.max(1, 1.2 * u);
        ctx.beginPath(); ctx.moveTo(x - len, y); ctx.lineTo(x + len, y); ctx.stroke();
      }
      break;
    }
  }
}

function treeLine(ctx: Ctx, w: number, base: number, color: string, rng: Rng, u: number, pines: boolean, density = 1): void {
  let x = -10 * u;
  while (x < w + 20 * u) {
    const clump = rng.next() < 0.75 * density;
    if (clump) {
      const s = rng.range(7, 15) * u;
      const c = shade(color, rng.range(-0.08, 0.08));
      if (pines) {
        ctx.fillStyle = c;
        ctx.beginPath();
        ctx.moveTo(x - s * 0.55, base + 2 * u);
        ctx.lineTo(x, base - s * 2.2);
        ctx.lineTo(x + s * 0.55, base + 2 * u);
        ctx.closePath();
        ctx.fill();
        ctx.fillStyle = 'rgba(255,255,255,0.35)';
        ctx.beginPath();
        ctx.moveTo(x, base - s * 2.2);
        ctx.lineTo(x - s * 0.3, base - s * 1.1);
        ctx.lineTo(x - s * 0.05, base - s * 1.3);
        ctx.closePath();
        ctx.fill();
      } else {
        for (let k = 0; k < 3; k++) {
          const px = x + (k - 1) * s * 0.5, py = base - s * (0.7 + (k === 1 ? 0.35 : 0));
          const g = ctx.createRadialGradient(px - s * 0.3, py - s * 0.3, 0, px, py, s * 0.8);
          g.addColorStop(0, shade(c, 0.12));
          g.addColorStop(1, shade(c, -0.1));
          ctx.fillStyle = g;
          ctx.beginPath();
          ctx.arc(px, py, s * 0.62, 0, Math.PI * 2);
          ctx.fill();
        }
        ctx.fillStyle = c;
        ctx.fillRect(x - s * 0.9, base - s * 0.6, s * 1.8, s * 0.6 + 2 * u);
      }
      x += s * rng.range(0.6, 1.1);
    } else x += rng.range(10, 40) * u;
  }
}

function deadTreeLine(ctx: Ctx, w: number, base: number, color: string, rng: Rng, u: number): void {
  for (let i = 0; i < Math.round(w / (60 * u)); i++) {
    const x = rng.next() * w, s = rng.range(14, 30) * u;
    ctx.strokeStyle = rgba(color, 0.85);
    ctx.lineCap = 'round';
    ctx.lineWidth = Math.max(1, s * 0.12);
    ctx.beginPath(); ctx.moveTo(x, base); ctx.quadraticCurveTo(x + s * 0.1, base - s * 0.6, x - s * 0.05, base - s); ctx.stroke();
    ctx.lineWidth = Math.max(1, s * 0.06);
    for (let b = 0; b < 3; b++) {
      const by = base - s * (0.45 + b * 0.2), dir = b % 2 ? 1 : -1;
      ctx.beginPath(); ctx.moveTo(x, by); ctx.quadraticCurveTo(x + dir * s * 0.2, by - s * 0.1, x + dir * s * 0.32, by - s * 0.26); ctx.stroke();
    }
  }
}

function mesaShapes(ctx: Ctx, w: number, hz: number, pal: Pal, rng: Rng, u: number): void {
  for (let i = 0; i < 3; i++) {
    const x = rng.range(0.1, 0.9) * w, mw = rng.range(60, 130) * u, mh = rng.range(18, 34) * u;
    const c = mix(pal.far2, pal.haze, 0.25);
    ctx.fillStyle = c;
    ctx.beginPath();
    ctx.moveTo(x - mw * 0.6, hz + 4 * u);
    ctx.lineTo(x - mw * 0.42, hz - mh);
    ctx.lineTo(x + mw * 0.4, hz - mh * rng.range(0.9, 1.05));
    ctx.lineTo(x + mw * 0.6, hz + 4 * u);
    ctx.closePath();
    ctx.fill();
    ctx.fillStyle = rgba(shade(c, 0.25), 0.8);
    ctx.fillRect(x - mw * 0.42, hz - mh, mw * 0.82, Math.max(1, 2 * u));
    ctx.fillStyle = rgba(shade(c, -0.25), 0.5);
    ctx.beginPath();
    ctx.moveTo(x + mw * 0.1, hz - mh);
    ctx.lineTo(x + mw * 0.4, hz - mh);
    ctx.lineTo(x + mw * 0.6, hz + 4 * u);
    ctx.lineTo(x + mw * 0.2, hz + 4 * u);
    ctx.closePath();
    ctx.fill();
  }
}

function rockSpires(ctx: Ctx, w: number, hz: number, pal: Pal, rng: Rng, u: number): void {
  for (let i = 0; i < 6; i++) {
    const x = rng.next() * w, sw = rng.range(10, 22) * u, sh = rng.range(20, 46) * u;
    const c = mix(pal.far3, pal.haze, 0.35);
    ctx.fillStyle = c;
    ctx.beginPath();
    ctx.moveTo(x - sw, hz + 4 * u);
    ctx.lineTo(x - sw * 0.35, hz - sh);
    ctx.lineTo(x + sw * 0.15, hz - sh * 0.92);
    ctx.lineTo(x + sw, hz + 4 * u);
    ctx.closePath();
    ctx.fill();
    ctx.fillStyle = rgba(shade(c, -0.3), 0.45);
    ctx.beginPath();
    ctx.moveTo(x + sw * 0.15, hz - sh * 0.92);
    ctx.lineTo(x + sw, hz + 4 * u);
    ctx.lineTo(x + sw * 0.1, hz + 4 * u);
    ctx.closePath();
    ctx.fill();
  }
}

function dunes(ctx: Ctx, w: number, hz: number, pal: Pal, rng: Rng, u: number): void {
  for (let layer = 0; layer < 2; layer++) {
    const c = layer ? pal.far3 : pal.far2;
    let x = -rng.range(0, 80) * u;
    while (x < w) {
      const dw = rng.range(120, 260) * u, dh = rng.range(10, 22) * u * (layer ? 0.8 : 1);
      const base = hz + (layer ? 10 : 4) * u;
      const peak = x + dw * rng.range(0.35, 0.6);
      ctx.beginPath();
      ctx.moveTo(x, base);
      ctx.quadraticCurveTo(peak - dw * 0.15, base - dh * 1.1, peak, base - dh);
      ctx.quadraticCurveTo(peak + dw * 0.12, base - dh * 0.8, x + dw, base);
      ctx.closePath();
      ctx.fillStyle = mix(c, pal.haze, layer ? 0.1 : 0.3);
      ctx.fill();
      // shadowed lee side
      ctx.beginPath();
      ctx.moveTo(peak, base - dh);
      ctx.quadraticCurveTo(peak + dw * 0.12, base - dh * 0.8, x + dw, base);
      ctx.lineTo(peak + dw * 0.05, base);
      ctx.closePath();
      ctx.fillStyle = rgba(shade(c, -0.25), 0.35);
      ctx.fill();
      x += dw * rng.range(0.55, 0.85);
    }
  }
}

function snowCaps(ctx: Ctx, w: number, ys: number[], step: number, hz: number, pal: Pal): void {
  // white caps over the upper part of the peaks plus blue shadow sides
  let minY = Infinity;
  for (const y of ys) minY = Math.min(minY, y);
  const line = minY + (hz - minY) * 0.45;
  ctx.save();
  ctx.beginPath();
  ctx.moveTo(0, hz);
  ys.forEach((y, i) => ctx.lineTo(i * step, y));
  ctx.lineTo(w, hz);
  ctx.closePath();
  ctx.clip();
  const g = ctx.createLinearGradient(0, minY, 0, line + 6);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.8, 'rgba(255,255,255,0.85)');
  g.addColorStop(1, 'rgba(255,255,255,0)');
  ctx.fillStyle = g;
  ctx.fillRect(0, minY - 2, w, line - minY + 8);
  // shadow facets on the right of each peak
  ctx.fillStyle = rgba(shade(pal.far2, -0.1), 0.35);
  for (let i = 1; i < ys.length - 1; i++) {
    if (ys[i] < ys[i - 1] && ys[i] <= ys[i + 1]) {
      const px = i * step, py = ys[i];
      ctx.beginPath();
      ctx.moveTo(px, py);
      ctx.lineTo(px + (hz - py) * 0.6, hz);
      ctx.lineTo(px + (hz - py) * 0.15, hz);
      ctx.closePath();
      ctx.fill();
    }
  }
  ctx.restore();
}

function volcanoes(ctx: Ctx, w: number, hz: number, pal: Pal, rng: Rng, u: number): void {
  const n = 2;
  for (let i = 0; i < n; i++) {
    const x = (0.25 + i * 0.5 + rng.range(-0.08, 0.08)) * w;
    const vw = rng.range(160, 240) * u, vh = hz * rng.range(0.55, 0.8);
    const top = hz - vh;
    const c = i ? pal.far1 : mix(pal.far1, pal.far2, 0.4);
    ctx.beginPath();
    ctx.moveTo(x - vw * 0.6, hz + 4 * u);
    ctx.quadraticCurveTo(x - vw * 0.2, hz - vh * 0.6, x - vw * 0.08, top);
    ctx.lineTo(x + vw * 0.08, top + 2 * u);
    ctx.quadraticCurveTo(x + vw * 0.22, hz - vh * 0.55, x + vw * 0.6, hz + 4 * u);
    ctx.closePath();
    ctx.fillStyle = c;
    ctx.fill();
    // lava rivulets
    ctx.strokeStyle = 'rgba(255,110,40,0.75)';
    ctx.lineWidth = Math.max(1, 1.6 * u);
    for (let r = 0; r < 3; r++) {
      const sx = x + (r - 1) * vw * 0.05;
      ctx.beginPath();
      ctx.moveTo(sx, top + 3 * u);
      ctx.quadraticCurveTo(sx + (r - 1) * vw * 0.12, top + vh * 0.5, sx + (r - 1) * vw * 0.22 + rng.range(-8, 8) * u, hz);
      ctx.stroke();
    }
    // crater glow + smoke
    const gg = ctx.createRadialGradient(x, top, 0, x, top, vw * 0.4);
    gg.addColorStop(0, 'rgba(255,150,60,0.6)');
    gg.addColorStop(1, 'rgba(255,90,30,0)');
    ctx.fillStyle = gg;
    ctx.beginPath(); ctx.arc(x, top, vw * 0.4, 0, Math.PI * 2); ctx.fill();
    for (let s = 0; s < 5; s++) {
      const sy = top - s * vh * 0.18, sx = x + s * s * 3 * u;
      const r = (14 + s * 9) * u;
      const sg = ctx.createRadialGradient(sx, sy, 0, sx, sy, r);
      sg.addColorStop(0, 'rgba(60,40,40,0.5)');
      sg.addColorStop(1, 'rgba(60,40,40,0)');
      ctx.fillStyle = sg;
      ctx.beginPath(); ctx.arc(sx, sy, r, 0, Math.PI * 2); ctx.fill();
    }
  }
}

// ----- ground --------------------------------------------------------------------------------------------

function paintGround(ctx: Ctx, terrain: TerrainId, pal: Pal, w: number, h: number, hz: number, seed: number): void {
  const res = 3;
  const gw = Math.ceil(w / res), gh = Math.ceil((h - hz) / res) + 1;
  const [gc, gctx] = makeCanvas(gw, gh);
  const img = gctx.createImageData(gw, gh);
  const d = img.data;
  const n1 = new ValueNoise(hashSeed('g1', terrain, seed));
  const n2 = new ValueNoise(hashSeed('g2', terrain, seed));
  const c0 = hexToRgb(pal.g0), c1 = hexToRgb(pal.g1), c2 = hexToRgb(pal.g2), cp = hexToRgb(pal.patch), ch = hexToRgb(pal.haze);
  const scale = 1000 / Math.min(w, h * 1.7);
  const lava = terrain === 'lava', snow = terrain === 'snow', swamp = terrain === 'swamp', sand = terrain === 'sand' || terrain === 'water';
  for (let y = 0; y < gh; y++) {
    const depth = Math.min(1, (y * res) / Math.max(1, h - hz)); // 0 at horizon .. 1 at bottom
    const persp = 0.25 + 0.75 * depth;
    const v = 7 / (depth + 0.16);
    const haze = Math.pow(1 - depth, 4) * 0.42;
    for (let x = 0; x < gw; x++) {
      const px = (x * res - w / 2) * scale;
      const uu = px / (persp * 130);
      let n = n1.fbm(uu * 1.0 + 50, v * 0.55, 4);
      const m = n2.fbm(uu * 0.45 + 9, v * 0.22, 3);
      if (sand) n = n * 0.75 + 0.25 * (0.5 + 0.5 * Math.sin(uu * 2.2 + v * 3.1 + m * 6)); // wind ripples
      // base: dark -> mid -> light
      let r: number, g: number, b: number;
      const t = Math.min(1, Math.max(0, (n - 0.28) / 0.46));
      if (t < 0.5) {
        const k = t * 2;
        r = c0[0] + (c1[0] - c0[0]) * k; g = c0[1] + (c1[1] - c0[1]) * k; b = c0[2] + (c1[2] - c0[2]) * k;
      } else {
        const k = (t - 0.5) * 2;
        r = c1[0] + (c2[0] - c1[0]) * k; g = c1[1] + (c2[1] - c1[1]) * k; b = c1[2] + (c2[2] - c1[2]) * k;
      }
      // large color patches (dry grass, moss, mud, gravel...)
      const pk = Math.max(0, Math.min(1, (m - 0.52) * 4)) * 0.55;
      r += (cp[0] - r) * pk; g += (cp[1] - g) * pk; b += (cp[2] - b) * pk;
      if (swamp) {
        // dark wet patches
        const wet = Math.max(0, Math.min(1, (0.4 - m) * 5)) * 0.5;
        r *= 1 - wet * 0.45; g *= 1 - wet * 0.35; b *= 1 - wet * 0.2;
      }
      if (snow) {
        // cool blue troughs
        const tr = Math.max(0, 0.45 - n) * 0.6;
        r -= 30 * tr; g -= 14 * tr;
      }
      if (lava) {
        // glowing seams along noise ridges
        const ridgeV = 1 - Math.abs(m * 2 - 1);
        const glowK = Math.max(0, (ridgeV - 0.955) / 0.045);
        const rim = Math.max(0, (ridgeV - 0.88) / 0.12) * 0.25;
        r += (255 - r) * (glowK * 0.75 + rim * 0.5); g += (110 - g) * glowK * 0.6 + (60 - g) * rim * 0.2; b += (30 - b) * glowK * 0.5;
      }
      // atmospheric haze toward the horizon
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
  // blend the horizon seam into the distant scenery
  const sh = 10 * (h / 600);
  const sg = ctx.createLinearGradient(0, hz - 1, 0, hz + sh);
  sg.addColorStop(0, rgba(pal.haze, 0.6));
  sg.addColorStop(1, rgba(pal.haze, 0));
  ctx.fillStyle = sg;
  ctx.fillRect(0, hz - 1, w, sh + 1);
}

function paintShore(ctx: Ctx, pal: Pal, w: number, _h: number, hz: number, rng: Rng, u: number): void {
  // shallow water lapping the beach just below the horizon band, foam line, then wet sand
  const noise = new ValueNoise(rng.int(1, 1e9));
  const shoreY = (x: number) => hz + (34 + noise.fbm(x * 0.006 / u, 3, 3) * 34) * u;
  const step = Math.max(2, Math.round(w / 240));
  ctx.beginPath();
  ctx.moveTo(0, hz);
  for (let x = 0; x <= w + step; x += step) ctx.lineTo(x, shoreY(x));
  ctx.lineTo(w, hz);
  ctx.closePath();
  const wg = ctx.createLinearGradient(0, hz, 0, hz + 70 * u);
  wg.addColorStop(0, pal.far3);
  wg.addColorStop(1, mix(pal.far2, '#9fe0d8', 0.55));
  ctx.fillStyle = wg;
  ctx.fill();
  // wet sand band
  ctx.beginPath();
  for (let x = 0; x <= w + step; x += step) (x === 0 ? ctx.moveTo(x, shoreY(x)) : ctx.lineTo(x, shoreY(x)));
  for (let x = w + step; x >= 0; x -= step) ctx.lineTo(x, shoreY(x) + 10 * u);
  ctx.closePath();
  ctx.fillStyle = rgba(shade(pal.g0, -0.15), 0.45);
  ctx.fill();
  // foam
  ctx.strokeStyle = 'rgba(255,255,255,0.8)';
  ctx.lineWidth = Math.max(1, 2 * u);
  ctx.beginPath();
  for (let x = 0; x <= w + step; x += step) (x === 0 ? ctx.moveTo(x, shoreY(x)) : ctx.lineTo(x, shoreY(x)));
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,255,255,0.35)';
  ctx.beginPath();
  for (let x = 0; x <= w + step; x += step) { const y = shoreY(x) - 7 * u + Math.sin(x * 0.05 / u) * 1.5 * u; (x === 0 ? ctx.moveTo(x, y) : ctx.lineTo(x, y)); }
  ctx.stroke();
}

// ----- decor ---------------------------------------------------------------------------------------------

interface Decor { x: number; y: number; s: number; kind: string; r: number; }

function paintDecor(ctx: Ctx, terrain: TerrainId, pal: Pal, w: number, h: number, hz: number, rng: Rng, u: number): void {
  const items: Decor[] = [];
  const area = (w * (h - hz)) / (1000 * 600 * u * u * 0.6);
  const add = (kind: string, count: number, minDepth = 0.04) => {
    for (let i = 0; i < count * area; i++) {
      const depth = minDepth + (1 - minDepth) * Math.pow(rng.next(), 0.8);
      const y = hz + depth * (h - hz);
      items.push({ x: rng.next() * w, y, s: (0.3 + 0.7 * depth) * u, kind, r: rng.next() });
    }
  };
  switch (terrain) {
    case 'grass': add('tuft', 160); add('flower', 60); add('stone', 16); add('clover', 30); break;
    case 'dirt': add('pebble', 90); add('drytuft', 60); add('stone', 18); add('crack', 14); break;
    case 'sand': add('pebble', 40); add('drytuft', 18); add('shell', 10); add('stone', 10); break;
    case 'snow': add('drift', 40); add('ice', 14); add('stone', 12); add('twig', 16); break;
    case 'swamp': add('puddle', 22); add('reed', 50); add('tuft', 70); add('lily', 12); break;
    case 'rough': add('pebble', 120); add('stone', 30); add('drytuft', 40); add('crack', 20); break;
    case 'lava': add('crack', 40); add('pebble', 60); add('ember', 30); add('stone', 14); break;
    case 'water': add('pebble', 40); add('shell', 18); add('tuft', 40, 0.4); add('stone', 10); break;
  }
  // puddles and cracks lie flat: draw them first
  items.sort((a, b) => (flat(a.kind) === flat(b.kind) ? a.y - b.y : flat(a.kind) ? -1 : 1));
  for (const it of items) drawDecor(ctx, it, pal, terrain);
}

function flat(kind: string): boolean {
  return kind === 'puddle' || kind === 'crack' || kind === 'drift' || kind === 'ice' || kind === 'lily' || kind === 'clover';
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
      const n = 4 + Math.floor(r * 4);
      for (let i = 0; i < n; i++) {
        const a = -Math.PI / 2 + (i / (n - 1) - 0.5) * 1.4;
        const len = (7 + ((i * 37 + r * 50) % 6)) * s;
        ctx.strokeStyle = i % 2 ? c : shade(c, 0.2);
        ctx.lineWidth = Math.max(0.8, 1.5 * s);
        ctx.beginPath();
        ctx.moveTo(x + (i - n / 2) * 0.9 * s, y);
        ctx.quadraticCurveTo(x + Math.cos(a) * len * 0.4, y + Math.sin(a) * len * 0.6, x + Math.cos(a) * len, y + Math.sin(a) * len);
        ctx.stroke();
      }
      break;
    }
    case 'flower': {
      const cols = ['#f4f0e0', '#f2d04a', '#e88aa0', '#b8a0e8'];
      const c = cols[Math.floor(r * cols.length)];
      ctx.strokeStyle = shade(pal.tuft, 0.1);
      ctx.lineWidth = Math.max(0.6, s);
      ctx.beginPath(); ctx.moveTo(x, y); ctx.lineTo(x + s, y - 6 * s); ctx.stroke();
      ctx.fillStyle = c;
      for (let k = 0; k < 5; k++) {
        const a = (k / 5) * Math.PI * 2;
        ctx.beginPath(); ctx.arc(x + s + Math.cos(a) * 1.5 * s, y - 6 * s + Math.sin(a) * 1.5 * s, 1.2 * s, 0, Math.PI * 2); ctx.fill();
      }
      ctx.fillStyle = '#e8b030';
      ctx.beginPath(); ctx.arc(x + s, y - 6 * s, 0.8 * s, 0, Math.PI * 2); ctx.fill();
      break;
    }
    case 'clover': {
      ctx.fillStyle = rgba(shade(pal.g2, 0.1), 0.4);
      for (let k = 0; k < 6; k++) {
        ctx.beginPath(); ctx.ellipse(x + (k % 3) * 4 * s, y + Math.floor(k / 3) * 2.5 * s, 2.4 * s, 1.3 * s, 0, 0, Math.PI * 2); ctx.fill();
      }
      break;
    }
    case 'pebble':
    case 'stone': {
      const big = it.kind === 'stone';
      const rx = (big ? 6 + r * 7 : 1.5 + r * 2.5) * s, ry = rx * 0.6;
      const c = shade(pal.stone, (r - 0.5) * 0.3);
      // shadow to the bottom-right
      ctx.fillStyle = 'rgba(0,0,0,0.22)';
      ctx.beginPath(); ctx.ellipse(x + rx * 0.3, y + ry * 0.35, rx * 1.05, ry * 0.7, 0, 0, Math.PI * 2); ctx.fill();
      const g = ctx.createRadialGradient(x - rx * 0.35, y - ry * 0.6, 0, x, y - ry * 0.2, rx * 1.1);
      g.addColorStop(0, shade(c, 0.3));
      g.addColorStop(1, shade(c, -0.25));
      ctx.fillStyle = g;
      ctx.beginPath(); ctx.ellipse(x, y - ry * 0.3, rx, ry, 0, 0, Math.PI * 2); ctx.fill();
      if (big) {
        ctx.strokeStyle = rgba(shade(c, -0.5), 0.6);
        ctx.lineWidth = Math.max(0.6, 0.8 * s);
        ctx.stroke();
        if (terrain === 'snow') {
          ctx.fillStyle = 'rgba(255,255,255,0.9)';
          ctx.beginPath(); ctx.ellipse(x - rx * 0.1, y - ry * 0.75, rx * 0.75, ry * 0.4, 0, Math.PI, Math.PI * 2); ctx.fill();
        } else if (terrain === 'grass' || terrain === 'swamp') {
          ctx.fillStyle = rgba('#6f8a3a', 0.6);
          ctx.beginPath(); ctx.ellipse(x - rx * 0.3, y - ry * 0.7, rx * 0.4, ry * 0.25, -0.2, 0, Math.PI * 2); ctx.fill();
        }
      }
      break;
    }
    case 'crack': {
      const lava = terrain === 'lava';
      const len = (14 + r * 22) * s;
      const pts: [number, number][] = [[x - len / 2, y]];
      for (let k = 1; k <= 5; k++) pts.push([x - len / 2 + (len * k) / 5, y + Math.sin(k * 2.3 + r * 9) * 2.2 * s]);
      if (lava) {
        ctx.strokeStyle = 'rgba(255,90,20,0.35)';
        ctx.lineWidth = 5 * s;
        poly(ctx, pts); ctx.stroke();
        ctx.strokeStyle = 'rgba(255,170,60,0.9)';
        ctx.lineWidth = Math.max(0.8, 1.6 * s);
        poly(ctx, pts); ctx.stroke();
      } else {
        ctx.strokeStyle = rgba(shade(pal.g0, -0.45), 0.5);
        ctx.lineWidth = Math.max(0.6, 1.1 * s);
        poly(ctx, pts); ctx.stroke();
        ctx.strokeStyle = rgba(shade(pal.g2, 0.2), 0.35);
        ctx.translate(0, 1.2 * s);
        poly(ctx, pts); ctx.stroke();
      }
      break;
    }
    case 'ember': {
      const g = ctx.createRadialGradient(x, y, 0, x, y, 5 * s);
      g.addColorStop(0, 'rgba(255,200,90,0.9)');
      g.addColorStop(1, 'rgba(255,80,20,0)');
      ctx.fillStyle = g;
      ctx.beginPath(); ctx.arc(x, y, 5 * s, 0, Math.PI * 2); ctx.fill();
      break;
    }
    case 'drift': {
      const rx = (16 + r * 26) * s, ry = rx * 0.22;
      const g = ctx.createLinearGradient(x, y - ry, x, y + ry);
      g.addColorStop(0, 'rgba(255,255,255,0.85)');
      g.addColorStop(1, 'rgba(180,200,225,0.5)');
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.moveTo(x - rx, y + ry * 0.5);
      ctx.quadraticCurveTo(x - rx * 0.3, y - ry * 1.6, x + rx * 0.2, y - ry * 0.8);
      ctx.quadraticCurveTo(x + rx * 0.7, y - ry * 0.2, x + rx, y + ry * 0.5);
      ctx.closePath();
      ctx.fill();
      break;
    }
    case 'ice': {
      const rx = (10 + r * 16) * s, ry = rx * 0.3;
      ctx.fillStyle = 'rgba(170,215,240,0.45)';
      ctx.beginPath(); ctx.ellipse(x, y, rx, ry, 0, 0, Math.PI * 2); ctx.fill();
      ctx.strokeStyle = 'rgba(255,255,255,0.7)';
      ctx.lineWidth = Math.max(0.6, s);
      ctx.beginPath(); ctx.moveTo(x - rx * 0.5, y - ry * 0.2); ctx.lineTo(x - rx * 0.1, y - ry * 0.4); ctx.stroke();
      break;
    }
    case 'twig': {
      ctx.strokeStyle = 'rgba(80,60,40,0.7)';
      ctx.lineWidth = Math.max(0.6, 1.1 * s);
      ctx.beginPath(); ctx.moveTo(x, y); ctx.lineTo(x + 6 * s, y - 7 * s); ctx.moveTo(x + 3 * s, y - 3.5 * s); ctx.lineTo(x + 7 * s, y - 4 * s); ctx.stroke();
      break;
    }
    case 'puddle': {
      const rx = (16 + r * 30) * s, ry = rx * 0.28;
      ctx.fillStyle = 'rgba(30,40,30,0.25)';
      ctx.beginPath(); ctx.ellipse(x + 1.5 * s, y + 1.5 * s, rx * 1.04, ry * 1.1, 0, 0, Math.PI * 2); ctx.fill();
      const g = ctx.createLinearGradient(x, y - ry, x, y + ry);
      g.addColorStop(0, '#5f7f74');
      g.addColorStop(1, '#2e4038');
      ctx.fillStyle = g;
      ctx.beginPath(); ctx.ellipse(x, y, rx, ry, 0, 0, Math.PI * 2); ctx.fill();
      ctx.strokeStyle = 'rgba(200,220,200,0.35)';
      ctx.lineWidth = Math.max(0.6, s);
      ctx.beginPath(); ctx.ellipse(x - rx * 0.2, y - ry * 0.3, rx * 0.4, ry * 0.25, 0, Math.PI * 1.1, Math.PI * 1.9); ctx.stroke();
      break;
    }
    case 'lily': {
      ctx.fillStyle = rgba('#6f9a4a', 0.75);
      ctx.beginPath(); ctx.ellipse(x, y, 4 * s, 1.8 * s, 0, 0.3, Math.PI * 2 - 0.1); ctx.lineTo(x, y); ctx.fill();
      if (r > 0.6) { ctx.fillStyle = '#f0c8d8'; ctx.beginPath(); ctx.arc(x + s, y - s, 1.4 * s, 0, Math.PI * 2); ctx.fill(); }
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
          ctx.beginPath(); ctx.ellipse(bx + (i - n / 2) * 1.1 * s, y - hgt + 3 * s, 1.3 * s, 3 * s, 0.1, 0, Math.PI * 2); ctx.fill();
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

function poly(ctx: Ctx, pts: [number, number][]): void {
  ctx.beginPath();
  pts.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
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
  // canvas: 3R wide, 3.4R tall; anchor (hex center) at (1.5R, 2.55R)
  const W = Math.ceil(R * 3), H = Math.ceil(R * 3.4);
  const [c, ctx] = makeCanvas(W, H);
  const ox = W / 2, oy = R * 2.55;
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
  const s = R / 30; // drawing unit: obstacle art is authored for a 30px hex radius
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
