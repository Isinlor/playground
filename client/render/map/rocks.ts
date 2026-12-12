// Mountain massifs and boulder groups (agent: map-art).
// Massifs are rendered from procedural height fields (see massif.ts) with lit left faces, shadowed right
// faces, ridge lines, strata/snow/moss/ember details per style, and scree at the foot. Styles follow
// the terrain.
import type { Ctx } from '../paint';
import { Prng } from './noise';
import { cachedSprite, makeSprite, type Sprite } from './sprite';
import { renderMassif, type MassifStyle, type RGB } from './massif';

export type MtnStyle = 'stone' | 'sandstone' | 'snowy' | 'mossy' | 'ochre' | 'basalt' | 'earth';

interface RockPal {
  lit: string; mid: string; dark: string; deep: string; outline: string;
  snow: boolean; base: 'grass' | 'sand' | 'snow' | 'swamp' | 'dry' | 'lava' | 'earth';
}

const PALS: Record<MtnStyle, RockPal> = {
  stone: { lit: '#bdb19c', mid: '#8b8070', dark: '#5d5449', deep: '#403932', outline: '#2e2822', snow: false, base: 'grass' },
  earth: { lit: '#b39c80', mid: '#82705a', dark: '#57493a', deep: '#3d3226', outline: '#2b2219', snow: false, base: 'earth' },
  sandstone: { lit: '#ecb67e', mid: '#c48250', dark: '#8e5634', deep: '#663a20', outline: '#4b2816', snow: false, base: 'sand' },
  snowy: { lit: '#adb9c9', mid: '#7c889c', dark: '#525d70', deep: '#3a4354', outline: '#2a3140', snow: true, base: 'snow' },
  mossy: { lit: '#8e9878', mid: '#636d54', dark: '#424a37', deep: '#2f3528', outline: '#22271c', snow: false, base: 'swamp' },
  ochre: { lit: '#cdab7e', mid: '#9a7a52', dark: '#6a5036', deep: '#4c3926', outline: '#38291b', snow: false, base: 'dry' },
  basalt: { lit: '#6e5e56', mid: '#483c37', dark: '#2b2321', deep: '#1c1615', outline: '#120d0c', snow: false, base: 'lava' },
};

/** Mountain/boulder style for a terrain index (TERRAIN_IDS order). */
export function mountainStyleFor(terrain: number): MtnStyle {
  return (['stone', 'earth', 'sandstone', 'snowy', 'mossy', 'ochre', 'basalt', 'stone'] as MtnStyle[])[terrain] ?? 'stone';
}

const hx = (c: string): RGB => {
  const n = parseInt(c.slice(1), 16);
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
};

const MASSIF: Record<MtnStyle, MassifStyle> = {
  stone: { ramp: ['#3a332d', '#5d5449', '#8b8070', '#b9ad98', '#e2d8c4'].map(hx), outline: hx('#2b241e'), snow: 0.86, foot: hx('#5d8a3a') },
  earth: { ramp: ['#3a3024', '#5a4a38', '#86725a', '#b39c80', '#dcc8aa'].map(hx), outline: hx('#2a2018'), snow: 0.88, foot: hx('#7a6446') },
  sandstone: { ramp: ['#5a321c', '#8a5232', '#c07c4a', '#e8ad74', '#f8d6a4'].map(hx), outline: hx('#4a2614'), snow: 9, foot: hx('#d8b87c'), strata: true, mesa: true },
  snowy: { ramp: ['#353d4c', '#525d70', '#7c889c', '#a9b5c6', '#d6dee8'].map(hx), outline: hx('#283040'), snow: 0.42, foot: hx('#e6edf5') },
  mossy: { ramp: ['#2c3226', '#434b38', '#646e54', '#8d977a', '#b7bea2'].map(hx), outline: hx('#20251a'), snow: 9, foot: hx('#4d5434'), moss: true },
  ochre: { ramp: ['#46341f', '#6a5036', '#9a7a52', '#c9a77a', '#ead2aa'].map(hx), outline: hx('#35271a'), snow: 9, foot: hx('#9c865a') },
  basalt: { ramp: ['#0e0a09', '#1d1716', '#322927', '#4f433d', '#6e5f56'].map(hx), outline: hx('#100b0a'), snow: 9, foot: hx('#2c1f19'), lava: true },
};

const VARIANTS = { main: 6, hump: 4, saddle: 4 };

/**
 * Cached mountain sprite. saddle = lower connecting ridge placed between neighbouring mountain tiles;
 * hump = broad lower massif used inside ranges between the tall summits.
 */
export function mountainSprite(style: MtnStyle, variant: number, T: number, saddle: boolean, hump = false): Sprite {
  const kind = saddle ? 'saddle' : hump ? 'hump' : 'main';
  const v = variant % VARIANTS[kind];
  const key = `mtn|${style}|${kind}|${v}|${Math.round(T)}`;
  return cachedSprite(key, () => {
    const k = T / 48;
    const w = Math.ceil(T * 1.9), h = Math.ceil(T * 2.0);
    const ax = w / 2, ay = h - Math.ceil(5 * k);
    const seed = v * 1543 + (kind === 'saddle' ? 77 : kind === 'hump' ? 191 : 0) + style.length * 9173 + style.charCodeAt(1) * 13;
    const mc = renderMassif(MASSIF[style], seed, k, kind, w, h, ax, ay);
    const r = new Prng(seed ^ 0x5c4ee);
    return makeSprite(w, h, ax, ay, (ctx) => {
      ctx.drawImage(mc, -ax, -ay);
      drawFoot(ctx, k, r, PALS[style], kind === 'saddle' ? 26 : 34);
      if (style === 'basalt') {
        // red glow seeping from the foot of basalt massifs
        const g = ctx.createRadialGradient(0, -2 * k, 0, 0, -2 * k, 34 * k);
        g.addColorStop(0, 'rgba(255,90,20,0.28)');
        g.addColorStop(1, 'rgba(255,60,0,0)');
        ctx.fillStyle = g;
        ctx.globalCompositeOperation = 'lighter';
        ctx.beginPath();
        ctx.ellipse(0, -2 * k, 34 * k, 12 * k, 0, 0, Math.PI * 2);
        ctx.fill();
        ctx.globalCompositeOperation = 'source-over';
      }
    });
  });
}

/** Cached boulder-group sprite; anchor = centre of the group's foot. */
export function boulderSprite(style: MtnStyle, variant: number, T: number): Sprite {
  const key = `rocks|${style}|${variant}|${Math.round(T)}`;
  return cachedSprite(key, () => {
    const k = T / 48;
    const w = Math.ceil(T * 1.2), h = Math.ceil(T * 1.0);
    const r = new Prng(variant * 4421 + style.length * 31 + 5);
    return makeSprite(w, h, w / 2, h - Math.ceil(4 * k), (ctx) => drawBoulders(ctx, k, r, PALS[style]));
  });
}

interface Pt { x: number; y: number }

/** Scree and vegetation along the foot so the massif sits in the terrain. */
function drawFoot(ctx: Ctx, k: number, r: Prng, pal: RockPal, half: number): void {
  for (let i = 0; i < 9; i++) {
    const x = r.range(-half, half) * k;
    const y = r.range(-3, 1) * k;
    const rx = r.range(1.6, 3.4) * k;
    stone(ctx, x, y, rx, rx * 0.7, pal, k);
  }
  const tuft = { grass: '#4f8f32', swamp: '#5a6a30', earth: '#7a7a36', dry: '#a59a4a', sand: '', snow: '', lava: '' }[pal.base];
  if (tuft) {
    ctx.lineCap = 'round';
    for (let i = 0; i < 7; i++) {
      const x = r.range(-half, half) * k, y = r.range(-1, 1.5) * k;
      for (let j = 0; j < 4; j++) {
        const a = r.range(-0.6, 0.6);
        ctx.strokeStyle = j % 2 ? tuft : 'rgba(20,40,10,0.6)';
        ctx.lineWidth = 1 * k;
        ctx.beginPath();
        ctx.moveTo(x + j * 0.8 * k, y);
        ctx.lineTo(x + j * 0.8 * k + Math.sin(a) * 3.5 * k, y - Math.cos(a) * 3.5 * k);
        ctx.stroke();
      }
    }
  }
  if (pal.base === 'snow') {
    ctx.fillStyle = '#eef4fb';
    for (let i = 0; i < 5; i++) {
      ctx.beginPath();
      ctx.ellipse(r.range(-half, half) * k, r.range(-2, 1) * k, r.range(3, 6) * k, r.range(1.2, 2) * k, 0, 0, Math.PI * 2);
      ctx.fill();
    }
  }
}

function stone(ctx: Ctx, x: number, y: number, rx: number, ry: number, pal: RockPal, k: number): void {
  ctx.fillStyle = 'rgba(0,0,0,0.3)';
  ctx.beginPath();
  ctx.ellipse(x + rx * 0.3, y + ry * 0.5, rx, ry * 0.8, 0, 0, Math.PI * 2);
  ctx.fill();
  const g = ctx.createRadialGradient(x - rx * 0.4, y - ry * 0.5, 0, x, y, rx * 1.2);
  g.addColorStop(0, pal.lit);
  g.addColorStop(0.6, pal.mid);
  g.addColorStop(1, pal.dark);
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.ellipse(x, y, rx, ry, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = pal.outline;
  ctx.lineWidth = 0.7 * k;
  ctx.stroke();
}

function drawBoulders(ctx: Ctx, k: number, r: Prng, pal: RockPal): void {
  const rocks: [number, number, number, number][] = [];
  rocks.push([r.range(-4, 4) * k, -7 * k, r.range(10, 13) * k, r.range(8.5, 10.5) * k]);
  if (r.chance(0.8)) rocks.push([-r.range(10, 13) * k, -3.5 * k, r.range(6, 8) * k, r.range(5, 6.5) * k]);
  if (r.chance(0.8)) rocks.push([r.range(10, 13) * k, -3 * k, r.range(6.5, 8.5) * k, r.range(5, 6.5) * k]);
  if (r.chance(0.6)) rocks.push([r.range(-3, 5) * k, 0, r.range(3.5, 5) * k, r.range(2.8, 3.6) * k]);
  rocks.sort((a, b) => a[1] - b[1]);
  for (const [x, y, rx, ry] of rocks) boulder(ctx, k, r, x, y, rx, ry, pal);
}

function boulder(ctx: Ctx, k: number, r: Prng, cx: number, cy: number, rx: number, ry: number, pal: RockPal): void {
  const n = 9;
  const pts: Pt[] = [];
  for (let i = 0; i < n; i++) {
    const a = (i / n) * Math.PI * 2 + r.range(-0.15, 0.15);
    const rr = r.range(0.86, 1.08);
    let y = cy + Math.sin(a) * ry * rr;
    if (y > cy + ry * 0.55) y = cy + ry * 0.55 + (y - cy - ry * 0.55) * 0.3; // flat bottom
    pts.push({ x: cx + Math.cos(a) * rx * rr, y });
  }
  const p = new Path2D();
  // smooth closed curve through midpoints
  const mid = (a: Pt, b: Pt) => ({ x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 });
  const m0 = mid(pts[n - 1], pts[0]);
  p.moveTo(m0.x, m0.y);
  for (let i = 0; i < n; i++) {
    const m = mid(pts[i], pts[(i + 1) % n]);
    p.quadraticCurveTo(pts[i].x, pts[i].y, m.x, m.y);
  }
  p.closePath();
  const g = ctx.createRadialGradient(cx - rx * 0.4, cy - ry * 0.5, rx * 0.05, cx, cy, rx * 1.15);
  g.addColorStop(0, pal.lit);
  g.addColorStop(0.55, pal.mid);
  g.addColorStop(1, pal.deep);
  ctx.fillStyle = g;
  ctx.fill(p);
  ctx.save();
  ctx.clip(p);
  // facet edge and crack
  ctx.strokeStyle = 'rgba(0,0,0,0.3)';
  ctx.lineWidth = 1.1 * k;
  ctx.beginPath();
  ctx.moveTo(cx + rx * 0.1, cy - ry);
  ctx.quadraticCurveTo(cx + rx * 0.25, cy, cx + rx * 0.05, cy + ry);
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,250,235,0.35)';
  ctx.beginPath();
  ctx.moveTo(cx + rx * 0.1 - 1.2 * k, cy - ry);
  ctx.quadraticCurveTo(cx + rx * 0.25 - 1.2 * k, cy, cx + rx * 0.05 - 1.2 * k, cy + ry);
  ctx.stroke();
  if (pal.base === 'grass' || pal.base === 'swamp') {
    ctx.fillStyle = pal.base === 'grass' ? 'rgba(90,140,50,0.75)' : 'rgba(96,110,52,0.8)';
    for (let i = 0; i < 4; i++) {
      ctx.beginPath();
      ctx.ellipse(cx + r.range(-0.6, 0.3) * rx, cy - ry * r.range(0.55, 0.9), r.range(2, 3.5) * k, r.range(1, 1.8) * k, 0, 0, Math.PI * 2);
      ctx.fill();
    }
  } else if (pal.base === 'snow') {
    ctx.fillStyle = '#f4f8fd';
    ctx.beginPath();
    ctx.ellipse(cx - rx * 0.1, cy - ry * 0.75, rx * 0.85, ry * 0.45, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = 'rgba(160,185,215,0.7)';
    ctx.beginPath();
    ctx.ellipse(cx + rx * 0.35, cy - ry * 0.55, rx * 0.4, ry * 0.2, 0, 0, Math.PI * 2);
    ctx.fill();
  } else if (pal.base === 'lava') {
    ctx.globalCompositeOperation = 'lighter';
    ctx.strokeStyle = 'rgba(255,120,30,0.7)';
    ctx.lineWidth = 0.9 * k;
    ctx.beginPath();
    ctx.moveTo(cx - rx * 0.5, cy - ry * 0.1);
    ctx.lineTo(cx - rx * 0.1, cy + ry * 0.2);
    ctx.lineTo(cx + rx * 0.3, cy + ry * 0.1);
    ctx.stroke();
    ctx.globalCompositeOperation = 'source-over';
  } else if (pal.base === 'sand') {
    ctx.strokeStyle = 'rgba(110,70,30,0.35)';
    ctx.lineWidth = 0.8 * k;
    for (let i = 0; i < 3; i++) {
      const y = cy - ry * 0.5 + i * ry * 0.4;
      ctx.beginPath();
      ctx.moveTo(cx - rx, y);
      ctx.lineTo(cx + rx, y + 1 * k);
      ctx.stroke();
    }
  }
  ctx.restore();
  ctx.strokeStyle = pal.outline;
  ctx.lineWidth = 1.2 * k;
  ctx.stroke(p);
}
