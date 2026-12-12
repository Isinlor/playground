// Adventure-map sites: mines, dwellings, resource piles, chest, artifact pedestal, shrine, statue, well and
// portal (agent: map-art). Static parts are baked once per variant and tile size; the returned "spots"
// tell objects.ts where to draw cheap per-frame overlays (flags, glows, sparkles, flames, swirls).
import type { CreatureDef, ResourceId, PrimaryStat } from '../../../shared/types';
import { makeCanvas, shade, mix, type Ctx } from '../paint';
import { Prng } from './noise';
import { cachedSprite, type Sprite } from './sprite';
import { renderMassif, type MassifStyle, type RGB } from './massif';
import { treeSprite, type TreeKind } from './trees';
import {
  DX, DY, archDoor, blobShadow, box, coneRoof, cylinder, fillPath, gableFront, gableRoof, mat, poly, pyramidRoof,
  windowLit, type Mat,
} from './kit';
import type { FireSpot, FlagSpot, GlowSpot } from './towns';

export interface SiteArt {
  sprite: Sprite;
  flag: FlagSpot | null;
  glows: GlowSpot[];
  /** Twinkling sparkle points (x, y, size). */
  sparkles: [number, number, number][];
  fires: FireSpot[];
}

const cache = new Map<string, SiteArt>();

function site(key: string, w: number, h: number, ax: number, ay: number, draw: (ctx: Ctx, a: SiteArt) => void): SiteArt {
  let a = cache.get(key);
  if (a) return a;
  const art: SiteArt = { sprite: { c: null as unknown as HTMLCanvasElement, ax, ay }, flag: null, glows: [], sparkles: [], fires: [] };
  art.sprite = cachedSprite(key, () => {
    const [c, ctx] = makeCanvas(w, h);
    ctx.translate(ax, ay);
    draw(ctx, art);
    return { c, ax, ay };
  });
  cache.set(key, art);
  return art;
}

const hx = (c: string): RGB => {
  const n = parseInt(c.slice(1), 16);
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
};

const HILL: MassifStyle = { ramp: ['#2e261e', '#4c3e30', '#725e48', '#9a8466', '#c2ae8a'].map(hx), outline: hx('#221a12'), snow: 9, foot: hx('#5e6e34'), moss: true };
const PALE: MassifStyle = { ramp: ['#4e4860', '#6e6888', '#9890b0', '#c4bcd8', '#e8e2f4'].map(hx), outline: hx('#363048'), snow: 9, foot: hx('#7a7a5a'), strata: true };
const ORE: MassifStyle = { ramp: ['#2a2622', '#463e38', '#6a5e54', '#928472', '#b8aa94'].map(hx), outline: hx('#1c1814'), snow: 9, foot: hx('#5e6a38'), strata: true };
const CAVE: MassifStyle = { ramp: ['#2e2a26', '#4a443c', '#6e665a', '#968c7c', '#bcb2a0'].map(hx), outline: hx('#1e1a16'), snow: 9, foot: hx('#5e6a38') };

function hill(ctx: Ctx, T: number, st: MassifStyle, seed: number, dx: number, dy: number, scale = 1): void {
  const k = (T / 48) * scale;
  const w = Math.ceil(T * 1.9 * scale), h = Math.ceil(T * 1.7 * scale);
  const c = renderMassif(st, seed, k, 'hump', w, h, w / 2, h - 2);
  ctx.drawImage(c, Math.round(dx - w / 2), Math.round(dy - (h - 2)));
}

// ------------------------------------------------------------------------------------------------
// mines (2x2, entrance on the bottom-right visit tile). Anchor = bottom-centre of the footprint.

export function mineArt(res: ResourceId, T: number): SiteArt {
  const w = Math.ceil(T * 2.4), h = Math.ceil(T * 2.75);
  return site(`mine|${res}|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.15), (ctx, a) => {
    const k = T / 48, u = T;
    if (res === 'gold') goldMine(ctx, k, u, a);
    else if (res === 'wood') lumberCamp(ctx, k, u, a);
    else if (res === 'ore') orePit(ctx, k, u, a);
    else if (res === 'aether') aetherSpring(ctx, k, u, a);
    else moonQuarry(ctx, k, u, a);
  });
}

function timberEntrance(ctx: Ctx, k: number, x: number, yb: number, w: number, h: number): void {
  // dark tunnel mouth framed with timber posts and a lintel
  const mouth = new Path2D();
  mouth.moveTo(x - w / 2, yb);
  mouth.lineTo(x - w / 2 + 1 * k, yb - h * 0.8);
  mouth.quadraticCurveTo(x, yb - h * 1.05, x + w / 2 - 1 * k, yb - h * 0.8);
  mouth.lineTo(x + w / 2, yb);
  mouth.closePath();
  const g = ctx.createLinearGradient(0, yb - h, 0, yb);
  g.addColorStop(0, '#080604');
  g.addColorStop(1, '#2a1e14');
  fillPath(ctx, mouth, g, '#1a120a', 0.8 * k);
  const wood = mat('#8a6238', '#3a2410');
  box(ctx, k, x - w / 2 - 1.2 * k, yb, 2.6 * k, h * 0.92, 2 * k, wood, 'plank', wood);
  box(ctx, k, x + w / 2 - 1.4 * k, yb, 2.6 * k, h * 0.92, 2 * k, wood, 'plank', wood);
  box(ctx, k, x - w / 2 - 2.4 * k, yb - h * 0.92, w + 5 * k, 2.6 * k, 2 * k, wood, 'log', wood);
}

function rails(ctx: Ctx, k: number, x0: number, y0: number, x1: number, y1: number): void {
  const n = Math.max(3, Math.round(Math.hypot(x1 - x0, y1 - y0) / (3 * k)));
  const ang = Math.atan2(y1 - y0, x1 - x0);
  const nx = -Math.sin(ang), ny = Math.cos(ang);
  ctx.strokeStyle = '#5a3a1e';
  ctx.lineWidth = 1.2 * k;
  for (let i = 0; i <= n; i++) {
    const f = i / n;
    const x = x0 + (x1 - x0) * f, y = y0 + (y1 - y0) * f;
    ctx.beginPath();
    ctx.moveTo(x - nx * 3 * k, y - ny * 3 * k);
    ctx.lineTo(x + nx * 3 * k, y + ny * 3 * k);
    ctx.stroke();
  }
  ctx.strokeStyle = '#8a8a90';
  ctx.lineWidth = 0.8 * k;
  for (const s of [-1.9, 1.9]) {
    ctx.beginPath();
    ctx.moveTo(x0 + nx * s * k, y0 + ny * s * k);
    ctx.lineTo(x1 + nx * s * k, y1 + ny * s * k);
    ctx.stroke();
  }
}

function cart(ctx: Ctx, k: number, x: number, yb: number, load: 'gold' | 'ore' | 'stone'): [number, number][] {
  blobShadow(ctx, x + 2 * k, yb + 1 * k, 9 * k, 2.6 * k, 0.4);
  const iron = mat('#6a6a72', '#26262c');
  // wheels
  for (const wx of [-4.5, 4.5]) {
    ctx.fillStyle = '#2a2a30';
    ctx.beginPath();
    ctx.arc(x + wx * k, yb - 1.8 * k, 2.2 * k, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = '#7a7a84';
    ctx.beginPath();
    ctx.arc(x + wx * k - 0.4 * k, yb - 2.2 * k, 0.8 * k, 0, Math.PI * 2);
    ctx.fill();
  }
  const body = poly([x - 8 * k, yb - 9 * k, x + 8 * k, yb - 9 * k, x + 6.5 * k, yb - 2.5 * k, x - 6.5 * k, yb - 2.5 * k]);
  const g = ctx.createLinearGradient(x - 8 * k, 0, x + 8 * k, 0);
  g.addColorStop(0, '#8a6038');
  g.addColorStop(1, '#4a2e16');
  fillPath(ctx, body, g, '#2a1a0a', 0.8 * k);
  ctx.fillStyle = iron.base;
  ctx.fillRect(x - 7.6 * k, yb - 8 * k, 15.2 * k, 1.1 * k);
  ctx.fillRect(x - 6.9 * k, yb - 4.4 * k, 13.8 * k, 1.1 * k);
  // load heap
  const pts: [number, number][] = [];
  const r = new Prng(load.length * 77);
  for (let i = 0; i < 16; i++) {
    const px = x + r.range(-6.5, 6.5) * k;
    const py = yb - 9 * k - r.range(0, 3.6) * k * (1 - Math.abs(px - x) / (8 * k));
    const s = r.range(1.3, 2.2) * k;
    if (load === 'gold') {
      const gg = ctx.createRadialGradient(px - s * 0.4, py - s * 0.4, 0, px, py, s * 1.2);
      gg.addColorStop(0, '#fff6b0');
      gg.addColorStop(0.5, '#f0c440');
      gg.addColorStop(1, '#9a6a10');
      ctx.fillStyle = gg;
    } else if (load === 'ore') {
      ctx.fillStyle = r.chance(0.3) ? '#8a4a2a' : r.chance(0.5) ? '#4a4a54' : '#62626e';
    } else ctx.fillStyle = r.chance(0.5) ? '#e4dff0' : '#c8c2d8';
    ctx.beginPath();
    ctx.arc(px, py, s, 0, Math.PI * 2);
    ctx.fill();
    if (i % 4 === 0) pts.push([px, py - s * 0.4]);
  }
  return pts;
}

function lantern(ctx: Ctx, k: number, x: number, yb: number, a: SiteArt): void {
  ctx.strokeStyle = '#3a2814';
  ctx.lineWidth = 1.2 * k;
  ctx.beginPath();
  ctx.moveTo(x, yb);
  ctx.lineTo(x, yb - 12 * k);
  ctx.lineTo(x + 3 * k, yb - 12 * k);
  ctx.stroke();
  ctx.fillStyle = '#ffe08a';
  ctx.fillRect(x + 2 * k, yb - 11.5 * k, 2.2 * k, 3 * k);
  ctx.strokeStyle = '#2a1a0a';
  ctx.lineWidth = 0.5 * k;
  ctx.strokeRect(x + 2 * k, yb - 11.5 * k, 2.2 * k, 3 * k);
  a.glows.push({ x: x + 3.1 * k, y: yb - 10 * k, r: 7 * k, color: '255,200,110' });
}

function goldMine(ctx: Ctx, k: number, u: number, a: SiteArt): void {
  hill(ctx, u, HILL, 811, -0.12 * u, -0.26 * u, 1.12);
  timberEntrance(ctx, k, 0.38 * u, -0.38 * u, 0.3 * u, 0.32 * u);
  rails(ctx, k, 0.38 * u, -0.38 * u, 0.62 * u, -0.02 * u);
  const pts = cart(ctx, k, 0.6 * u, -0.02 * u, 'gold');
  a.sparkles.push(...pts.map(([x, y]) => [x, y, 1] as [number, number, number]));
  lantern(ctx, k, 0.14 * u, -0.3 * u, a);
  // spilled nuggets
  for (const [x, y] of [[0.3, -0.05], [0.82, -0.1], [0.45, 0.02]]) nugget(ctx, k, x * u, y * u);
  a.flag = { x: -0.18 * u, y: -1.0 * u, h: 14 * k, dir: 1, s: 1 };
}

function nugget(ctx: Ctx, k: number, x: number, y: number): void {
  const g = ctx.createRadialGradient(x - 0.6 * k, y - 0.6 * k, 0, x, y, 2 * k);
  g.addColorStop(0, '#fff6b0');
  g.addColorStop(0.5, '#e8b830');
  g.addColorStop(1, '#8a5a0a');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.ellipse(x, y, 1.8 * k, 1.3 * k, 0, 0, Math.PI * 2);
  ctx.fill();
}

function logEnd(ctx: Ctx, k: number, x: number, y: number, r: number): void {
  ctx.fillStyle = '#5a3a1e';
  ctx.beginPath();
  ctx.ellipse(x, y, r, r * 0.95, 0, 0, Math.PI * 2);
  ctx.fill();
  const g = ctx.createRadialGradient(x - r * 0.3, y - r * 0.3, 0, x, y, r);
  g.addColorStop(0, '#f0d4a0');
  g.addColorStop(0.7, '#d0a468');
  g.addColorStop(1, '#a87a44');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.ellipse(x, y, r * 0.82, r * 0.78, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = 'rgba(120,80,40,0.6)';
  ctx.lineWidth = 0.5 * k;
  ctx.beginPath();
  ctx.ellipse(x, y, r * 0.45, r * 0.42, 0, 0, Math.PI * 2);
  ctx.stroke();
}

/** Stack of logs lying across, ends facing the viewer. */
function logPile(ctx: Ctx, k: number, x: number, yb: number, rows: number[], r: number): void {
  blobShadow(ctx, x + 3 * k, yb, (rows[0] * r) + 3 * k, 3 * k, 0.4);
  let y = yb - r;
  for (let row = 0; row < rows.length; row++) {
    const n = rows[row];
    for (let i = 0; i < n; i++) {
      const lx = x + (i - (n - 1) / 2) * r * 2;
      // bark visible behind the end (log recedes up-right)
      const bark = poly([lx - r, y, lx - r + DX * 8 * k, y + DY * 8 * k, lx + r + DX * 8 * k, y + DY * 8 * k, lx + r, y]);
      fillPath(ctx, bark, '#6a4424', '#2e1a0a', 0.6 * k);
      logEnd(ctx, k, lx, y, r);
    }
    y -= r * 1.75;
  }
}

function lumberCamp(ctx: Ctx, k: number, u: number, a: SiteArt): void {
  // the forest edge behind the camp, back row first
  const trees: [TreeKind, number, number, number][] = [
    ['pine', 2, -0.95, -1.34], ['pine', 5, -0.6, -1.46], ['oak2', 3, -0.18, -1.42], ['pine', 1, 0.2, -1.5],
    ['pine', 6, 0.55, -1.38], ['oak2', 1, 0.9, -1.2], ['pine', 3, -1.0, -0.98],
  ];
  for (const [kind, v, x, y] of trees) {
    const s = treeSprite(kind, v, u);
    blobShadow(ctx, x * u + 2 * k, y * u, 7 * k, 2.4 * k, 0.3);
    ctx.drawImage(s.c, Math.round(x * u - s.ax), Math.round(y * u - s.ay));
  }
  // felled clearing: stumps among the trees
  stump(ctx, k, 0.02 * u, -1.0 * u, false);
  stump(ctx, k, 0.62 * u, -0.92 * u, false);
  // front-gabled log cabin with a plank lean-to
  const wood = mat('#9a6a3c', '#3a2410', 0.3);
  const roof = mat('#7a5634', '#2e1c0c', 0.3);
  blobShadow(ctx, -0.5 * u, -0.5 * u, 0.42 * u, 4 * k, 0.32);
  const cx0 = -0.86 * u, cw = 0.48 * u, cyb = -0.5 * u;
  const lean = mat('#8a5e34', '#2e1c0c', 0.3);
  box(ctx, k, cx0 + cw - 1 * k, cyb, 0.22 * u, 0.2 * u, 0.32 * u, lean, 'plank', lean);
  logPile(ctx, k, cx0 + cw + 0.11 * u, cyb - 1 * k, [3, 2], 2.2 * k);
  gableFront(ctx, k, cx0, cyb, cw, 0.26 * u, 0.5 * u, 0.24 * u, wood, roof, 'log', 'shingle', 3);
  archDoor(ctx, k, cx0 + cw / 2, cyb, 0.13 * u, 0.19 * u, wood, 'dark');
  windowLit(ctx, k, cx0 + cw * 0.18, cyb - 0.17 * u, 2.6 * k, 3 * k, '#ffe08a', wood.outline, false);
  a.glows.push({ x: cx0 + cw * 0.18 + 1.3 * k, y: cyb - 0.17 * u + 1.5 * k, r: 5 * k, color: '255,210,120' });
  // big log stack, saw horse with a log, chopping stumps
  logPile(ctx, k, -0.42 * u, -0.06 * u, [5, 4, 3, 2], 2.9 * k);
  sawHorse(ctx, k, 0.4 * u, -0.36 * u);
  stump(ctx, k, 0.12 * u, -0.06 * u, true);
  stump(ctx, k, 0.76 * u, -0.1 * u, false);
  // wood chips and sawdust
  const r = new Prng(55);
  ctx.fillStyle = 'rgba(224,192,138,0.35)';
  ctx.beginPath();
  ctx.ellipse(0.38 * u, -0.28 * u, 0.22 * u, 0.06 * u, 0, 0, Math.PI * 2);
  ctx.fill();
  for (let i = 0; i < 22; i++) {
    ctx.fillStyle = r.chance(0.5) ? '#e0c08a' : '#b08850';
    ctx.fillRect(0.3 * u + r.range(-16, 16) * k, -0.2 * u + r.range(-5, 7) * k, 1.4 * k, 0.8 * k);
  }
  a.flag = { x: -0.98 * u, y: -0.5 * u, h: 24 * k, dir: 1, s: 1 };
}

function sawHorse(ctx: Ctx, k: number, x: number, yb: number): void {
  blobShadow(ctx, x + 2 * k, yb + 1 * k, 12 * k, 3 * k, 0.35);
  ctx.strokeStyle = '#4a2e16';
  ctx.lineWidth = 1.4 * k;
  for (const sx of [-8, 8]) {
    ctx.beginPath();
    ctx.moveTo(x + sx * k - 3 * k, yb);
    ctx.lineTo(x + sx * k + 2 * k, yb - 8 * k);
    ctx.moveTo(x + sx * k + 3 * k, yb);
    ctx.lineTo(x + sx * k - 2 * k, yb - 8 * k);
    ctx.stroke();
  }
  // the log being sawn
  const lg = ctx.createLinearGradient(0, yb - 12 * k, 0, yb - 6 * k);
  lg.addColorStop(0, '#9a6a3c');
  lg.addColorStop(1, '#5a3a1e');
  fillPath(ctx, poly([x - 13 * k, yb - 11.5 * k, x + 11 * k, yb - 11.5 * k, x + 11 * k, yb - 6.5 * k, x - 13 * k, yb - 6.5 * k]), lg, '#2e1a0a', 0.7 * k);
  logEnd(ctx, k, x + 11 * k, yb - 9 * k, 2.6 * k);
  // two-man saw
  ctx.fillStyle = '#c8ccd4';
  fillPath(ctx, poly([x - 1 * k, yb - 15 * k, x + 1.2 * k, yb - 15 * k, x + 0.6 * k, yb - 5 * k, x - 0.4 * k, yb - 5 * k]), '#c8ccd4', '#5a5e66', 0.5 * k);
  ctx.fillStyle = '#6a4424';
  ctx.fillRect(x - 1.6 * k, yb - 17 * k, 3.4 * k, 2 * k);
}

function stump(ctx: Ctx, k: number, x: number, yb: number, axe: boolean): void {
  blobShadow(ctx, x + 1.5 * k, yb + 0.5 * k, 5 * k, 1.8 * k, 0.35);
  fillPath(ctx, poly([x - 3.6 * k, yb, x - 3.2 * k, yb - 4 * k, x + 3.2 * k, yb - 4 * k, x + 3.6 * k, yb]), '#7a5230', '#2e1a0a', 0.6 * k);
  logEnd(ctx, k, x, yb - 4 * k, 3.2 * k);
  if (axe) {
    ctx.strokeStyle = '#6a4424';
    ctx.lineWidth = 1.2 * k;
    ctx.beginPath();
    ctx.moveTo(x + 0.5 * k, yb - 4.5 * k);
    ctx.lineTo(x + 4.5 * k, yb - 11 * k);
    ctx.stroke();
    fillPath(ctx, poly([x - 0.5 * k, yb - 4 * k, x + 2.6 * k, yb - 6.5 * k, x + 3 * k, yb - 3.6 * k]), '#c8ccd4', '#4a4e56', 0.5 * k);
  }
}

function orePit(ctx: Ctx, k: number, u: number, a: SiteArt): void {
  // a rocky ridge with rusty streaks behind the workings
  hill(ctx, u, ORE, 919, -0.3 * u, -0.86 * u, 0.9);
  hill(ctx, u, ORE, 927, 0.45 * u, -0.8 * u, 0.7);
  // terraced pit: concentric ledges descending to a dark floor
  const cx = -0.02 * u, cy = -0.46 * u;
  blobShadow(ctx, cx, cy + 0.1 * u, 0.85 * u, 0.4 * u, 0.25);
  const rings = [[0.8, 0.38, '#8a8478'], [0.64, 0.3, '#6e685e'], [0.48, 0.22, '#565048'], [0.33, 0.14, '#3e3a34'], [0.19, 0.075, '#24221e']] as const;
  rings.forEach(([rx, ry, col], i) => {
    ctx.fillStyle = col;
    ctx.beginPath();
    ctx.ellipse(cx + i * 0.02 * u, cy + i * 0.035 * u, rx * u, ry * u, 0, 0, Math.PI * 2);
    ctx.fill();
    // lit lip of each ledge (top-left)
    ctx.strokeStyle = 'rgba(255,248,230,0.35)';
    ctx.lineWidth = 1 * k;
    ctx.beginPath();
    ctx.ellipse(cx + i * 0.02 * u, cy + i * 0.035 * u, rx * u, ry * u, 0, Math.PI * 1.05, Math.PI * 1.75);
    ctx.stroke();
    ctx.strokeStyle = 'rgba(20,16,12,0.5)';
    ctx.beginPath();
    ctx.ellipse(cx + i * 0.02 * u, cy + i * 0.035 * u, rx * u, ry * u, 0, Math.PI * 0.05, Math.PI * 0.9);
    ctx.stroke();
  });
  // ore veins glinting in the walls
  const r = new Prng(91);
  for (let i = 0; i < 26; i++) {
    const ang = r.range(0, Math.PI * 2), d = r.range(0.25, 0.75);
    const x = cx + Math.cos(ang) * d * 0.8 * u, y = cy + Math.sin(ang) * d * 0.38 * u;
    ctx.fillStyle = r.chance(0.4) ? '#b0623a' : r.chance(0.5) ? '#9aa0b0' : '#2a2a32';
    ctx.fillRect(x, y, 1.6 * k, 1.2 * k);
    if (i % 5 === 0) a.sparkles.push([x, y, 0.8]);
  }
  // wooden hoist crane over the pit
  ctx.strokeStyle = '#4a2e16';
  ctx.lineWidth = 2 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(-0.62 * u, -0.38 * u);
  ctx.lineTo(-0.5 * u, -1.15 * u);
  ctx.lineTo(0.05 * u, -1.0 * u);
  ctx.moveTo(-0.4 * u, -0.36 * u);
  ctx.lineTo(-0.5 * u, -1.0 * u);
  ctx.stroke();
  ctx.strokeStyle = '#8a6a44';
  ctx.lineWidth = 0.9 * k;
  ctx.beginPath();
  ctx.moveTo(-0.62 * u, -0.38 * u);
  ctx.lineTo(-0.5 * u, -1.15 * u);
  ctx.lineTo(0.05 * u, -1.0 * u);
  ctx.stroke();
  ctx.strokeStyle = '#2a2a2a';
  ctx.lineWidth = 0.6 * k;
  ctx.beginPath();
  ctx.moveTo(0.04 * u, -1.0 * u);
  ctx.lineTo(0.04 * u, -0.62 * u);
  ctx.stroke();
  fillPath(ctx, poly([-0.01 * u, -0.62 * u, 0.09 * u, -0.62 * u, 0.08 * u, -0.54 * u, 0, -0.54 * u]), '#6a4a2a', '#2a1a0a', 0.6 * k);
  // ore heap and cart at the front right
  oreHeap(ctx, k, -0.55 * u, -0.08 * u, 1.1, a);
  cart(ctx, k, 0.55 * u, -0.06 * u, 'ore');
  a.flag = { x: -0.5 * u, y: -1.15 * u, h: 12 * k, dir: 1, s: 1 };
}

function oreHeap(ctx: Ctx, k: number, x: number, yb: number, s: number, a: SiteArt | null): void {
  blobShadow(ctx, x + 2 * k, yb, 11 * k * s, 3 * k * s, 0.4);
  const r = new Prng(Math.round(x * 13 + 7));
  const rocks: [number, number, number][] = [];
  for (let i = 0; i < 11; i++) {
    const px = x + r.range(-8, 8) * k * s;
    const py = yb - r.range(0, 1) * (6 - Math.abs(px - x) / (k * s) * 0.6) * k * s - 1.5 * k;
    rocks.push([px, py, r.range(2, 3.4) * k * s]);
  }
  rocks.sort((p, q) => p[1] - q[1]);
  for (const [px, py, rr] of rocks) {
    const g = ctx.createLinearGradient(px - rr, py - rr, px + rr, py + rr);
    g.addColorStop(0, '#9aa0ae');
    g.addColorStop(0.5, '#5e6270');
    g.addColorStop(1, '#2e3038');
    const p = poly([px - rr, py, px - rr * 0.5, py - rr * 0.8, px + rr * 0.6, py - rr * 0.7, px + rr, py + rr * 0.1, px + rr * 0.4, py + rr * 0.6, px - rr * 0.6, py + rr * 0.55]);
    fillPath(ctx, p, g, '#22242a', 0.6 * k);
    ctx.fillStyle = '#b0623a';
    ctx.fillRect(px - rr * 0.2, py - rr * 0.2, 1.2 * k, 1 * k);
    if (a && r.chance(0.3)) a.sparkles.push([px - rr * 0.4, py - rr * 0.5, 0.8]);
  }
}

function crystal(ctx: Ctx, k: number, x: number, yb: number, w: number, h: number, lean: number, col: string): void {
  const tipX = x + lean * h;
  const left = poly([x - w / 2, yb, x - w / 2 + lean * h * 0.8, yb - h * 0.75, tipX, yb - h, x + lean * h * 0.8, yb - h * 0.75, x, yb + w * 0.15]);
  const right = poly([x, yb + w * 0.15, x + lean * h * 0.8, yb - h * 0.75, tipX, yb - h, x + w / 2 + lean * h * 0.8, yb - h * 0.75, x + w / 2, yb]);
  fillPath(ctx, left, shade(col, 0.35), null, 0);
  fillPath(ctx, right, shade(col, -0.25), null, 0);
  ctx.strokeStyle = shade(col, -0.6);
  ctx.lineWidth = 0.7 * k;
  ctx.lineJoin = 'round';
  ctx.beginPath();
  ctx.moveTo(x - w / 2, yb);
  ctx.lineTo(x - w / 2 + lean * h * 0.8, yb - h * 0.75);
  ctx.lineTo(tipX, yb - h);
  ctx.lineTo(x + w / 2 + lean * h * 0.8, yb - h * 0.75);
  ctx.lineTo(x + w / 2, yb);
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,255,255,0.7)';
  ctx.lineWidth = 0.6 * k;
  ctx.beginPath();
  ctx.moveTo(x - w * 0.25 + lean * h * 0.2, yb - h * 0.2);
  ctx.lineTo(x - w * 0.2 + lean * h * 0.7, yb - h * 0.72);
  ctx.stroke();
}

function aetherSpring(ctx: Ctx, k: number, u: number, a: SiteArt): void {
  const cx = 0, cy = -0.6 * u;
  // ring of pale stones around a glowing pool
  blobShadow(ctx, cx + 4 * k, cy + 0.2 * u, 0.8 * u, 0.32 * u, 0.25);
  const r = new Prng(303);
  ctx.fillStyle = '#7a8a8e';
  ctx.beginPath();
  ctx.ellipse(cx, cy, 0.7 * u, 0.32 * u, 0, 0, Math.PI * 2);
  ctx.fill();
  const pool = ctx.createRadialGradient(cx - 0.15 * u, cy - 0.06 * u, 0, cx, cy, 0.6 * u);
  pool.addColorStop(0, '#e8fbff');
  pool.addColorStop(0.3, '#7ee0ff');
  pool.addColorStop(0.7, '#2a9ad8');
  pool.addColorStop(1, '#1a5a9a');
  ctx.fillStyle = pool;
  ctx.beginPath();
  ctx.ellipse(cx, cy, 0.58 * u, 0.25 * u, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = 'rgba(220,250,255,0.6)';
  ctx.lineWidth = 0.8 * k;
  for (const f of [0.35, 0.6]) {
    ctx.beginPath();
    ctx.ellipse(cx - 0.05 * u, cy, 0.58 * u * f, 0.25 * u * f, 0, Math.PI * 1.1, Math.PI * 1.9);
    ctx.stroke();
  }
  for (let i = 0; i < 16; i++) {
    const ang = (i / 16) * Math.PI * 2 + r.range(-0.1, 0.1);
    const x = cx + Math.cos(ang) * 0.66 * u, y = cy + Math.sin(ang) * 0.29 * u;
    const s = r.range(2.4, 3.6) * k;
    const g = ctx.createLinearGradient(x - s, y - s, x + s, y + s);
    g.addColorStop(0, '#dce6ea');
    g.addColorStop(1, '#6a7a80');
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.ellipse(x, y, s, s * 0.7, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = '#3e4a50';
    ctx.lineWidth = 0.6 * k;
    ctx.stroke();
  }
  // crystal clusters at the back and sides
  const col = '#5fd3ff';
  crystal(ctx, k, -0.5 * u, -0.78 * u, 6 * k, 22 * k, -0.15, col);
  crystal(ctx, k, -0.38 * u, -0.74 * u, 5 * k, 15 * k, 0.1, '#8fe8ff');
  crystal(ctx, k, 0.45 * u, -0.8 * u, 7 * k, 26 * k, 0.12, col);
  crystal(ctx, k, 0.58 * u, -0.72 * u, 5 * k, 14 * k, 0.3, '#8fe8ff');
  crystal(ctx, k, 0.0 * u, -0.9 * u, 6 * k, 18 * k, 0, '#3aa8e8');
  crystal(ctx, k, 0.62 * u, -0.38 * u, 5 * k, 12 * k, 0.2, col);
  crystal(ctx, k, -0.66 * u, -0.42 * u, 5 * k, 13 * k, -0.25, '#8fe8ff');
  a.glows.push({ x: cx, y: cy, r: 0.75 * u, color: '110,210,255' });
  a.glows.push({ x: 0.45 * u, y: -0.92 * u, r: 0.3 * u, color: '120,220,255' });
  for (let i = 0; i < 7; i++) a.sparkles.push([cx + r.range(-0.45, 0.45) * u, cy + r.range(-0.15, 0.12) * u, 1.2]);
  a.flag = { x: -0.78 * u, y: -0.5 * u, h: 22 * k, dir: 1, s: 1 };
}

function moonQuarry(ctx: Ctx, k: number, u: number, a: SiteArt): void {
  hill(ctx, u, PALE, 977, -0.15 * u, -0.45 * u, 1.0);
  // cut terraces in the pale rock
  const pale = mat('#e6e0f0', '#5a5468', 0.4);
  box(ctx, k, -0.55 * u, -0.42 * u, 0.5 * u, 0.12 * u, 0.3 * u, pale, 'stone', pale, 3);
  // stacked blocks
  const blocks: [number, number, number, number][] = [[0.12, -0.12, 0.22, 0.12], [0.36, -0.12, 0.2, 0.12], [0.22, -0.24, 0.2, 0.11], [0.6, -0.04, 0.18, 0.1]];
  for (const [x, y, w, h] of blocks) box(ctx, k, x * u, y * u, w * u, h * u, 0.16 * u, pale, null, pale, Math.round(x * 100));
  // pulley crane
  ctx.strokeStyle = '#4a2e16';
  ctx.lineWidth = 2 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(-0.72 * u, -0.25 * u);
  ctx.lineTo(-0.72 * u, -1.05 * u);
  ctx.lineTo(-0.2 * u, -0.95 * u);
  ctx.stroke();
  ctx.strokeStyle = '#8a6a44';
  ctx.lineWidth = 0.8 * k;
  ctx.stroke();
  ctx.strokeStyle = '#2a2a2a';
  ctx.lineWidth = 0.6 * k;
  ctx.beginPath();
  ctx.moveTo(-0.22 * u, -0.95 * u);
  ctx.lineTo(-0.22 * u, -0.6 * u);
  ctx.stroke();
  box(ctx, k, -0.28 * u, -0.52 * u, 0.12 * u, 0.08 * u, 0.08 * u, pale, null, pale);
  // glowing moonstones
  const r = new Prng(404);
  for (let i = 0; i < 6; i++) {
    const x = r.range(-0.1, 0.8) * u, y = r.range(-0.02, 0.06) * u;
    moonstone(ctx, k, x, y, r.range(1.8, 2.8) * k);
    a.sparkles.push([x, y - 1 * k, 0.9]);
  }
  a.glows.push({ x: 0.3 * u, y: -0.1 * u, r: 0.4 * u, color: '220,210,255' });
  a.flag = { x: -0.72 * u, y: -1.05 * u, h: 12 * k, dir: 1, s: 1 };
}

function moonstone(ctx: Ctx, k: number, x: number, y: number, s: number): void {
  const g = ctx.createRadialGradient(x - s * 0.4, y - s * 0.4, 0, x, y, s * 1.2);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.5, '#ddd4f4');
  g.addColorStop(1, '#8a80b0');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.ellipse(x, y, s, s * 0.8, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = '#5a5480';
  ctx.lineWidth = 0.5 * k;
  ctx.stroke();
}

// ------------------------------------------------------------------------------------------------
// resource piles (1x1). Anchor = bottom-centre of the tile.

export function resourceArt(res: ResourceId, T: number): SiteArt {
  const w = Math.ceil(T * 1.1), h = Math.ceil(T * 1.0);
  return site(`res|${res}|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.12), (ctx, a) => {
    const k = T / 48;
    if (res === 'gold') {
      blobShadow(ctx, 2 * k, -1 * k, 14 * k, 4 * k, 0.4);
      const r = new Prng(12);
      const coins: [number, number][] = [];
      for (let i = 0; i < 42; i++) {
        const t = Math.sqrt(r.next());
        const ang = r.range(0, Math.PI * 2);
        const x = Math.cos(ang) * t * 12 * k;
        const y = -3 * k + Math.sin(ang) * t * 4 * k - (1 - t) * 9 * k;
        coins.push([x, y]);
      }
      coins.sort((p, q) => p[1] - q[1]);
      for (const [x, y] of coins) coin(ctx, k, x, y);
      // a coin standing on edge and a small sack
      sack(ctx, k, -9 * k, -2 * k);
      a.sparkles.push([-3 * k, -12 * k, 1.2], [5 * k, -7 * k, 1], [-6 * k, -6 * k, 0.9]);
    } else if (res === 'wood') {
      logPile(ctx, k, 0, -1 * k, [4, 3, 2], 3 * k);
    } else if (res === 'ore') {
      oreHeap(ctx, k, 0, -2 * k, 1.25, a);
    } else if (res === 'aether') {
      blobShadow(ctx, 2 * k, -1 * k, 12 * k, 3.5 * k, 0.4);
      fillPath(ctx, poly([-10 * k, -1 * k, -7 * k, -5 * k, 6 * k, -6 * k, 11 * k, -2 * k, 6 * k, 1 * k, -6 * k, 1.5 * k]), '#6a6e78', '#2a2c34', 0.8 * k);
      crystal(ctx, k, -4 * k, -3 * k, 6 * k, 20 * k, -0.12, '#5fd3ff');
      crystal(ctx, k, 3 * k, -3 * k, 7 * k, 26 * k, 0.08, '#3aa8e8');
      crystal(ctx, k, 8 * k, -2 * k, 5 * k, 13 * k, 0.3, '#8fe8ff');
      crystal(ctx, k, -8 * k, -2 * k, 4 * k, 10 * k, -0.35, '#8fe8ff');
      a.glows.push({ x: 1 * k, y: -12 * k, r: 18 * k, color: '110,210,255' });
      a.sparkles.push([3 * k, -24 * k, 1.1], [-5 * k, -16 * k, 0.9]);
    } else {
      blobShadow(ctx, 2 * k, -1 * k, 13 * k, 3.6 * k, 0.4);
      const r = new Prng(21);
      const st: [number, number, number][] = [];
      for (let i = 0; i < 12; i++) {
        const t = Math.sqrt(r.next());
        const ang = r.range(0, Math.PI * 2);
        st.push([Math.cos(ang) * t * 10 * k, -3 * k + Math.sin(ang) * t * 3.5 * k - (1 - t) * 7 * k, r.range(2.2, 3.4) * k]);
      }
      st.sort((p, q) => p[1] - q[1]);
      for (const [x, y, s] of st) moonstone(ctx, k, x, y, s);
      a.glows.push({ x: 0, y: -7 * k, r: 16 * k, color: '220,210,255' });
      a.sparkles.push([-3 * k, -11 * k, 1], [4 * k, -7 * k, 0.9]);
    }
  });
}

function coin(ctx: Ctx, k: number, x: number, y: number): void {
  ctx.fillStyle = '#8a5a0a';
  ctx.beginPath();
  ctx.ellipse(x + 0.3 * k, y + 0.5 * k, 2.2 * k, 1.1 * k, 0, 0, Math.PI * 2);
  ctx.fill();
  const g = ctx.createLinearGradient(x - 2 * k, y - 1 * k, x + 2 * k, y + 1 * k);
  g.addColorStop(0, '#fff4a8');
  g.addColorStop(0.5, '#f0c03a');
  g.addColorStop(1, '#b07a14');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.ellipse(x, y, 2.2 * k, 1.1 * k, 0, 0, Math.PI * 2);
  ctx.fill();
}

function sack(ctx: Ctx, k: number, x: number, yb: number): void {
  const p = new Path2D();
  p.moveTo(x - 4 * k, yb);
  p.quadraticCurveTo(x - 6 * k, yb - 6 * k, x - 1.5 * k, yb - 8 * k);
  p.lineTo(x + 1.5 * k, yb - 8 * k);
  p.quadraticCurveTo(x + 6 * k, yb - 6 * k, x + 4 * k, yb);
  p.closePath();
  const g = ctx.createLinearGradient(x - 5 * k, 0, x + 5 * k, 0);
  g.addColorStop(0, '#d8b880');
  g.addColorStop(1, '#8a6a3a');
  fillPath(ctx, p, g, '#4a3418', 0.7 * k);
  ctx.fillStyle = '#6a4a24';
  ctx.fillRect(x - 2 * k, yb - 8.6 * k, 4 * k, 1.2 * k);
  coin(ctx, k, x + 1 * k, yb - 9.6 * k);
}

// ------------------------------------------------------------------------------------------------
// chest, artifact pedestal

export function chestArt(T: number): SiteArt {
  const w = Math.ceil(T * 0.9), h = Math.ceil(T * 0.8);
  return site(`chest|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.14), (ctx, a) => {
    const k = T / 48;
    blobShadow(ctx, 3 * k, 0, 13 * k, 3.6 * k, 0.45);
    const wood = mat('#9a5e2e', '#3a1e0a', 0.3);
    const cw = 20 * k, chh = 9 * k, d = 9 * k;
    const x = -cw / 2, yb = 0;
    box(ctx, k, x, yb, cw, chh, d, wood, 'plank', null);
    // rounded lid
    const lidH = 6 * k;
    const lid = new Path2D();
    lid.moveTo(x - 0.5 * k, yb - chh);
    lid.bezierCurveTo(x - 0.5 * k, yb - chh - lidH * 1.3, x + cw + 0.5 * k, yb - chh - lidH * 1.3, x + cw + 0.5 * k, yb - chh);
    lid.closePath();
    const lg = ctx.createLinearGradient(0, yb - chh - lidH, 0, yb - chh);
    lg.addColorStop(0, wood.light);
    lg.addColorStop(1, wood.dark);
    fillPath(ctx, lid, lg, wood.outline, 0.8 * k);
    const lidSide = new Path2D();
    lidSide.moveTo(x + cw + 0.5 * k, yb - chh);
    lidSide.bezierCurveTo(x + cw + 0.5 * k, yb - chh - lidH * 0.9, x + cw + DX * d, yb - chh - lidH + DY * d, x + cw + DX * d, yb - chh + DY * d);
    lidSide.closePath();
    fillPath(ctx, lidSide, wood.deep, wood.outline, 0.7 * k);
    // gilded bands and lock
    const gold = mat('#e8c547', '#6a4a0a', 0.35);
    for (const fx of [0.18, 0.82]) {
      const bx = x + cw * fx;
      ctx.fillStyle = gold.base;
      ctx.fillRect(bx - 1.2 * k, yb - chh, 2.4 * k, chh);
      ctx.strokeStyle = gold.outline;
      ctx.lineWidth = 0.5 * k;
      ctx.strokeRect(bx - 1.2 * k, yb - chh, 2.4 * k, chh);
      ctx.beginPath();
      ctx.moveTo(bx - 1.2 * k, yb - chh);
      ctx.quadraticCurveTo(bx - 1.2 * k, yb - chh - lidH * 1.0, bx, yb - chh - lidH * 1.0);
      ctx.lineTo(bx + 1.2 * k, yb - chh - lidH * 1.0);
      ctx.quadraticCurveTo(bx + 1.2 * k, yb - chh - lidH * 0.9, bx + 1.2 * k, yb - chh);
      ctx.fillStyle = gold.light;
      ctx.fill();
      ctx.stroke();
    }
    ctx.fillStyle = gold.base;
    ctx.fillRect(-2.2 * k, yb - chh - 1.5 * k, 4.4 * k, 4.6 * k);
    ctx.strokeStyle = gold.outline;
    ctx.strokeRect(-2.2 * k, yb - chh - 1.5 * k, 4.4 * k, 4.6 * k);
    ctx.fillStyle = '#2a1a0a';
    ctx.fillRect(-0.5 * k, yb - chh + 0.2 * k, 1 * k, 1.6 * k);
    a.sparkles.push([-6 * k, yb - chh - lidH * 0.9, 1], [5 * k, yb - chh - 2 * k, 0.8]);
  });
}

export type ArtifactShape = 'blade' | 'mail' | 'helm' | 'amulet' | 'ring' | 'boots' | 'crown' | 'shield' | 'orb';

export function pedestalArt(T: number): SiteArt {
  const w = Math.ceil(T * 0.8), h = Math.ceil(T * 0.7);
  return site(`pedestal|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.12), (ctx) => {
    const k = T / 48;
    blobShadow(ctx, 3 * k, 0, 11 * k, 3.2 * k, 0.4);
    const st = mat('#c8c0b0', '#4e483e', 0.35);
    box(ctx, k, -9 * k, 0, 18 * k, 3 * k, 6 * k, st, 'stone', st);
    box(ctx, k, -6 * k, -3 * k, 12 * k, 8 * k, 4.5 * k, st, 'stone', st);
    box(ctx, k, -8 * k, -11 * k, 16 * k, 2.4 * k, 5.5 * k, st, null, st);
    // carved rune on the column
    ctx.strokeStyle = 'rgba(60,50,40,0.6)';
    ctx.lineWidth = 0.7 * k;
    ctx.beginPath();
    ctx.moveTo(0, -9.5 * k);
    ctx.lineTo(0, -4.5 * k);
    ctx.moveTo(-2 * k, -8 * k);
    ctx.lineTo(2 * k, -6 * k);
    ctx.stroke();
  });
}

const itemCache = new Map<string, HTMLCanvasElement>();

/** Artifact item icon (centre at canvas middle), size ~ 0.45 tile. */
export function artifactItem(shape: ArtifactShape, color: string, T: number): HTMLCanvasElement {
  const key = `${shape}|${color}|${Math.round(T)}`;
  let c = itemCache.get(key);
  if (c) return c;
  const k = T / 48;
  const S = Math.ceil(T * 0.6);
  const [cv, ctx] = makeCanvas(S, S);
  ctx.translate(S / 2, S / 2);
  const m = mat(color, shade(color, -0.65), 0.45);
  const metal = mat('#c8ccd6', '#3a3e48', 0.45);
  ctx.lineJoin = 'round';
  ctx.lineCap = 'round';
  const grad = (x0: number, y0: number, x1: number, y1: number, mm: Mat) => {
    const g = ctx.createLinearGradient(x0, y0, x1, y1);
    g.addColorStop(0, mm.light);
    g.addColorStop(0.5, mm.base);
    g.addColorStop(1, mm.dark);
    return g;
  };
  switch (shape) {
    case 'blade': {
      ctx.rotate(-0.6);
      fillPath(ctx, poly([-1.4 * k, 4 * k, -1.4 * k, -9 * k, 0, -12 * k, 1.4 * k, -9 * k, 1.4 * k, 4 * k]), grad(-1.4 * k, 0, 1.4 * k, 0, m), m.outline, 0.7 * k);
      ctx.strokeStyle = 'rgba(255,255,255,0.7)';
      ctx.lineWidth = 0.5 * k;
      ctx.beginPath();
      ctx.moveTo(-0.3 * k, 3 * k);
      ctx.lineTo(-0.3 * k, -10 * k);
      ctx.stroke();
      fillPath(ctx, poly([-5 * k, 4 * k, 5 * k, 4 * k, 5 * k, 5.6 * k, -5 * k, 5.6 * k]), '#e8c547', '#6a4a0a', 0.6 * k);
      fillPath(ctx, poly([-1 * k, 5.6 * k, 1 * k, 5.6 * k, 1 * k, 10 * k, -1 * k, 10 * k]), '#6a4424', '#2a1a0a', 0.6 * k);
      ctx.fillStyle = '#e8c547';
      ctx.beginPath();
      ctx.arc(0, 11 * k, 1.4 * k, 0, Math.PI * 2);
      ctx.fill();
      break;
    }
    case 'mail': {
      const p = poly([-8 * k, -6 * k, -3 * k, -8 * k, 3 * k, -8 * k, 8 * k, -6 * k, 9 * k, 0, 6 * k, 0, 6 * k, 8 * k, -6 * k, 8 * k, -6 * k, 0, -9 * k, 0]);
      fillPath(ctx, p, grad(-8 * k, -8 * k, 8 * k, 8 * k, m), m.outline, 0.8 * k);
      ctx.save();
      ctx.clip(p);
      ctx.strokeStyle = 'rgba(0,0,0,0.25)';
      ctx.lineWidth = 0.5 * k;
      for (let y = -8; y < 9; y += 1.6) for (let x = -9; x < 9; x += 1.6) {
        ctx.beginPath();
        ctx.arc(x * k + ((y * 10) % 2) * 0.8 * k, y * k, 0.7 * k, 0, Math.PI);
        ctx.stroke();
      }
      ctx.restore();
      ctx.fillStyle = shade(color, -0.4);
      ctx.beginPath();
      ctx.ellipse(0, -7.6 * k, 2.6 * k, 1.2 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      break;
    }
    case 'helm': {
      const p = new Path2D();
      p.moveTo(-7 * k, 5 * k);
      p.lineTo(-7 * k, -1 * k);
      p.quadraticCurveTo(-7 * k, -8 * k, 0, -8 * k);
      p.quadraticCurveTo(7 * k, -8 * k, 7 * k, -1 * k);
      p.lineTo(7 * k, 5 * k);
      p.lineTo(2 * k, 5 * k);
      p.lineTo(2 * k, 0);
      p.lineTo(-2 * k, 0);
      p.lineTo(-2 * k, 5 * k);
      p.closePath();
      fillPath(ctx, p, grad(-7 * k, -8 * k, 7 * k, 5 * k, m), m.outline, 0.8 * k);
      ctx.strokeStyle = '#e8c547';
      ctx.lineWidth = 1.2 * k;
      ctx.beginPath();
      ctx.moveTo(0, -8 * k);
      ctx.lineTo(0, -1 * k);
      ctx.stroke();
      fillPath(ctx, poly([-1 * k, -8 * k, 0, -12 * k, 1 * k, -8 * k]), '#e04a3a', '#5a1a10', 0.5 * k);
      break;
    }
    case 'crown': {
      const p = poly([-8 * k, 4 * k, -8 * k, -4 * k, -4.5 * k, 0, -2.2 * k, -6 * k, 0, -1 * k, 2.2 * k, -6 * k, 4.5 * k, 0, 8 * k, -4 * k, 8 * k, 4 * k]);
      fillPath(ctx, p, grad(-8 * k, -6 * k, 8 * k, 4 * k, mat('#f0c84a', '#6a4a0a', 0.45)), '#6a4a0a', 0.8 * k);
      for (const [x, y] of [[-4.5, 2], [0, 2], [4.5, 2], [-8, -4], [8, -4], [-2.2, -6], [2.2, -6]]) {
        ctx.fillStyle = color;
        ctx.beginPath();
        ctx.arc(x * k, y * k, 1.3 * k, 0, Math.PI * 2);
        ctx.fill();
        ctx.fillStyle = 'rgba(255,255,255,0.7)';
        ctx.fillRect(x * k - 0.5 * k, y * k - 0.6 * k, 0.6 * k, 0.6 * k);
      }
      break;
    }
    case 'amulet': {
      ctx.strokeStyle = '#e8c547';
      ctx.lineWidth = 0.9 * k;
      ctx.beginPath();
      ctx.moveTo(-6 * k, -9 * k);
      ctx.quadraticCurveTo(0, 2 * k, 6 * k, -9 * k);
      ctx.stroke();
      fillPath(ctx, poly([0, -3 * k, 5 * k, 2 * k, 0, 9 * k, -5 * k, 2 * k]), '#e8c547', '#6a4a0a', 0.7 * k);
      const g = ctx.createRadialGradient(-1 * k, 1 * k, 0, 0, 2 * k, 4 * k);
      g.addColorStop(0, shade(color, 0.6));
      g.addColorStop(1, shade(color, -0.3));
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.arc(0, 2.4 * k, 3 * k, 0, Math.PI * 2);
      ctx.fill();
      break;
    }
    case 'ring': {
      ctx.strokeStyle = '#6a4a0a';
      ctx.lineWidth = 3.2 * k;
      ctx.beginPath();
      ctx.ellipse(0, 2 * k, 6 * k, 5 * k, 0, 0, Math.PI * 2);
      ctx.stroke();
      ctx.strokeStyle = '#f0c84a';
      ctx.lineWidth = 2 * k;
      ctx.stroke();
      ctx.strokeStyle = 'rgba(255,255,220,0.8)';
      ctx.lineWidth = 0.6 * k;
      ctx.beginPath();
      ctx.ellipse(0, 2 * k, 6 * k, 5 * k, 0, Math.PI * 1.1, Math.PI * 1.6);
      ctx.stroke();
      const g = ctx.createRadialGradient(-1 * k, -5 * k, 0, 0, -4 * k, 3.4 * k);
      g.addColorStop(0, shade(color, 0.7));
      g.addColorStop(1, shade(color, -0.35));
      fillPath(ctx, poly([-3 * k, -4 * k, 0, -7.5 * k, 3 * k, -4 * k, 0, -1.5 * k]), g, shade(color, -0.65), 0.6 * k);
      break;
    }
    case 'boots': {
      const p = new Path2D();
      p.moveTo(-5 * k, -9 * k);
      p.lineTo(1 * k, -9 * k);
      p.lineTo(1 * k, 2 * k);
      p.quadraticCurveTo(8 * k, 2 * k, 8 * k, 6 * k);
      p.lineTo(8 * k, 8 * k);
      p.lineTo(-5 * k, 8 * k);
      p.closePath();
      fillPath(ctx, p, grad(-5 * k, -9 * k, 8 * k, 8 * k, m), m.outline, 0.8 * k);
      ctx.fillStyle = shade(color, -0.5);
      ctx.fillRect(-5 * k, 6.6 * k, 13 * k, 1.4 * k);
      ctx.fillStyle = '#e8c547';
      ctx.fillRect(-5.5 * k, -9.5 * k, 7 * k, 1.6 * k);
      if (color === '#7fd4ff') {
        // little wings for the windstrider
        fillPath(ctx, poly([-5 * k, -5 * k, -11 * k, -9 * k, -9 * k, -4 * k, -11 * k, -2 * k]), '#ffffff', '#6a8aa0', 0.5 * k);
      }
      break;
    }
    case 'shield': {
      const p = new Path2D();
      p.moveTo(-8 * k, -8 * k);
      p.lineTo(8 * k, -8 * k);
      p.lineTo(8 * k, 0);
      p.quadraticCurveTo(7 * k, 7 * k, 0, 10 * k);
      p.quadraticCurveTo(-7 * k, 7 * k, -8 * k, 0);
      p.closePath();
      fillPath(ctx, p, grad(-8 * k, -8 * k, 8 * k, 10 * k, m), m.outline, 0.9 * k);
      ctx.strokeStyle = '#f5f0e1';
      ctx.lineWidth = 1.2 * k;
      ctx.beginPath();
      ctx.moveTo(-6.4 * k, -6.4 * k);
      ctx.lineTo(6.4 * k, -6.4 * k);
      ctx.lineTo(6.4 * k, 0);
      ctx.quadraticCurveTo(5.6 * k, 5.6 * k, 0, 8.2 * k);
      ctx.quadraticCurveTo(-5.6 * k, 5.6 * k, -6.4 * k, 0);
      ctx.closePath();
      ctx.stroke();
      // sun boss
      ctx.fillStyle = '#fff3c0';
      ctx.beginPath();
      ctx.arc(0, -0.5 * k, 2.6 * k, 0, Math.PI * 2);
      ctx.fill();
      break;
    }
    case 'orb': {
      const g = ctx.createRadialGradient(-2.4 * k, -3 * k, 0.5 * k, 0, 0, 8 * k);
      g.addColorStop(0, '#ffffff');
      g.addColorStop(0.25, shade(color, 0.5));
      g.addColorStop(0.75, color);
      g.addColorStop(1, shade(color, -0.5));
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.arc(0, -1 * k, 7 * k, 0, Math.PI * 2);
      ctx.fill();
      ctx.strokeStyle = shade(color, -0.65);
      ctx.lineWidth = 0.8 * k;
      ctx.stroke();
      fillPath(ctx, poly([-5 * k, 6 * k, 5 * k, 6 * k, 3.5 * k, 9 * k, -3.5 * k, 9 * k]), '#e8c547', '#6a4a0a', 0.6 * k);
      break;
    }
  }
  void metal;
  itemCache.set(key, cv);
  return cv;
}

// ------------------------------------------------------------------------------------------------
// shrine, statue (obelisk), well, portal

export function shrineArt(color: string, T: number): SiteArt {
  const w = Math.ceil(T * 1.1), h = Math.ceil(T * 1.4);
  return site(`shrine|${color}|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.12), (ctx, a) => {
    const k = T / 48;
    blobShadow(ctx, 4 * k, 0, 19 * k, 5 * k, 0.4);
    const st = mat('#e2dccc', '#5a5446', 0.4);
    // stepped round platform
    for (const [r, hh, y] of [[18, 3, 0], [15, 3, -3]] as const) {
      cylinder(ctx, k, 0, y * k, r * k, hh * k, st, null, true);
    }
    // inner glow pool on the floor
    const floorY = -6 * k;
    const g = ctx.createRadialGradient(0, floorY, 0, 0, floorY, 12 * k);
    g.addColorStop(0, color);
    g.addColorStop(1, 'rgba(0,0,0,0)');
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.ellipse(0, floorY, 12 * k, 4.4 * k, 0, 0, Math.PI * 2);
    ctx.fill();
    // back columns, dome, front columns
    const colX = [-11, -4, 4, 11];
    const colH = 20 * k;
    for (const cx of [-7, 7]) column(ctx, k, cx * k, floorY - 3 * k, colH - 1 * k, st);
    // dome on an entablature
    const ent = floorY - colH - 2 * k;
    cylinder(ctx, k, 0, ent + 2 * k, 15 * k, 3 * k, st, null, true);
    const dome = new Path2D();
    dome.moveTo(-14 * k, ent - 1 * k);
    dome.bezierCurveTo(-14 * k, ent - 15 * k, 14 * k, ent - 15 * k, 14 * k, ent - 1 * k);
    dome.ellipse(0, ent - 1 * k, 14 * k, 4.6 * k, 0, 0, Math.PI, false);
    dome.closePath();
    const dg = ctx.createRadialGradient(-5 * k, ent - 11 * k, 1 * k, 0, ent - 5 * k, 17 * k);
    dg.addColorStop(0, mix(color, '#ffffff', 0.55));
    dg.addColorStop(0.5, mix(color, '#7a7268', 0.45));
    dg.addColorStop(1, mix(color, '#2a2620', 0.6));
    fillPath(ctx, dome, dg, mix(color, '#1a1610', 0.75), 0.9 * k);
    ctx.strokeStyle = 'rgba(255,255,255,0.35)';
    ctx.lineWidth = 0.7 * k;
    for (const f of [-0.5, 0, 0.5]) {
      ctx.beginPath();
      ctx.moveTo(f * 14 * k, ent - 1 * k + Math.sqrt(1 - f * f) * 4 * k);
      ctx.quadraticCurveTo(f * 10 * k, ent - 10 * k, 0, ent - 12.5 * k);
      ctx.stroke();
    }
    // golden finial
    ctx.fillStyle = '#e8c547';
    ctx.beginPath();
    ctx.arc(0, ent - 13.5 * k, 1.6 * k, 0, Math.PI * 2);
    ctx.fill();
    for (const cx of colX) column(ctx, k, cx * k, floorY + (Math.abs(cx) > 8 ? 1.5 : 2.5) * k, colH, st);
    a.glows.push({ x: 0, y: floorY - 9 * k, r: 16 * k, color: hexRgb(color) });
  });
}

function column(ctx: Ctx, k: number, x: number, yb: number, h: number, st: Mat): void {
  const w = 3.2 * k;
  const g = ctx.createLinearGradient(x - w / 2, 0, x + w / 2, 0);
  g.addColorStop(0, st.light);
  g.addColorStop(0.5, st.base);
  g.addColorStop(1, st.deep);
  fillPath(ctx, poly([x - w / 2, yb, x - w / 2, yb - h, x + w / 2, yb - h, x + w / 2, yb]), g, st.outline, 0.6 * k);
  fillPath(ctx, poly([x - w * 0.8, yb - h, x + w * 0.8, yb - h, x + w * 0.8, yb - h - 1.4 * k, x - w * 0.8, yb - h - 1.4 * k]), st.light, st.outline, 0.5 * k);
  fillPath(ctx, poly([x - w * 0.8, yb, x + w * 0.8, yb, x + w * 0.8, yb - 1.2 * k, x - w * 0.8, yb - 1.2 * k]), st.base, st.outline, 0.5 * k);
}

export function hexRgb(hex: string): string {
  const n = parseInt(hex.slice(1), 16);
  return `${(n >> 16) & 255},${(n >> 8) & 255},${n & 255}`;
}

const STAT_COLORS: Record<PrimaryStat, string> = { attack: '#ff6a4a', defense: '#6aa8ff', power: '#c87aff', knowledge: '#5ae0c8' };

export function statueArt(stat: PrimaryStat, T: number): SiteArt {
  const w = Math.ceil(T * 0.9), h = Math.ceil(T * 1.6);
  return site(`statue|${stat}|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.12), (ctx, a) => {
    const k = T / 48;
    blobShadow(ctx, 6 * k, -1 * k, 15 * k, 4 * k, 0.4);
    const st = mat('#8e8a96', '#2e2a36', 0.35);
    box(ctx, k, -10 * k, 0, 20 * k, 4 * k, 7 * k, st, 'stone', st, 3);
    box(ctx, k, -7.5 * k, -4 * k, 15 * k, 4 * k, 5.5 * k, st, 'stone', st, 4);
    // obelisk shaft (tapering) with a pyramidion
    const yb = -8 * k, top = -50 * k;
    const bw = 5.5 * k, tw = 3.6 * k, d = 4.5 * k;
    const front = poly([-bw, yb, -tw, top, tw, top, bw, yb]);
    const g = ctx.createLinearGradient(-bw, 0, bw, 0);
    g.addColorStop(0, st.light);
    g.addColorStop(0.6, st.base);
    g.addColorStop(1, st.dark);
    fillPath(ctx, front, g, null, 0);
    const side = poly([bw, yb, tw, top, tw + DX * d, top + DY * d, bw + DX * d, yb + DY * d]);
    fillPath(ctx, side, st.deep, null, 0);
    ctx.strokeStyle = st.outline;
    ctx.lineWidth = 0.9 * k;
    ctx.stroke(front);
    ctx.stroke(side);
    const pyr = poly([-tw, top, 0 + DX * d * 0.5, top - 8 * k + DY * d * 0.5, tw, top]);
    fillPath(ctx, pyr, '#e8c547', '#6a4a0a', 0.8 * k);
    fillPath(ctx, poly([tw, top, DX * d * 0.5, top - 8 * k + DY * d * 0.5, tw + DX * d, top + DY * d]), '#a8862a', '#6a4a0a', 0.7 * k);
    // carved, glowing stat glyph
    const col = STAT_COLORS[stat];
    const gy = -30 * k;
    ctx.save();
    ctx.translate(0, gy);
    ctx.strokeStyle = shade(col, -0.5);
    ctx.lineWidth = 2.2 * k;
    statGlyph(ctx, k, stat);
    ctx.strokeStyle = shade(col, 0.4);
    ctx.lineWidth = 1 * k;
    statGlyph(ctx, k, stat);
    ctx.restore();
    // runes
    ctx.fillStyle = 'rgba(30,26,36,0.5)';
    for (let i = 0; i < 3; i++) ctx.fillRect(-1.6 * k, -44 * k + i * 3 * k, 3.2 * k, 0.8 * k);
    for (let i = 0; i < 3; i++) ctx.fillRect(-2.4 * k, -18 * k + i * 3 * k, 4.8 * k, 0.8 * k);
    a.glows.push({ x: 0, y: gy, r: 11 * k, color: hexRgb(col) });
  });
}

function statGlyph(ctx: Ctx, k: number, stat: PrimaryStat): void {
  ctx.lineCap = 'round';
  ctx.lineJoin = 'round';
  ctx.beginPath();
  if (stat === 'attack') {
    ctx.moveTo(0, -5 * k);
    ctx.lineTo(0, 4 * k);
    ctx.moveTo(-2.6 * k, 2 * k);
    ctx.lineTo(2.6 * k, 2 * k);
    ctx.moveTo(0, 4 * k);
    ctx.lineTo(0, 5.5 * k);
  } else if (stat === 'defense') {
    ctx.moveTo(-3.4 * k, -4 * k);
    ctx.lineTo(3.4 * k, -4 * k);
    ctx.lineTo(3.4 * k, 0);
    ctx.quadraticCurveTo(3 * k, 3.5 * k, 0, 5 * k);
    ctx.quadraticCurveTo(-3 * k, 3.5 * k, -3.4 * k, 0);
    ctx.closePath();
  } else if (stat === 'power') {
    for (let i = 0; i < 5; i++) {
      const a1 = -Math.PI / 2 + (i * 4 * Math.PI) / 5;
      const x = Math.cos(a1) * 4.6 * k, y = Math.sin(a1) * 4.6 * k;
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    }
    ctx.closePath();
  } else {
    // open book
    ctx.moveTo(0, -2.6 * k);
    ctx.quadraticCurveTo(-2 * k, -4 * k, -4.4 * k, -3 * k);
    ctx.lineTo(-4.4 * k, 3 * k);
    ctx.quadraticCurveTo(-2 * k, 2 * k, 0, 3.6 * k);
    ctx.quadraticCurveTo(2 * k, 2 * k, 4.4 * k, 3 * k);
    ctx.lineTo(4.4 * k, -3 * k);
    ctx.quadraticCurveTo(2 * k, -4 * k, 0, -2.6 * k);
    ctx.lineTo(0, 3.6 * k);
  }
  ctx.stroke();
}

export function wellArt(T: number): SiteArt {
  const w = Math.ceil(T * 1.0), h = Math.ceil(T * 1.3);
  return site(`well|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.14), (ctx) => {
    const k = T / 48;
    blobShadow(ctx, 4 * k, 0, 16 * k, 4.4 * k, 0.4);
    const st = mat('#a8a092', '#3e3a32', 0.35);
    const wood = mat('#8a5e34', '#2e1a0a', 0.3);
    const roof = mat('#9a4a2e', '#3a1408', 0.3);
    const r = 11 * k, yb = -1 * k;
    // posts behind
    box(ctx, k, -r - 0.5 * k, yb - 5 * k, 2.4 * k, 26 * k, 2 * k, wood, 'plank', wood);
    // stone ring
    cylinder(ctx, k, 0, yb, r, 9 * k, st, 'stone', false);
    ctx.fillStyle = '#5a5448';
    ctx.beginPath();
    ctx.ellipse(0, yb - 9 * k, r, r * 0.36, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = st.outline;
    ctx.lineWidth = 0.8 * k;
    ctx.stroke();
    const wg = ctx.createRadialGradient(-2 * k, yb - 9.5 * k, 0, 0, yb - 9 * k, r * 0.8);
    wg.addColorStop(0, '#6ab0e0');
    wg.addColorStop(1, '#183a5a');
    ctx.fillStyle = wg;
    ctx.beginPath();
    ctx.ellipse(0, yb - 9 * k, r * 0.78, r * 0.26, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = 'rgba(220,240,255,0.6)';
    ctx.lineWidth = 0.6 * k;
    ctx.beginPath();
    ctx.ellipse(-1 * k, yb - 9.2 * k, r * 0.4, r * 0.12, 0, Math.PI * 1.1, Math.PI * 1.9);
    ctx.stroke();
    // front post, crossbar with rope and bucket
    box(ctx, k, r - 2 * k, yb - 3 * k, 2.4 * k, 25 * k, 2 * k, wood, 'plank', wood);
    ctx.strokeStyle = wood.dark;
    ctx.lineWidth = 1.6 * k;
    ctx.beginPath();
    ctx.moveTo(-r, yb - 26 * k);
    ctx.lineTo(r, yb - 26 * k);
    ctx.stroke();
    ctx.strokeStyle = '#c8b48a';
    ctx.lineWidth = 0.6 * k;
    ctx.beginPath();
    ctx.moveTo(2 * k, yb - 26 * k);
    ctx.lineTo(2 * k, yb - 15 * k);
    ctx.stroke();
    fillPath(ctx, poly([-0.6 * k, yb - 15 * k, 4.6 * k, yb - 15 * k, 4 * k, yb - 10.5 * k, 0, yb - 10.5 * k]), '#7a5230', '#2e1a0a', 0.6 * k);
    ctx.fillStyle = '#8a8a90';
    ctx.fillRect(-0.4 * k, yb - 13.4 * k, 4.8 * k, 0.7 * k);
    // little gable roof
    gableFront(ctx, k, -r - 2 * k, yb - 27 * k, 2 * r + 4 * k, 0.5 * k, 10 * k, 9 * k, wood, roof, null, 'shingle');
  });
}

export function portalArt(T: number): SiteArt {
  const w = Math.ceil(T * 1.2), h = Math.ceil(T * 1.5);
  return site(`portal|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.12), (ctx, a) => {
    const k = T / 48;
    blobShadow(ctx, 4 * k, 0, 19 * k, 5 * k, 0.4);
    const st = mat('#8e8698', '#2e2838', 0.35);
    // base slab
    box(ctx, k, -16 * k, 0, 32 * k, 3.4 * k, 8 * k, st, 'stone', st, 9);
    // ring of runic stones (front half drawn over the swirl by objects.ts via a second sprite)
    const cy = -22 * k, R = 16 * k;
    ringStones(ctx, k, 0, cy, R, st, false);
    a.glows.push({ x: 0, y: cy, r: 22 * k, color: '150,120,255' });
  });
}

/** Front half of the portal ring (drawn after the animated swirl). */
export function portalFront(T: number): SiteArt {
  const w = Math.ceil(T * 1.2), h = Math.ceil(T * 1.5);
  return site(`portalF|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.12), (ctx) => {
    const k = T / 48;
    const st = mat('#8e8698', '#2e2838', 0.35);
    ringStones(ctx, k, 0, -22 * k, 16 * k, st, true);
  });
}

function ringStones(ctx: Ctx, k: number, cx: number, cy: number, R: number, st: Mat, front: boolean): void {
  const n = 12;
  for (let i = 0; i < n; i++) {
    const a0 = (i / n) * Math.PI * 2 - Math.PI / 2;
    const a1 = ((i + 1) / n) * Math.PI * 2 - Math.PI / 2;
    // stones on the lower half are "in front" in a slightly tilted ring
    const isFront = Math.sin((a0 + a1) / 2) > 0.2;
    if (isFront !== front) continue;
    const ri = R * 0.78, ro = R * 1.12;
    const p = new Path2D();
    p.arc(cx, cy, ro, a0 + 0.03, a1 - 0.03);
    p.arc(cx, cy, ri, a1 - 0.03, a0 + 0.03, true);
    p.closePath();
    const mid = (a0 + a1) / 2;
    const lit = 0.5 - 0.5 * Math.cos(mid + Math.PI * 0.25);
    const g = ctx.createLinearGradient(cx + Math.cos(mid) * ri, cy + Math.sin(mid) * ri, cx + Math.cos(mid) * ro, cy + Math.sin(mid) * ro);
    g.addColorStop(0, mix(st.dark, st.light, lit));
    g.addColorStop(1, mix(st.deep, st.base, lit));
    fillPath(ctx, p, g, st.outline, 0.8 * k);
    // glowing rune
    ctx.fillStyle = 'rgba(190,170,255,0.9)';
    const rx = cx + Math.cos(mid) * R * 0.95, ry = cy + Math.sin(mid) * R * 0.95;
    ctx.fillRect(rx - 0.6 * k, ry - 1.2 * k, 1.2 * k, 2.4 * k);
  }
}

const swirlCache = new Map<number, HTMLCanvasElement>();

/** Cached vortex disc (rotated per frame by the caller). */
export function portalSwirl(T: number): HTMLCanvasElement {
  const key = Math.round(T);
  let c = swirlCache.get(key);
  if (c) return c;
  const k = T / 48;
  const R = 13 * k;
  const S = Math.ceil(R * 2 + 2);
  const [cv, ctx] = makeCanvas(S, S);
  ctx.translate(S / 2, S / 2);
  const g = ctx.createRadialGradient(0, 0, 0, 0, 0, R);
  g.addColorStop(0, '#f4ecff');
  g.addColorStop(0.25, '#b08cff');
  g.addColorStop(0.7, '#4a3ac0');
  g.addColorStop(1, '#1a1460');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(0, 0, R, 0, Math.PI * 2);
  ctx.fill();
  ctx.lineCap = 'round';
  for (let arm = 0; arm < 4; arm++) {
    const base = (arm / 4) * Math.PI * 2;
    ctx.strokeStyle = arm % 2 ? 'rgba(160,230,255,0.75)' : 'rgba(255,255,255,0.6)';
    ctx.lineWidth = 1.4 * k;
    ctx.beginPath();
    for (let i = 0; i <= 24; i++) {
      const f = i / 24;
      const ang = base + f * Math.PI * 1.6;
      const rr = R * (0.12 + f * 0.85);
      const x = Math.cos(ang) * rr, y = Math.sin(ang) * rr;
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    }
    ctx.stroke();
  }
  swirlCache.set(key, cv);
  return cv;
}

// ------------------------------------------------------------------------------------------------
// dwellings (2x2, entrance on the bottom-right visit tile)

export function dwellingArt(def: CreatureDef, T: number): SiteArt {
  const style = dwellingStyle(def);
  const w = Math.ceil(T * 2.4), h = Math.ceil(T * 2.4);
  return site(`dwell|${def.id}|${Math.round(T)}`, w, h, Math.round(w / 2), h - Math.ceil(T * 0.15), (ctx, a) => {
    const k = T / 48, u = T;
    const prim = def.art.primary, sec = def.art.secondary;
    if (style === 'cave') {
      hill(ctx, u, CAVE, 1300 + def.id.length * 7, -0.1 * u, -0.3 * u, 1.05);
      caveMouth(ctx, k, 0.36 * u, -0.34 * u, 0.36 * u, 0.3 * u);
      // bones and a banner pole in the creature colours
      bones(ctx, k, 0.1 * u, -0.08 * u);
      bones(ctx, k, 0.75 * u, -0.12 * u);
      banner(ctx, k, -0.62 * u, -0.22 * u, prim, sec);
      a.flag = { x: -0.25 * u, y: -1.0 * u, h: 14 * k, dir: 1, s: 1 };
    } else if (style === 'grove') {
      // hollow living tree with a door, ringed by brambles
      const t1 = treeSprite('oak2', 6, u);
      ctx.drawImage(t1.c, Math.round(-0.7 * u - t1.ax), Math.round(-1.0 * u - t1.ay));
      hollowTree(ctx, k, u, 0.12 * u, -0.3 * u, prim, sec);
      banner(ctx, k, -0.62 * u, -0.2 * u, prim, sec);
      a.glows.push({ x: 0.36 * u, y: -0.5 * u, r: 9 * k, color: '255,220,130' });
      a.flag = { x: 0.62 * u, y: -1.3 * u, h: 12 * k, dir: 1, s: 1 };
    } else if (style === 'crypt') {
      crypt(ctx, k, u, prim, a);
      a.flag = { x: -0.12 * u, y: -1.45 * u, h: 12 * k, dir: 1, s: 1 };
    } else {
      // war camp: front-gabled longhouse with crossed gable beams, a striped porch tent over the entrance,
      // a campfire, a weapon rack, a short palisade and banners in the creature colours
      const wood = mat('#94643a', '#34200c', 0.3);
      const thatch = mat(mix(prim, '#a07a3a', 0.62), undefined, 0.3);
      palisadeRun(ctx, k, -1.02 * u, -0.98 * u, 0.12 * u, -1.08 * u);
      blobShadow(ctx, -0.42 * u, -0.46 * u, 0.5 * u, 5 * k, 0.32);
      const hx0 = -0.9 * u, hw = 0.6 * u, hyb = -0.46 * u;
      const [ax, ay] = gableFront(ctx, k, hx0, hyb, hw, 0.3 * u, 0.62 * u, 0.34 * u, wood, thatch, 'log', 'thatch', 11);
      archDoor(ctx, k, hx0 + hw / 2, hyb, 0.16 * u, 0.22 * u, wood, 'dark');
      windowLit(ctx, k, hx0 + hw * 0.14, hyb - 0.2 * u, 2.8 * k, 3.4 * k, '#ffd27a', wood.outline, false);
      windowLit(ctx, k, hx0 + hw * 0.8, hyb - 0.2 * u, 2.8 * k, 3.4 * k, '#ffd27a', wood.outline, false);
      // crossed beam ends above the gable apex, a shield with the creature colours under it
      ctx.strokeStyle = '#4a2e16';
      ctx.lineWidth = 1.6 * k;
      ctx.lineCap = 'round';
      ctx.beginPath();
      ctx.moveTo(ax - 4 * k, ay + 4.5 * k);
      ctx.lineTo(ax + 3 * k, ay - 4 * k);
      ctx.moveTo(ax + 4 * k, ay + 4.5 * k);
      ctx.lineTo(ax - 3 * k, ay - 4 * k);
      ctx.stroke();
      const shield = new Path2D();
      shield.arc(ax, ay + 0.13 * u, 3.4 * k, 0, Math.PI * 2);
      const sg = ctx.createRadialGradient(ax - 1 * k, ay + 0.13 * u - 1 * k, 0, ax, ay + 0.13 * u, 3.4 * k);
      sg.addColorStop(0, shade(prim, 0.35));
      sg.addColorStop(1, shade(prim, -0.35));
      fillPath(ctx, shield, sg, shade(prim, -0.65), 0.7 * k);
      ctx.fillStyle = sec;
      ctx.beginPath();
      ctx.arc(ax, ay + 0.13 * u, 1.2 * k, 0, Math.PI * 2);
      ctx.fill();
      // porch tent on the right over the entrance (visit tile)
      tent(ctx, k, 0.5 * u, -0.26 * u, 0.26 * u, 0.44 * u, prim, sec);
      // campfire between the hall and the tent
      campfire(ctx, k, 0.0 * u, -0.2 * u, a);
      rack(ctx, k, -0.6 * u, -0.08 * u);
      banner(ctx, k, -1.0 * u, -0.28 * u, prim, sec);
      a.flag = { x: 0.5 * u, y: -0.7 * u, h: 12 * k, dir: 1, s: 1 };
    }
  });
}

export function dwellingStyle(def: CreatureDef): 'cave' | 'grove' | 'crypt' | 'hut' {
  const b = def.art.body, tr = def.art.traits;
  if (b === 'tree' || b === 'plant' || (def.faction === 'sylvan' && b !== 'humanoid')) return 'grove';
  if (b === 'spirit' || tr.includes('skeletal') || def.faction === 'covenant') return 'crypt';
  if (b === 'beast' || b === 'dragon' || b === 'brute' || b === 'golem') return 'cave';
  return 'hut';
}

/** A row of sharpened stakes from (x0, y0) to (x1, y1) (both ground points). */
function palisadeRun(ctx: Ctx, k: number, x0: number, y0: number, x1: number, y1: number): void {
  const n = Math.max(2, Math.round(Math.hypot(x1 - x0, y1 - y0) / (3.4 * k)));
  for (let i = 0; i <= n; i++) {
    const f = i / n;
    const x = x0 + (x1 - x0) * f, yb = y0 + (y1 - y0) * f;
    const h = (11 + ((i * 7) % 5)) * k;
    const p = poly([x - 1.6 * k, yb, x - 1.6 * k, yb - h, x, yb - h - 2.6 * k, x + 1.6 * k, yb - h, x + 1.6 * k, yb]);
    const g = ctx.createLinearGradient(x - 1.6 * k, 0, x + 1.6 * k, 0);
    g.addColorStop(0, '#a87a4a');
    g.addColorStop(1, '#5a3a1e');
    fillPath(ctx, p, g, '#2e1a0a', 0.6 * k);
  }
  ctx.strokeStyle = '#3a2410';
  ctx.lineWidth = 1 * k;
  ctx.beginPath();
  ctx.moveTo(x0, y0 - 6 * k);
  ctx.lineTo(x1, y1 - 6 * k);
  ctx.stroke();
}

/** Ring of stones with crossed logs; the flame itself is a per-frame fire spot. */
function campfire(ctx: Ctx, k: number, x: number, yb: number, a: SiteArt): void {
  blobShadow(ctx, x + 1 * k, yb + 0.5 * k, 7 * k, 2.4 * k, 0.35);
  for (let i = 0; i < 9; i++) {
    const ang = (i / 9) * Math.PI * 2;
    const sx = x + Math.cos(ang) * 5 * k, sy = yb + Math.sin(ang) * 2 * k;
    const g = ctx.createRadialGradient(sx - 0.5 * k, sy - 0.6 * k, 0, sx, sy, 1.6 * k);
    g.addColorStop(0, '#c8c0b0');
    g.addColorStop(1, '#5a544c');
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.ellipse(sx, sy, 1.6 * k, 1.2 * k, 0, 0, Math.PI * 2);
    ctx.fill();
  }
  ctx.strokeStyle = '#3a2410';
  ctx.lineWidth = 1.4 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(x - 3.4 * k, yb + 0.6 * k);
  ctx.lineTo(x + 3 * k, yb - 1.4 * k);
  ctx.moveTo(x + 3.4 * k, yb + 0.6 * k);
  ctx.lineTo(x - 3 * k, yb - 1.4 * k);
  ctx.stroke();
  a.fires.push({ x, y: yb - 0.5 * k, s: 0.85 });
  a.glows.push({ x, y: yb - 3 * k, r: 12 * k, color: '255,170,80' });
}

function caveMouth(ctx: Ctx, k: number, x: number, yb: number, w: number, h: number): void {
  const p = new Path2D();
  p.moveTo(x - w / 2, yb);
  p.quadraticCurveTo(x - w * 0.55, yb - h * 0.9, x, yb - h);
  p.quadraticCurveTo(x + w * 0.55, yb - h * 0.9, x + w / 2, yb);
  p.closePath();
  const g = ctx.createRadialGradient(x, yb - h * 0.3, 0, x, yb - h * 0.3, w * 0.6);
  g.addColorStop(0, '#000000');
  g.addColorStop(1, '#2a221a');
  fillPath(ctx, p, g, '#14100c', 1 * k);
  // teeth-like rocks around the rim
  ctx.fillStyle = '#7a7060';
  for (let i = 0; i < 5; i++) {
    const f = (i + 0.5) / 5;
    const tx = x - w * 0.4 + f * w * 0.8;
    const ty = yb - h * (0.95 - Math.abs(f - 0.5) * 0.9);
    fillPath(ctx, poly([tx - 1.6 * k, ty, tx + 1.6 * k, ty, tx, ty + 3.6 * k]), '#8a8070', '#2a241c', 0.5 * k);
  }
  // a pair of glowing eyes in the dark
  ctx.fillStyle = '#ffd040';
  ctx.fillRect(x - 3 * k, yb - h * 0.45, 1.6 * k, 1 * k);
  ctx.fillRect(x + 1.6 * k, yb - h * 0.45, 1.6 * k, 1 * k);
}

function bones(ctx: Ctx, k: number, x: number, y: number): void {
  ctx.strokeStyle = '#e8e0cc';
  ctx.lineWidth = 1.2 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(x - 3 * k, y);
  ctx.lineTo(x + 3 * k, y - 1.5 * k);
  ctx.moveTo(x - 1 * k, y - 2.5 * k);
  ctx.lineTo(x + 2 * k, y + 1 * k);
  ctx.stroke();
  ctx.fillStyle = '#f0e8d4';
  ctx.beginPath();
  ctx.arc(x + 4.5 * k, y - 0.5 * k, 1.6 * k, 0, Math.PI * 2);
  ctx.fill();
}

function banner(ctx: Ctx, k: number, x: number, yb: number, prim: string, sec: string): void {
  ctx.strokeStyle = '#3a2814';
  ctx.lineWidth = 1.3 * k;
  ctx.beginPath();
  ctx.moveTo(x, yb);
  ctx.lineTo(x, yb - 22 * k);
  ctx.moveTo(x - 4 * k, yb - 20 * k);
  ctx.lineTo(x + 4 * k, yb - 20 * k);
  ctx.stroke();
  const p = poly([x - 3.6 * k, yb - 20 * k, x + 3.6 * k, yb - 20 * k, x + 3.6 * k, yb - 10 * k, x, yb - 12 * k, x - 3.6 * k, yb - 10 * k]);
  const g = ctx.createLinearGradient(x - 3.6 * k, 0, x + 3.6 * k, 0);
  g.addColorStop(0, shade(prim, 0.25));
  g.addColorStop(1, shade(prim, -0.3));
  fillPath(ctx, p, g, shade(prim, -0.6), 0.6 * k);
  ctx.fillStyle = sec;
  ctx.beginPath();
  ctx.arc(x, yb - 16 * k, 1.6 * k, 0, Math.PI * 2);
  ctx.fill();
}

function tent(ctx: Ctx, k: number, cx: number, yb: number, hw: number, h: number, prim: string, sec: string): void {
  blobShadow(ctx, cx + 4 * k, yb + 1 * k, hw * 1.3, 4 * k, 0.32);
  const left = poly([cx - hw, yb, cx, yb - h, cx, yb + 1 * k]);
  const right = poly([cx, yb + 1 * k, cx, yb - h, cx + hw + DX * 10 * k, yb + DY * 10 * k, cx + hw, yb]);
  fillPath(ctx, left, shade(sec, 0.15), shade(sec, -0.6), 0.8 * k);
  fillPath(ctx, right, shade(sec, -0.3), shade(sec, -0.6), 0.8 * k);
  // stripes in the primary colour
  ctx.save();
  ctx.clip(left);
  ctx.strokeStyle = prim;
  ctx.lineWidth = 2 * k;
  for (let i = 1; i < 4; i++) {
    ctx.beginPath();
    ctx.moveTo(cx, yb - h);
    ctx.lineTo(cx - hw * (i / 4), yb + 1 * k);
    ctx.stroke();
  }
  ctx.restore();
  // dark entrance flap
  fillPath(ctx, poly([cx - hw * 0.35, yb, cx, yb - h * 0.55, cx, yb + 0.5 * k]), '#1a120c', null, 0);
  ctx.strokeStyle = '#3a2814';
  ctx.lineWidth = 1 * k;
  ctx.beginPath();
  ctx.moveTo(cx, yb - h);
  ctx.lineTo(cx, yb - h - 4 * k);
  ctx.stroke();
}

function rack(ctx: Ctx, k: number, x: number, yb: number): void {
  ctx.strokeStyle = '#4a2e16';
  ctx.lineWidth = 1.2 * k;
  ctx.beginPath();
  ctx.moveTo(x - 6 * k, yb);
  ctx.lineTo(x - 6 * k, yb - 9 * k);
  ctx.moveTo(x + 6 * k, yb);
  ctx.lineTo(x + 6 * k, yb - 9 * k);
  ctx.moveTo(x - 7 * k, yb - 7 * k);
  ctx.lineTo(x + 7 * k, yb - 7 * k);
  ctx.stroke();
  ctx.strokeStyle = '#b8bcc6';
  ctx.lineWidth = 0.8 * k;
  for (const sx of [-3, 0, 3]) {
    ctx.beginPath();
    ctx.moveTo(x + sx * k, yb - 1 * k);
    ctx.lineTo(x + sx * k + 1 * k, yb - 13 * k);
    ctx.stroke();
  }
}

function hollowTree(ctx: Ctx, k: number, u: number, x: number, yb: number, prim: string, sec: string): void {
  blobShadow(ctx, x + 6 * k, yb + 2 * k, 0.5 * u, 6 * k, 0.35);
  const w = 0.42 * u, h = 0.62 * u;
  const p = new Path2D();
  p.moveTo(x - w * 0.75, yb + 2 * k);
  p.quadraticCurveTo(x - w * 0.5, yb - 2 * k, x - w * 0.45, yb - h * 0.6);
  p.quadraticCurveTo(x - w * 0.6, yb - h, x - w * 0.3, yb - h * 1.05);
  p.lineTo(x - w * 0.1, yb - h * 0.85);
  p.lineTo(x + w * 0.1, yb - h * 1.1);
  p.lineTo(x + w * 0.3, yb - h * 0.88);
  p.quadraticCurveTo(x + w * 0.6, yb - h, x + w * 0.45, yb - h * 0.6);
  p.quadraticCurveTo(x + w * 0.5, yb - 2 * k, x + w * 0.8, yb + 2 * k);
  p.quadraticCurveTo(x, yb + 4 * k, x - w * 0.75, yb + 2 * k);
  p.closePath();
  const g = ctx.createLinearGradient(x - w * 0.6, 0, x + w * 0.6, 0);
  g.addColorStop(0, '#9a7a52');
  g.addColorStop(0.5, '#6a4a2c');
  g.addColorStop(1, '#3a2614');
  fillPath(ctx, p, g, '#24160a', 1 * k);
  ctx.save();
  ctx.clip(p);
  ctx.strokeStyle = 'rgba(30,16,6,0.45)';
  ctx.lineWidth = 0.8 * k;
  for (let i = -3; i <= 3; i++) {
    ctx.beginPath();
    ctx.moveTo(x + i * w * 0.14, yb + 2 * k);
    ctx.quadraticCurveTo(x + i * w * 0.1 + 2 * k, yb - h * 0.5, x + i * w * 0.12, yb - h * 1.1);
    ctx.stroke();
  }
  ctx.restore();
  // mossy rim and a glowing round door
  ctx.fillStyle = '#5a8a32';
  ctx.beginPath();
  ctx.ellipse(x, yb - h * 0.95, w * 0.42, 3 * k, 0, 0, Math.PI * 2);
  ctx.fill();
  archDoor(ctx, k, x + w * 0.12, yb, 0.16 * u, 0.24 * u, mat('#7a5a34'), 'wood');
  ctx.fillStyle = '#ffd27a';
  ctx.beginPath();
  ctx.arc(x + w * 0.12, yb - 0.18 * u, 1.6 * k, 0, Math.PI * 2);
  ctx.fill();
  // brambles in the creature colours
  for (const [bx, by] of [[x - w * 0.9, yb], [x + w * 1.0, yb + 1 * k]]) {
    for (let i = 0; i < 6; i++) {
      const ang = (i / 6) * Math.PI;
      ctx.strokeStyle = shade(prim, -0.2);
      ctx.lineWidth = 1.2 * k;
      ctx.beginPath();
      ctx.moveTo(bx, by);
      ctx.quadraticCurveTo(bx + Math.cos(ang) * 5 * k, by - 6 * k, bx + Math.cos(ang) * 8 * k, by - Math.sin(ang) * 8 * k);
      ctx.stroke();
      ctx.fillStyle = sec;
      ctx.beginPath();
      ctx.arc(bx + Math.cos(ang) * 8 * k, by - Math.sin(ang) * 8 * k, 1.1 * k, 0, Math.PI * 2);
      ctx.fill();
    }
  }
}

function crypt(ctx: Ctx, k: number, u: number, prim: string, a: SiteArt): void {
  const st = mat('#5e5866', '#1c1822', 0.28);
  const slate = mat('#3a3346', '#120e18', 0.3);
  // tombstones and dead tree
  const dt = treeSprite('dead', 3, u);
  ctx.drawImage(dt.c, Math.round(-0.72 * u - dt.ax), Math.round(-0.95 * u - dt.ay));
  for (const [gx, gy] of [[-0.75, -0.25], [-0.55, -0.12], [-0.85, -0.05]]) {
    fillPath(ctx, poly([gx * u - 2 * k, gy * u, gx * u - 2 * k, gy * u - 4 * k, gx * u, gy * u - 5.6 * k, gx * u + 2 * k, gy * u - 4 * k, gx * u + 2 * k, gy * u]), '#8a8490', '#2a2630', 0.6 * k);
  }
  // mausoleum with a pointed roof, the door faces the visit tile
  blobShadow(ctx, 0.1 * u, -0.32 * u, 0.6 * u, 5 * k, 0.35);
  const x = -0.38 * u, yb = -0.36 * u, w = 0.64 * u;
  const [ax, ay] = gableFront(ctx, k, x, yb, w, 0.38 * u, 0.5 * u, 0.36 * u, st, slate, 'stone', 'slate', 5);
  archDoor(ctx, k, x + w / 2, yb, 0.2 * u, 0.28 * u, mat('#d2c8b0', '#5a5040'), 'dark', true);
  ctx.fillStyle = 'rgba(180,124,255,0.4)';
  ctx.fillRect(x + w / 2 - 3 * k, yb - 8 * k, 6 * k, 8 * k);
  // violet rose window in the gable
  ctx.fillStyle = '#b47cff';
  ctx.beginPath();
  ctx.arc(ax, ay + 0.2 * u, 2.6 * k, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = '#2a1a36';
  ctx.lineWidth = 0.6 * k;
  ctx.stroke();
  a.glows.push({ x: ax, y: ay + 0.2 * u, r: 8 * k, color: '180,124,255' });
  a.glows.push({ x: x + w / 2, y: yb - 5 * k, r: 10 * k, color: '180,124,255' });
  // braziers and banner in creature colour
  for (const bx of [x - 4 * k, x + w + 4 * k]) {
    ctx.strokeStyle = '#2a2228';
    ctx.lineWidth = 1.1 * k;
    ctx.beginPath();
    ctx.moveTo(bx - 2 * k, yb + 6 * k);
    ctx.lineTo(bx, yb);
    ctx.lineTo(bx + 2 * k, yb + 6 * k);
    ctx.stroke();
    fillPath(ctx, poly([bx - 3 * k, yb - 1 * k, bx + 3 * k, yb - 1 * k, bx + 2 * k, yb + 1.5 * k, bx - 2 * k, yb + 1.5 * k]), '#3a3036', '#120e12', 0.6 * k);
    a.fires.push({ x: bx, y: yb - 1 * k, s: 0.75 });
  }
  banner(ctx, k, 0.62 * u, -0.1 * u, prim, '#d2c8b0');
}

export { coneRoof, pyramidRoof };
