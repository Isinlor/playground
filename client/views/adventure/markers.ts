// Procedural UI sprites for the adventure map (agent: client-adventure): path arrows, destination
// markers per action (move / attack / pick up / enter / visit / meet / blocked), the selection ring, the
// hover highlight, monster count plaques and custom mouse cursors. Everything is painted once into
// cached canvases (keyed by size) so the per-frame cost is a drawImage.
import type { MapAction } from './logic';
import { MONSTER_DESCRIPTORS } from './logic';

type Ctx = CanvasRenderingContext2D;

function canvas(w: number, h: number): [HTMLCanvasElement, Ctx] {
  const c = document.createElement('canvas');
  c.width = Math.max(1, Math.ceil(w));
  c.height = Math.max(1, Math.ceil(h));
  return [c, c.getContext('2d')!];
}

const cache = new Map<string, HTMLCanvasElement>();
function cached(key: string, make: () => HTMLCanvasElement): HTMLCanvasElement {
  let c = cache.get(key);
  if (!c) {
    c = make();
    cache.set(key, c);
  }
  return c;
}

/** Colour sets for reachable-today (green) and later (red) path pieces. */
const PATH_COLORS = {
  green: { hi: '#c8ff9a', mid: '#6fdc58', lo: '#2a8f2c', line: '#0f3a12' },
  red: { hi: '#ffc0a8', mid: '#f0624a', lo: '#a3231b', line: '#45100a' },
} as const;
type PathColor = keyof typeof PATH_COLORS;

// ----- Path arrows -------------------------------------------------------------------------------

/** Arrow pointing in direction `dir` (0 = east, clockwise in 45° steps), sized for tile T. Centre = canvas centre. */
export function arrowSprite(dir: number, green: boolean, T: number): HTMLCanvasElement {
  const key = `arrow|${dir}|${green ? 1 : 0}|${T}`;
  return cached(key, () => {
    const S = Math.ceil(T * 0.7);
    const [c, ctx] = canvas(S, S);
    const k = T / 48;
    const col = PATH_COLORS[green ? 'green' : 'red'];
    const ang = (dir * Math.PI) / 4;
    const L = T * 0.3; // half length
    const sw = T * 0.07; // shaft half width
    const hw = T * 0.16; // head half width
    const hl = T * 0.2; // head length
    const build = (ox: number, oy: number) => {
      ctx.save();
      ctx.translate(S / 2 + ox, S / 2 + oy);
      ctx.rotate(ang);
      ctx.beginPath();
      ctx.moveTo(-L, -sw);
      ctx.lineTo(L - hl, -sw);
      ctx.lineTo(L - hl, -hw);
      ctx.lineTo(L, 0);
      ctx.lineTo(L - hl, hw);
      ctx.lineTo(L - hl, sw);
      ctx.lineTo(-L, sw);
      ctx.closePath();
      ctx.restore();
    };
    ctx.lineJoin = 'round';
    // soft drop shadow
    build(1.3 * k, 1.8 * k);
    ctx.fillStyle = 'rgba(0,0,0,0.38)';
    ctx.fill();
    build(0, 0);
    const g = ctx.createLinearGradient(S * 0.2, S * 0.15, S * 0.8, S * 0.85);
    g.addColorStop(0, col.hi);
    g.addColorStop(0.45, col.mid);
    g.addColorStop(1, col.lo);
    ctx.fillStyle = g;
    ctx.fill();
    ctx.lineWidth = Math.max(1, 1.4 * k);
    ctx.strokeStyle = col.line;
    ctx.stroke();
    // glossy highlight along the upper edge
    ctx.save();
    ctx.translate(S / 2, S / 2);
    ctx.rotate(ang);
    ctx.beginPath();
    ctx.moveTo(-L + 2 * k, -sw * 0.35);
    ctx.lineTo(L - hl - 1 * k, -sw * 0.35);
    ctx.strokeStyle = 'rgba(255,255,255,0.45)';
    ctx.lineWidth = Math.max(1, 1.1 * k);
    ctx.lineCap = 'round';
    ctx.stroke();
    ctx.restore();
    return c;
  });
}

// ----- Destination markers -----------------------------------------------------------------------

function groundRing(ctx: Ctx, cx: number, cy: number, rx: number, ry: number, color: PathColor, k: number): void {
  const col = PATH_COLORS[color];
  ctx.save();
  ctx.beginPath();
  ctx.ellipse(cx + 1 * k, cy + 1.4 * k, rx, ry, 0, 0, Math.PI * 2);
  ctx.strokeStyle = 'rgba(0,0,0,0.4)';
  ctx.lineWidth = 3.4 * k;
  ctx.stroke();
  ctx.beginPath();
  ctx.ellipse(cx, cy, rx, ry, 0, 0, Math.PI * 2);
  ctx.strokeStyle = col.line;
  ctx.lineWidth = 3.6 * k;
  ctx.stroke();
  ctx.strokeStyle = col.mid;
  ctx.lineWidth = 2 * k;
  ctx.stroke();
  ctx.beginPath();
  ctx.ellipse(cx, cy - 0.4 * k, rx - 0.6 * k, ry - 0.6 * k, 0, Math.PI * 1.05, Math.PI * 1.95);
  ctx.strokeStyle = col.hi;
  ctx.lineWidth = 0.9 * k;
  ctx.stroke();
  ctx.restore();
}

function crossMark(ctx: Ctx, cx: number, cy: number, s: number, color: PathColor, k: number): void {
  const col = PATH_COLORS[color];
  const L = s * 0.3, W = s * 0.085;
  const bar = (ox: number, oy: number) => {
    ctx.beginPath();
    for (const a of [Math.PI / 4, -Math.PI / 4]) {
      ctx.save();
      ctx.translate(cx + ox, cy + oy);
      ctx.rotate(a);
      ctx.roundRect(-L, -W, 2 * L, 2 * W, W);
      ctx.restore();
    }
  };
  // ground shadow ellipse
  ctx.save();
  ctx.beginPath();
  ctx.ellipse(cx + 1.5 * k, cy + s * 0.2, s * 0.3, s * 0.1, 0, 0, Math.PI * 2);
  ctx.fillStyle = 'rgba(0,0,0,0.25)';
  ctx.fill();
  ctx.restore();
  bar(1.4 * k, 1.8 * k);
  ctx.fillStyle = 'rgba(0,0,0,0.4)';
  ctx.fill();
  bar(0, 0);
  const g = ctx.createLinearGradient(cx - L, cy - L, cx + L, cy + L);
  g.addColorStop(0, col.hi);
  g.addColorStop(0.5, col.mid);
  g.addColorStop(1, col.lo);
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = col.line;
  ctx.lineWidth = Math.max(1, 1.5 * k);
  ctx.stroke();
}

/** One sword in local coordinates: tip towards -y, the blade crossing point at the origin. */
function swordPath(ctx: Ctx, s: number, part: 'blade' | 'guard' | 'grip' | 'all'): void {
  const bw = s * 0.082, tip = -s * 0.33, g = s * 0.13;
  if (part === 'blade' || part === 'all') {
    ctx.moveTo(-bw, g);
    ctx.lineTo(-bw, tip + bw * 1.9);
    ctx.lineTo(0, tip - bw * 0.3);
    ctx.lineTo(bw, tip + bw * 1.9);
    ctx.lineTo(bw, g);
    ctx.closePath();
  }
  if (part === 'guard' || part === 'all') ctx.roundRect(-s * 0.16, g, s * 0.32, s * 0.075, s * 0.03);
  if (part === 'grip' || part === 'all') {
    ctx.roundRect(-bw * 0.62, g + s * 0.07, bw * 1.24, s * 0.13, bw * 0.35);
    ctx.moveTo(s * 0.05, g + s * 0.23);
    ctx.arc(0, g + s * 0.23, s * 0.05, 0, Math.PI * 2);
  }
}

function swordBody(ctx: Ctx, s: number, k: number): void {
  const bw = s * 0.082, tip = -s * 0.33, g = s * 0.13;
  // blade
  ctx.beginPath();
  swordPath(ctx, s, 'blade');
  const bg = ctx.createLinearGradient(-bw, 0, bw, 0);
  bg.addColorStop(0, '#ffffff');
  bg.addColorStop(0.45, '#c9d3e0');
  bg.addColorStop(1, '#69758a');
  ctx.fillStyle = bg;
  ctx.fill();
  ctx.strokeStyle = '#1e232c';
  ctx.lineWidth = Math.max(1.2, 1.6 * k);
  ctx.stroke();
  // fuller
  ctx.beginPath();
  ctx.moveTo(0, g - s * 0.02);
  ctx.lineTo(0, tip + bw * 2.2);
  ctx.strokeStyle = 'rgba(70,80,100,0.75)';
  ctx.lineWidth = Math.max(0.8, 1.1 * k);
  ctx.stroke();
  // crossguard
  ctx.beginPath();
  swordPath(ctx, s, 'guard');
  const gg = ctx.createLinearGradient(0, g, 0, g + s * 0.075);
  gg.addColorStop(0, '#fff0b0');
  gg.addColorStop(1, '#a5741c');
  ctx.fillStyle = gg;
  ctx.fill();
  ctx.strokeStyle = '#3e2a0a';
  ctx.lineWidth = Math.max(1, 1.3 * k);
  ctx.stroke();
  // grip and pommel
  ctx.beginPath();
  ctx.roundRect(-bw * 0.62, g + s * 0.07, bw * 1.24, s * 0.13, bw * 0.35);
  ctx.fillStyle = '#6e3d1b';
  ctx.fill();
  ctx.strokeStyle = '#2a1607';
  ctx.stroke();
  ctx.beginPath();
  ctx.arc(0, g + s * 0.23, s * 0.05, 0, Math.PI * 2);
  ctx.fillStyle = '#efc95c';
  ctx.fill();
  ctx.strokeStyle = '#3e2a0a';
  ctx.stroke();
}

/** Two crossed swords. */
function sword(ctx: Ctx, cx: number, cy: number, s: number, k: number): void {
  const angles = [-Math.PI / 4, Math.PI / 4];
  // soft drop shadow for both blades
  ctx.fillStyle = 'rgba(0,0,0,0.42)';
  for (const a of angles) {
    ctx.save();
    ctx.translate(cx + 1.6 * k, cy + 1.8 * k);
    ctx.rotate(a);
    ctx.beginPath();
    swordPath(ctx, s, 'all');
    ctx.fill();
    ctx.restore();
  }
  for (const a of angles) {
    ctx.save();
    ctx.translate(cx, cy);
    ctx.rotate(a);
    swordBody(ctx, s, k);
    ctx.restore();
  }
}

function hand(ctx: Ctx, cx: number, cy: number, s: number, k: number): void {
  const skin = (g: CanvasGradient) => {
    g.addColorStop(0, '#ffe2c2');
    g.addColorStop(0.6, '#e9b384');
    g.addColorStop(1, '#b97a4c');
    return g;
  };
  const shape = (ox: number, oy: number) => {
    ctx.beginPath();
    const u = s / 24;
    const x0 = cx + ox, y0 = cy + oy;
    // palm
    ctx.roundRect(x0 - 5.5 * u, y0 - 1 * u, 11 * u, 9.5 * u, 3 * u);
    // fingers
    const fingers: [number, number][] = [[-5, 7.5], [-2.2, 9.5], [0.7, 9.8], [3.5, 8]];
    for (const [fx, fl] of fingers) ctx.roundRect(x0 + fx * u - 1.3 * u, y0 - fl * u + 1 * u, 2.6 * u, fl * u, 1.3 * u);
    // thumb
    ctx.save();
    ctx.translate(x0 - 5 * u, y0 + 2.8 * u);
    ctx.rotate(-0.85);
    ctx.roundRect(-1.4 * u, -6.5 * u, 2.8 * u, 7 * u, 1.4 * u);
    ctx.restore();
  };
  shape(1.4 * k, 1.6 * k);
  ctx.fillStyle = 'rgba(0,0,0,0.38)';
  ctx.fill();
  shape(0, 0);
  ctx.fillStyle = skin(ctx.createLinearGradient(cx - s * 0.2, cy - s * 0.35, cx + s * 0.25, cy + s * 0.35));
  ctx.fill();
  ctx.strokeStyle = '#5e3518';
  ctx.lineWidth = Math.max(1, 1.2 * k);
  ctx.stroke();
  // sleeve cuff
  const u = s / 24;
  ctx.beginPath();
  ctx.roundRect(cx - 6.2 * u, cy + 7.6 * u, 12.4 * u, 3.4 * u, 1.2 * u);
  const cg = ctx.createLinearGradient(0, cy + 7.6 * u, 0, cy + 11 * u);
  cg.addColorStop(0, '#5f86d8');
  cg.addColorStop(1, '#23408a');
  ctx.fillStyle = cg;
  ctx.fill();
  ctx.strokeStyle = '#13244d';
  ctx.stroke();
}

function arch(ctx: Ctx, cx: number, cy: number, s: number, k: number): void {
  const u = s / 24;
  const outer = (ox: number, oy: number) => {
    ctx.beginPath();
    ctx.moveTo(cx - 8 * u + ox, cy + 8 * u + oy);
    ctx.lineTo(cx - 8 * u + ox, cy - 2 * u + oy);
    ctx.arc(cx + ox, cy - 2 * u + oy, 8 * u, Math.PI, 0);
    ctx.lineTo(cx + 8 * u + ox, cy + 8 * u + oy);
    ctx.closePath();
  };
  outer(1.4 * k, 1.6 * k);
  ctx.fillStyle = 'rgba(0,0,0,0.4)';
  ctx.fill();
  outer(0, 0);
  const g = ctx.createLinearGradient(cx - 8 * u, cy - 10 * u, cx + 8 * u, cy + 8 * u);
  g.addColorStop(0, '#e6dccb');
  g.addColorStop(0.55, '#a89a84');
  g.addColorStop(1, '#6b5f4f');
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = '#3a3128';
  ctx.lineWidth = Math.max(1, 1.2 * k);
  ctx.stroke();
  // doorway
  ctx.beginPath();
  ctx.moveTo(cx - 4.6 * u, cy + 8 * u);
  ctx.lineTo(cx - 4.6 * u, cy - 1.5 * u);
  ctx.arc(cx, cy - 1.5 * u, 4.6 * u, Math.PI, 0);
  ctx.lineTo(cx + 4.6 * u, cy + 8 * u);
  ctx.closePath();
  const d = ctx.createLinearGradient(0, cy - 6 * u, 0, cy + 8 * u);
  d.addColorStop(0, '#4a2c12');
  d.addColorStop(1, '#1a0e05');
  ctx.fillStyle = d;
  ctx.fill();
  ctx.strokeStyle = '#2a1e14';
  ctx.stroke();
  // warm light inside
  const lg = ctx.createRadialGradient(cx, cy + 6 * u, 0, cx, cy + 6 * u, 6 * u);
  lg.addColorStop(0, 'rgba(255,200,90,0.75)');
  lg.addColorStop(1, 'rgba(255,170,60,0)');
  ctx.fillStyle = lg;
  ctx.fill();
  // keystone
  ctx.beginPath();
  ctx.moveTo(cx - 1.6 * u, cy - 10.2 * u);
  ctx.lineTo(cx + 1.6 * u, cy - 10.2 * u);
  ctx.lineTo(cx + 1.1 * u, cy - 6.4 * u);
  ctx.lineTo(cx - 1.1 * u, cy - 6.4 * u);
  ctx.closePath();
  ctx.fillStyle = '#f1e9da';
  ctx.fill();
  ctx.stroke();
}

function star(ctx: Ctx, cx: number, cy: number, s: number, k: number): void {
  const glow = ctx.createRadialGradient(cx, cy, 0, cx, cy, s * 0.42);
  glow.addColorStop(0, 'rgba(255,240,170,0.75)');
  glow.addColorStop(1, 'rgba(255,220,120,0)');
  ctx.fillStyle = glow;
  ctx.fillRect(cx - s / 2, cy - s / 2, s, s);
  const pts = (ox: number, oy: number) => {
    ctx.beginPath();
    for (let i = 0; i < 8; i++) {
      const r = i % 2 === 0 ? s * 0.36 : s * 0.12;
      const a = (i * Math.PI) / 4 - Math.PI / 2;
      const x = cx + ox + Math.cos(a) * r, y = cy + oy + Math.sin(a) * r;
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    }
    ctx.closePath();
  };
  pts(1.3 * k, 1.5 * k);
  ctx.fillStyle = 'rgba(0,0,0,0.35)';
  ctx.fill();
  pts(0, 0);
  const g = ctx.createLinearGradient(cx - s * 0.3, cy - s * 0.3, cx + s * 0.3, cy + s * 0.3);
  g.addColorStop(0, '#fffbe0');
  g.addColorStop(0.5, '#f5cd4f');
  g.addColorStop(1, '#a8741a');
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = '#5a3c0c';
  ctx.lineWidth = Math.max(1, 1.2 * k);
  ctx.stroke();
}

/** Two opposed arrows (hero meeting / army exchange). */
function exchange(ctx: Ctx, cx: number, cy: number, s: number, k: number): void {
  const len = s * 0.66, th = s * 0.12, head = s * 0.2, hh = s * 0.13, gap = s * 0.125;
  const arrow = (y: number, dir: 1 | -1, ox: number, oy: number) => {
    const x0 = cx - (dir * len) / 2 + ox, x1 = cx + (dir * len) / 2 + ox;
    const hx = x1 - dir * head;
    y += oy;
    ctx.beginPath();
    ctx.moveTo(x0, y - th / 2);
    ctx.lineTo(hx, y - th / 2);
    ctx.lineTo(hx, y - hh);
    ctx.lineTo(x1, y);
    ctx.lineTo(hx, y + hh);
    ctx.lineTo(hx, y + th / 2);
    ctx.lineTo(x0, y + th / 2);
    ctx.closePath();
  };
  const arrows = [
    [cy - gap, 1, '#fff0b0', '#e0a92e'],
    [cy + gap, -1, '#d6ecff', '#4f8fd8'],
  ] as const;
  ctx.fillStyle = 'rgba(0,0,0,0.4)';
  for (const [y, dir] of arrows) {
    arrow(y, dir, 1.4 * k, 1.6 * k);
    ctx.fill();
  }
  ctx.lineJoin = 'round';
  for (const [y, dir, hi, lo] of arrows) {
    arrow(y, dir, 0, 0);
    const g = ctx.createLinearGradient(0, y - hh, 0, y + hh);
    g.addColorStop(0, hi);
    g.addColorStop(1, lo);
    ctx.fillStyle = g;
    ctx.fill();
    ctx.strokeStyle = '#22180a';
    ctx.lineWidth = Math.max(1, 1.4 * k);
    ctx.stroke();
  }
}

function noEntry(ctx: Ctx, cx: number, cy: number, s: number, k: number): void {
  const r = s * 0.3;
  ctx.beginPath();
  ctx.arc(cx + 1.4 * k, cy + 1.6 * k, r, 0, Math.PI * 2);
  ctx.fillStyle = 'rgba(0,0,0,0.35)';
  ctx.fill();
  ctx.beginPath();
  ctx.arc(cx, cy, r, 0, Math.PI * 2);
  ctx.fillStyle = 'rgba(255,240,230,0.35)';
  ctx.fill();
  ctx.lineWidth = s * 0.1;
  ctx.strokeStyle = '#4a0d08';
  ctx.stroke();
  ctx.lineWidth = s * 0.07;
  ctx.strokeStyle = '#e8402e';
  ctx.stroke();
  ctx.beginPath();
  const d = r * 0.68;
  ctx.moveTo(cx - d, cy + d);
  ctx.lineTo(cx + d, cy - d);
  ctx.lineCap = 'round';
  ctx.lineWidth = s * 0.1;
  ctx.strokeStyle = '#4a0d08';
  ctx.stroke();
  ctx.lineWidth = s * 0.07;
  ctx.strokeStyle = '#e8402e';
  ctx.stroke();
}

function horseshoe(ctx: Ctx, cx: number, cy: number, s: number, k: number): void {
  const r = s * 0.27, w = s * 0.09;
  const shape = (ox: number, oy: number) => {
    ctx.beginPath();
    ctx.arc(cx + ox, cy + oy - s * 0.02, r, Math.PI * 0.82, Math.PI * 2.18, false);
  };
  ctx.lineCap = 'round';
  shape(1.3 * k, 1.5 * k);
  ctx.strokeStyle = 'rgba(0,0,0,0.4)';
  ctx.lineWidth = w * 2;
  ctx.stroke();
  shape(0, 0);
  ctx.strokeStyle = '#2b2416';
  ctx.lineWidth = w * 2 + 2 * k;
  ctx.stroke();
  const g = ctx.createLinearGradient(cx - r, cy - r, cx + r, cy + r);
  g.addColorStop(0, '#fff1b8');
  g.addColorStop(0.5, '#d8a640');
  g.addColorStop(1, '#8a5f17');
  ctx.strokeStyle = g;
  ctx.lineWidth = w * 2;
  ctx.stroke();
  ctx.fillStyle = '#3b2a10';
  for (let i = 0; i < 6; i++) {
    const a = Math.PI * (0.95 + (i * 1.1) / 5);
    ctx.beginPath();
    ctx.arc(cx + Math.cos(a) * r, cy - s * 0.02 + Math.sin(a) * r, Math.max(0.8, w * 0.28), 0, Math.PI * 2);
    ctx.fill();
  }
}

/** Paint an action icon centred at (cx, cy) with nominal size s. */
function paintIcon(ctx: Ctx, action: MapAction | 'cursor-move', cx: number, cy: number, s: number, color: PathColor): void {
  const k = s / 38;
  switch (action) {
    case 'move':
      crossMark(ctx, cx, cy, s, color, k);
      break;
    case 'cursor-move':
      horseshoe(ctx, cx, cy, s, k);
      break;
    case 'attack':
      sword(ctx, cx, cy, s, k);
      break;
    case 'pickup':
      hand(ctx, cx, cy, s * 0.95, k);
      break;
    case 'enter':
      arch(ctx, cx, cy, s * 0.9, k);
      break;
    case 'visit':
      star(ctx, cx, cy, s, k);
      break;
    case 'meet':
      exchange(ctx, cx, cy, s, k);
      break;
    case 'blocked':
      noEntry(ctx, cx, cy, s, k);
      break;
  }
}

/** Destination marker for a path (tile-sized canvas, centre = tile centre). */
export function markerSprite(action: MapAction, reachable: boolean, T: number): HTMLCanvasElement {
  const key = `marker|${action}|${reachable ? 1 : 0}|${T}`;
  return cached(key, () => {
    const S = Math.ceil(T * 1.1);
    const [c, ctx] = canvas(S, S);
    const k = T / 48;
    const color: PathColor = reachable ? 'green' : 'red';
    if (action !== 'move' && action !== 'blocked') groundRing(ctx, S / 2, S / 2 + T * 0.22, T * 0.34, T * 0.13, color, k);
    paintIcon(ctx, action, S / 2, S / 2 - (action === 'move' ? 0 : T * 0.04), T * 0.78, color);
    return c;
  });
}

/** Ground ring around the base of a target object (tile-sized canvas, centre = tile centre). */
export function targetRing(reachable: boolean, T: number): HTMLCanvasElement {
  return cached(`tring|${reachable ? 1 : 0}|${T}`, () => {
    const S = Math.ceil(T * 1.1);
    const [c, ctx] = canvas(S, S);
    groundRing(ctx, S / 2, S / 2 + T * 0.24, T * 0.38, T * 0.14, reachable ? 'green' : 'red', T / 48);
    return c;
  });
}

/** Action badge floating above a target object: the icon on a dark disc ringed in the path colour
 *  (canvas centre = badge centre). */
export function targetIcon(action: MapAction, reachable: boolean, T: number): HTMLCanvasElement {
  return cached(`ticon|${action}|${reachable ? 1 : 0}|${T}`, () => {
    const k = T / 48;
    const S = Math.ceil(T * 0.9);
    const [c, ctx] = canvas(S, S);
    const col = PATH_COLORS[reachable ? 'green' : 'red'];
    const r = T * 0.33, cx = S / 2, cy = S / 2;
    ctx.beginPath();
    ctx.arc(cx + 1.2 * k, cy + 1.6 * k, r + 1.5 * k, 0, Math.PI * 2);
    ctx.fillStyle = 'rgba(0,0,0,0.35)';
    ctx.fill();
    ctx.beginPath();
    ctx.arc(cx, cy, r, 0, Math.PI * 2);
    const g = ctx.createRadialGradient(cx, cy - r * 0.4, r * 0.1, cx, cy, r);
    g.addColorStop(0, 'rgba(70,52,26,0.92)');
    g.addColorStop(1, 'rgba(22,15,7,0.92)');
    ctx.fillStyle = g;
    ctx.fill();
    ctx.lineWidth = 3 * k;
    ctx.strokeStyle = col.line;
    ctx.stroke();
    ctx.lineWidth = 1.7 * k;
    ctx.strokeStyle = col.mid;
    ctx.stroke();
    paintIcon(ctx, action, cx, cy, T * 0.56, reachable ? 'green' : 'red');
    return c;
  });
}

// ----- Selection ring, hover highlight -----------------------------------------------------------

/** Glowing gold ellipse drawn on the ground under the selected hero (centre = canvas centre). */
export function selectionRing(T: number): HTMLCanvasElement {
  return cached(`ring|${T}`, () => {
    const k = T / 48;
    const W = Math.ceil(T * 1.2), H = Math.ceil(T * 0.6);
    const [c, ctx] = canvas(W, H);
    const rx = T * 0.46, ry = T * 0.18;
    ctx.save();
    ctx.shadowColor = 'rgba(255,214,110,0.95)';
    ctx.shadowBlur = 6 * k;
    ctx.beginPath();
    ctx.ellipse(W / 2, H / 2, rx, ry, 0, 0, Math.PI * 2);
    ctx.strokeStyle = '#5a3d0c';
    ctx.lineWidth = 4 * k;
    ctx.stroke();
    ctx.restore();
    ctx.beginPath();
    ctx.ellipse(W / 2, H / 2, rx, ry, 0, 0, Math.PI * 2);
    const g = ctx.createLinearGradient(0, H / 2 - ry, 0, H / 2 + ry);
    g.addColorStop(0, '#fff3c0');
    g.addColorStop(0.5, '#f0c24e');
    g.addColorStop(1, '#b4801e');
    ctx.strokeStyle = g;
    ctx.lineWidth = 2.2 * k;
    ctx.stroke();
    // four little studs
    for (let i = 0; i < 4; i++) {
      const a = (i * Math.PI) / 2 + Math.PI / 4;
      ctx.beginPath();
      ctx.arc(W / 2 + Math.cos(a) * rx, H / 2 + Math.sin(a) * ry, 1.8 * k, 0, Math.PI * 2);
      ctx.fillStyle = '#fff8dc';
      ctx.fill();
      ctx.strokeStyle = '#6b4e1e';
      ctx.lineWidth = Math.max(0.8, 0.8 * k);
      ctx.stroke();
    }
    return c;
  });
}

/** Soft gold tile highlight (tile-sized). */
export function hoverSprite(T: number): HTMLCanvasElement {
  return cached(`hover|${T}`, () => {
    const k = T / 48;
    const [c, ctx] = canvas(T, T);
    const m = 2 * k;
    ctx.beginPath();
    ctx.roundRect(m, m, T - 2 * m, T - 2 * m, 6 * k);
    const g = ctx.createRadialGradient(T / 2, T / 2, T * 0.1, T / 2, T / 2, T * 0.62);
    g.addColorStop(0, 'rgba(255,236,170,0.02)');
    g.addColorStop(1, 'rgba(255,226,140,0.2)');
    ctx.fillStyle = g;
    ctx.fill();
    ctx.lineWidth = 1.6 * k;
    ctx.strokeStyle = 'rgba(255,229,150,0.8)';
    ctx.stroke();
    ctx.beginPath();
    ctx.roundRect(m + 1.6 * k, m + 1.6 * k, T - 2 * m - 3.2 * k, T - 2 * m - 3.2 * k, 5 * k);
    ctx.lineWidth = 1 * k;
    ctx.strokeStyle = 'rgba(60,40,10,0.45)';
    ctx.stroke();
    return c;
  });
}

// ----- Monster plaques -----------------------------------------------------------------------------

/** Small carved plaque with the genre descriptor of a monster count. Anchor: top-centre. */
export function monsterPlaque(descriptorIndex: number, T: number): HTMLCanvasElement {
  const idx = Math.max(0, Math.min(MONSTER_DESCRIPTORS.length - 1, descriptorIndex));
  return cached(`plaque|${idx}|${T}`, () => {
    const k = T / 48;
    const text = MONSTER_DESCRIPTORS[idx].name.toUpperCase();
    const fontPx = Math.max(7, Math.round(8.6 * k));
    const font = `bold ${fontPx}px Georgia, 'Palatino Linotype', 'Book Antiqua', serif`;
    const [, m] = canvas(4, 4);
    m.font = font;
    const tw = m.measureText(text).width + text.length * 0.6 * k;
    const W = Math.ceil(tw + 12 * k), H = Math.ceil(fontPx + 6 * k);
    const [c, ctx] = canvas(W + 2, H + 3);
    // drop shadow
    ctx.beginPath();
    ctx.roundRect(1.5, 2.5, W - 1, H - 1, 3 * k);
    ctx.fillStyle = 'rgba(0,0,0,0.45)';
    ctx.fill();
    ctx.beginPath();
    ctx.roundRect(0.5, 0.5, W - 1, H - 1, 3 * k);
    const g = ctx.createLinearGradient(0, 0, 0, H);
    // stronger hosts get a redder plaque
    const hot = idx / (MONSTER_DESCRIPTORS.length - 1);
    g.addColorStop(0, hot > 0.5 ? '#6a2414' : '#4f3420');
    g.addColorStop(1, hot > 0.5 ? '#2c0c06' : '#22150b');
    ctx.fillStyle = g;
    ctx.fill();
    ctx.lineWidth = 1;
    ctx.strokeStyle = '#c9a24a';
    ctx.stroke();
    ctx.beginPath();
    ctx.moveTo(3 * k, 1.8);
    ctx.lineTo(W - 3 * k, 1.8);
    ctx.strokeStyle = 'rgba(255,230,160,0.35)';
    ctx.stroke();
    ctx.font = font;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    if ('letterSpacing' in ctx) (ctx as Ctx & { letterSpacing: string }).letterSpacing = `${(0.6 * k).toFixed(1)}px`;
    ctx.fillStyle = 'rgba(0,0,0,0.7)';
    ctx.fillText(text, W / 2 + 0.5, H / 2 + 1.2);
    ctx.fillStyle = '#f3d98b';
    ctx.fillText(text, W / 2, H / 2 + 0.6);
    return c;
  });
}

// ----- Cursors ------------------------------------------------------------------------------------

export type CursorKind = MapAction | 'select';

const cursorCache = new Map<string, string>();

/** CSS cursor value for an action (custom painted icon with a fallback keyword). */
export function cursorFor(kind: CursorKind | null): string {
  if (!kind) return 'default';
  if (kind === 'select') return 'pointer';
  let css = cursorCache.get(kind);
  if (css === undefined) {
    try {
      const S = 32;
      const [c, ctx] = canvas(S, S);
      paintIcon(ctx, kind === 'move' ? 'cursor-move' : kind, S / 2, S / 2, 30, 'green');
      const fallback = kind === 'blocked' ? 'not-allowed' : 'pointer';
      css = `url(${c.toDataURL('image/png')}) 16 16, ${fallback}`;
    } catch {
      css = 'pointer';
    }
    cursorCache.set(kind, css);
  }
  return css;
}
