// Small flat ground decorations scattered on free tiles, plus the water glint sprite (agent: map-art).
import type { Ctx } from '../paint';
import { Prng } from './noise';
import { cachedSprite, makeSprite, softShadow, type Sprite } from './sprite';

type DecorKind =
  | 'flowersW' | 'flowersY' | 'flowersP' | 'flowersB' | 'tuft' | 'bush' | 'stone' | 'pebbles' | 'drytuft' | 'drybush'
  | 'shell' | 'bones' | 'snowrock' | 'snowtuft' | 'ice' | 'reeds' | 'mushrooms' | 'swamptuft' | 'vent' | 'ashrock'
  | 'mossrock' | 'cactuslet';

/** Per terrain (TERRAIN_IDS order): candidate decorations with weights. */
const TABLE: [DecorKind, number][][] = [
  [['flowersW', 3], ['flowersY', 3], ['flowersP', 2], ['flowersB', 2], ['tuft', 5], ['bush', 3], ['mossrock', 1.2]],
  [['pebbles', 4], ['drytuft', 4], ['drybush', 2], ['stone', 2], ['tuft', 1.5]],
  [['shell', 1], ['stone', 2], ['drybush', 2], ['bones', 0.5], ['cactuslet', 1.4], ['pebbles', 1.5]],
  [['snowrock', 3], ['snowtuft', 3], ['ice', 2]],
  [['reeds', 5], ['mushrooms', 2], ['swamptuft', 4], ['mossrock', 1]],
  [['stone', 4], ['pebbles', 3], ['drytuft', 3], ['drybush', 1]],
  [['vent', 2], ['ashrock', 3], ['pebbles', 1]],
  [],
];
/** Chance that a tile gets a first / second decoration. */
const DENSITY = [0.55, 0.42, 0.3, 0.35, 0.6, 0.45, 0.4, 0];

export interface DecorItem { s: Sprite; x: number; y: number }

/** Decorations for one tile from its hash; positions in tile units (base point). */
export function decorFor(terrain: number, h: number, T: number): DecorItem[] {
  const tbl = TABLE[terrain];
  if (!tbl || tbl.length === 0) return [];
  const out: DecorItem[] = [];
  const dens = DENSITY[terrain];
  let hh = h;
  for (let n = 0; n < 2; n++) {
    const roll = (hh & 1023) / 1023;
    if (roll > (n === 0 ? dens : dens * 0.35)) break;
    hh = (Math.imul(hh ^ (hh >>> 13), 0x5bd1e995) ^ (hh >>> 7)) >>> 0;
    let total = 0;
    for (const [, w] of tbl) total += w;
    let pick = ((hh >>> 10) & 1023) / 1023 * total;
    let kind = tbl[0][0];
    for (const [kd, w] of tbl) {
      pick -= w;
      if (pick <= 0) { kind = kd; break; }
    }
    const variant = (hh >>> 20) & 3;
    const x = 0.2 + 0.6 * (((hh >>> 2) & 255) / 255);
    const y = 0.28 + 0.6 * (((hh >>> 12) & 255) / 255);
    out.push({ s: decorSprite(kind, variant, T), x, y });
    hh = (Math.imul(hh ^ (hh >>> 15), 0x2c1b3c6d) + 0x9e37) >>> 0;
  }
  return out;
}

function decorSprite(kind: DecorKind, variant: number, T: number): Sprite {
  return cachedSprite(`decor|${kind}|${variant}|${Math.round(T)}`, () => {
    const k = T / 48;
    const w = Math.ceil(T * 0.6), h = Math.ceil(T * 0.5);
    const r = new Prng(variant * 977 + kind.length * 7 + kind.charCodeAt(0) * 131 + kind.charCodeAt(kind.length - 1));
    return makeSprite(w, h, w / 2, h - Math.ceil(5 * k), (ctx) => paintDecor(ctx, kind, k, r));
  });
}

function blades(ctx: Ctx, k: number, r: Prng, n: number, len: number, spread: number, cols: string[]): void {
  ctx.lineCap = 'round';
  for (let i = 0; i < n; i++) {
    const x = r.range(-spread, spread) * k;
    const a = r.range(-0.55, 0.55) + x * 0.04 / k;
    const l = r.range(len * 0.6, len) * k;
    ctx.strokeStyle = cols[i % cols.length];
    ctx.lineWidth = 1 * k;
    ctx.beginPath();
    ctx.moveTo(x, 0);
    ctx.quadraticCurveTo(x + Math.sin(a) * l * 0.4, -l * 0.6, x + Math.sin(a) * l, -Math.cos(a) * l);
    ctx.stroke();
  }
}

function roundStone(ctx: Ctx, k: number, x: number, y: number, rx: number, ry: number, lit: string, mid: string, dark: string): void {
  softShadow(ctx, x + rx * 0.4, y + ry * 0.35, rx * 1.2, ry * 0.8, 0.35);
  const g = ctx.createRadialGradient(x - rx * 0.4, y - ry * 0.5, 0, x, y, rx * 1.2);
  g.addColorStop(0, lit);
  g.addColorStop(0.6, mid);
  g.addColorStop(1, dark);
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.ellipse(x, y, rx, ry, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = dark;
  ctx.lineWidth = 0.8 * k;
  ctx.stroke();
}

function flowers(ctx: Ctx, k: number, r: Prng, petal: string, center: string): void {
  blades(ctx, k, r, 7, 4.5, 4, ['#2f6a22', '#4f8f34', '#3a7a2a']);
  const n = r.int(4, 7);
  for (let i = 0; i < n; i++) {
    const x = r.range(-5, 5) * k, y = -r.range(1.5, 5) * k;
    ctx.fillStyle = 'rgba(20,40,10,0.35)';
    ctx.beginPath();
    ctx.arc(x + 0.7 * k, y + 0.8 * k, 1.5 * k, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = petal;
    for (let p = 0; p < 5; p++) {
      const a = (p / 5) * Math.PI * 2;
      ctx.beginPath();
      ctx.arc(x + Math.cos(a) * 0.9 * k, y + Math.sin(a) * 0.9 * k, 0.85 * k, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.fillStyle = center;
    ctx.beginPath();
    ctx.arc(x, y, 0.6 * k, 0, Math.PI * 2);
    ctx.fill();
  }
}

function paintDecor(ctx: Ctx, kind: DecorKind, k: number, r: Prng): void {
  switch (kind) {
    case 'flowersW': flowers(ctx, k, r, '#ffffff', '#f5d44a'); break;
    case 'flowersY': flowers(ctx, k, r, '#ffe04a', '#c87a18'); break;
    case 'flowersP': flowers(ctx, k, r, '#ff9ccb', '#fff2a0'); break;
    case 'flowersB': flowers(ctx, k, r, '#9cc4ff', '#ffffff'); break;
    case 'tuft':
      softShadow(ctx, 1.5 * k, 0, 5 * k, 1.8 * k, 0.3);
      blades(ctx, k, r, 11, 6.5, 3.5, ['#2a5e1e', '#4e9234', '#7cbc4c', '#3a7a28']);
      break;
    case 'swamptuft':
      blades(ctx, k, r, 10, 7, 3.5, ['#3e4a1e', '#6a7a34', '#8e9c4c']);
      break;
    case 'drytuft':
      blades(ctx, k, r, 9, 5.5, 3.5, ['#8a7a3a', '#b8a456', '#6e5e2a']);
      break;
    case 'snowtuft':
      blades(ctx, k, r, 7, 5, 3, ['#8a7a5a', '#b3a27a', '#6a5c44']);
      ctx.fillStyle = '#f4f8fc';
      ctx.beginPath();
      ctx.ellipse(0, 0, 5 * k, 1.6 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      break;
    case 'bush': {
      softShadow(ctx, 2 * k, 0.5 * k, 7 * k, 2.6 * k, 0.4);
      const blobs = [[-3, -3.2, 3.4], [3, -3.4, 3.6], [0, -5.6, 3.8], [-0.5, -2.2, 3.2]];
      ctx.fillStyle = '#183a12';
      for (const [x, y, rr] of blobs) {
        ctx.beginPath();
        ctx.arc(x * k, y * k, (rr + 0.9) * k, 0, Math.PI * 2);
        ctx.fill();
      }
      for (const [x, y, rr] of blobs) {
        const g = ctx.createRadialGradient((x - rr * 0.4) * k, (y - rr * 0.4) * k, 0, x * k, y * k, rr * k);
        g.addColorStop(0, '#8cc858');
        g.addColorStop(0.6, '#468a2e');
        g.addColorStop(1, '#25541a');
        ctx.fillStyle = g;
        ctx.beginPath();
        ctx.arc(x * k, y * k, rr * k, 0, Math.PI * 2);
        ctx.fill();
      }
      if (r.chance(0.5)) {
        ctx.fillStyle = r.chance(0.5) ? '#e83a4a' : '#f0f0ff';
        for (let i = 0; i < 4; i++) {
          ctx.beginPath();
          ctx.arc(r.range(-4, 4) * k, -r.range(2.5, 7) * k, 0.8 * k, 0, Math.PI * 2);
          ctx.fill();
        }
      }
      break;
    }
    case 'drybush': {
      softShadow(ctx, 1.5 * k, 0.5 * k, 6 * k, 2.2 * k, 0.35);
      ctx.lineCap = 'round';
      for (let i = 0; i < 12; i++) {
        const a = -Math.PI / 2 + r.range(-1.1, 1.1);
        const l = r.range(4, 7) * k;
        ctx.strokeStyle = i % 2 ? '#7a6234' : '#a88a4c';
        ctx.lineWidth = 0.9 * k;
        ctx.beginPath();
        ctx.moveTo(0, 0);
        ctx.lineTo(Math.cos(a) * l, Math.sin(a) * l);
        ctx.stroke();
      }
      break;
    }
    case 'stone':
      roundStone(ctx, k, 0, -2.2 * k, r.range(3.4, 4.6) * k, r.range(2.4, 3.1) * k, '#cfc5b2', '#9a8e7a', '#5e5446');
      if (r.chance(0.6)) roundStone(ctx, k, 4.5 * k, -0.8 * k, 1.8 * k, 1.3 * k, '#cfc5b2', '#9a8e7a', '#5e5446');
      break;
    case 'mossrock':
      roundStone(ctx, k, 0, -2.4 * k, 4.4 * k, 3 * k, '#c2bfae', '#8e8a7a', '#56524a');
      ctx.fillStyle = 'rgba(96,150,56,0.85)';
      ctx.beginPath();
      ctx.ellipse(-1 * k, -4.4 * k, 3 * k, 1.3 * k, -0.2, 0, Math.PI * 2);
      ctx.fill();
      break;
    case 'pebbles':
      for (let i = 0; i < 4; i++) {
        const rx = r.range(1.2, 2.2) * k;
        roundStone(ctx, k, r.range(-5, 5) * k, -r.range(0.5, 3) * k, rx, rx * 0.7, '#c8bca6', '#8e826e', '#5a5042');
      }
      break;
    case 'shell':
      ctx.fillStyle = '#f6e6d2';
      ctx.strokeStyle = '#b08e6e';
      ctx.lineWidth = 0.7 * k;
      ctx.beginPath();
      ctx.moveTo(-2.5 * k, -1 * k);
      ctx.quadraticCurveTo(0, -5 * k, 2.5 * k, -1 * k);
      ctx.lineTo(0, 0);
      ctx.closePath();
      ctx.fill();
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(0, 0);
      ctx.lineTo(-1 * k, -3.2 * k);
      ctx.moveTo(0, 0);
      ctx.lineTo(1 * k, -3.2 * k);
      ctx.stroke();
      break;
    case 'bones':
      ctx.strokeStyle = '#7a6a54';
      ctx.lineWidth = 2 * k;
      ctx.lineCap = 'round';
      ctx.beginPath();
      ctx.moveTo(-5 * k, -1 * k);
      ctx.lineTo(4 * k, -3 * k);
      ctx.stroke();
      ctx.strokeStyle = '#f0e8d4';
      ctx.lineWidth = 1.2 * k;
      ctx.stroke();
      ctx.fillStyle = '#f0e8d4';
      ctx.beginPath();
      ctx.arc(-1 * k, -5 * k, 2.2 * k, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = '#3a2e22';
      ctx.fillRect(-2 * k, -5.5 * k, 0.9 * k, 0.9 * k);
      ctx.fillRect(-0.3 * k, -5.5 * k, 0.9 * k, 0.9 * k);
      break;
    case 'cactuslet':
      softShadow(ctx, 1 * k, 0, 3.5 * k, 1.4 * k, 0.35);
      ctx.fillStyle = '#1e4416';
      ctx.beginPath();
      ctx.ellipse(0, -3 * k, 3.2 * k, 3.6 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = '#4e9036';
      ctx.beginPath();
      ctx.ellipse(-0.3 * k, -3.2 * k, 2.5 * k, 3 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = '#8cc860';
      ctx.beginPath();
      ctx.ellipse(-1 * k, -4.2 * k, 0.9 * k, 1.5 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = '#ff7ab0';
      ctx.beginPath();
      ctx.arc(0.5 * k, -6.4 * k, 1.1 * k, 0, Math.PI * 2);
      ctx.fill();
      break;
    case 'snowrock':
      roundStone(ctx, k, 0, -2.4 * k, 4.2 * k, 3 * k, '#a8b4c4', '#7a8698', '#4e586a');
      ctx.fillStyle = '#f6f9fd';
      ctx.beginPath();
      ctx.ellipse(-0.6 * k, -4.2 * k, 3.6 * k, 1.5 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      break;
    case 'ice': {
      ctx.fillStyle = 'rgba(120,160,210,0.35)';
      ctx.beginPath();
      ctx.ellipse(1 * k, 0, 5 * k, 1.6 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      const spikes: [number, number, number][] = [[-2.5, 4.5, -0.2], [0, 6.5, 0.05], [2.4, 4, 0.3]];
      for (const [x, hgt, a] of spikes) {
        ctx.save();
        ctx.translate(x * k, 0);
        ctx.rotate(a);
        ctx.beginPath();
        ctx.moveTo(-1.3 * k, 0);
        ctx.lineTo(0, -hgt * k);
        ctx.lineTo(1.3 * k, 0);
        ctx.closePath();
        const g = ctx.createLinearGradient(-1.3 * k, 0, 1.3 * k, 0);
        g.addColorStop(0, '#ffffff');
        g.addColorStop(1, '#8fb6e4');
        ctx.fillStyle = g;
        ctx.fill();
        ctx.strokeStyle = '#6a90c0';
        ctx.lineWidth = 0.6 * k;
        ctx.stroke();
        ctx.restore();
      }
      break;
    }
    case 'reeds': {
      ctx.lineCap = 'round';
      const n = r.int(5, 8);
      for (let i = 0; i < n; i++) {
        const x = r.range(-4, 4) * k;
        const l = r.range(7, 11) * k;
        const a = r.range(-0.2, 0.2);
        ctx.strokeStyle = '#2e3a14';
        ctx.lineWidth = 1.6 * k;
        ctx.beginPath();
        ctx.moveTo(x, 0);
        ctx.lineTo(x + Math.sin(a) * l, -l);
        ctx.stroke();
        ctx.strokeStyle = i % 2 ? '#8a9a40' : '#6a7a30';
        ctx.lineWidth = 0.9 * k;
        ctx.stroke();
        if (i % 2 === 0) {
          ctx.fillStyle = '#5a3a1e';
          ctx.beginPath();
          ctx.ellipse(x + Math.sin(a) * l * 0.85, -l * 0.85, 0.9 * k, 2 * k, a, 0, Math.PI * 2);
          ctx.fill();
        }
      }
      break;
    }
    case 'mushrooms':
      for (let i = 0; i < 3; i++) {
        const x = (i - 1) * 3 * k + r.range(-0.6, 0.6) * k;
        const s = r.range(0.8, 1.2);
        ctx.fillStyle = '#e8dcc4';
        ctx.fillRect(x - 0.6 * k * s, -3 * k * s, 1.2 * k * s, 3 * k * s);
        ctx.fillStyle = i === 1 ? '#c8402a' : '#a8562e';
        ctx.beginPath();
        ctx.ellipse(x, -3 * k * s, 2.3 * k * s, 1.6 * k * s, 0, Math.PI, 0);
        ctx.fill();
        ctx.fillStyle = 'rgba(255,240,220,0.9)';
        ctx.beginPath();
        ctx.arc(x - 0.8 * k * s, -3.8 * k * s, 0.5 * k, 0, Math.PI * 2);
        ctx.fill();
      }
      break;
    case 'vent': {
      const g = ctx.createRadialGradient(0, -1.5 * k, 0, 0, -1.5 * k, 7 * k);
      g.addColorStop(0, 'rgba(255,200,80,0.9)');
      g.addColorStop(0.3, 'rgba(255,90,20,0.6)');
      g.addColorStop(1, 'rgba(120,20,0,0)');
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.ellipse(0, -1.5 * k, 7 * k, 3.5 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = '#1a1210';
      ctx.beginPath();
      ctx.ellipse(-3.5 * k, -1.5 * k, 2.4 * k, 1.8 * k, 0, 0, Math.PI * 2);
      ctx.ellipse(3.4 * k, -1 * k, 2.2 * k, 1.6 * k, 0, 0, Math.PI * 2);
      ctx.fill();
      break;
    }
    case 'ashrock':
      roundStone(ctx, k, 0, -2.2 * k, 4 * k, 2.8 * k, '#5e504a', '#3a302c', '#1a1412');
      ctx.fillStyle = 'rgba(255,120,30,0.8)';
      ctx.fillRect(-1 * k, -1.6 * k, 2.4 * k, 0.7 * k);
      break;
  }
}

/** Small sparkling wave crest used for animated water glints; anchor at its centre. */
export function glintSprite(T: number): Sprite {
  return cachedSprite(`glint|${Math.round(T)}`, () => {
    const k = T / 48;
    const w = Math.ceil(16 * k), h = Math.ceil(8 * k);
    return makeSprite(w, h, w / 2, h / 2, (ctx) => {
      ctx.lineCap = 'round';
      ctx.strokeStyle = 'rgba(255,255,255,0.35)';
      ctx.lineWidth = 2.6 * k;
      ctx.beginPath();
      ctx.moveTo(-6 * k, 1.2 * k);
      ctx.quadraticCurveTo(0, -2.2 * k, 6 * k, 1.2 * k);
      ctx.stroke();
      ctx.strokeStyle = 'rgba(255,255,255,0.95)';
      ctx.lineWidth = 1.1 * k;
      ctx.stroke();
      ctx.fillStyle = '#ffffff';
      ctx.beginPath();
      ctx.arc(-1 * k, -0.6 * k, 0.9 * k, 0, Math.PI * 2);
      ctx.fill();
    });
  });
}
