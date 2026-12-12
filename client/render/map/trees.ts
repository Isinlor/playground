// Procedural tree sprites for forests (agent: map-art).
// Light comes from the top-left: crowns are built from overlapping leaf clumps, each lit on its upper-left
// and shaded on its lower-right, with a coloured outline (dark shade of the foliage, never black).
import type { Ctx } from '../paint';
import { Prng } from './noise';
import { cachedSprite, makeSprite, type Sprite } from './sprite';

export type { Sprite } from './sprite';

export type TreeKind = 'oak' | 'oak2' | 'autumn' | 'scrub' | 'pine' | 'snowpine' | 'palm' | 'cactus' | 'dead' | 'willow' | 'charred';

interface LeafPal { outline: string; dark: string; mid: string; light: string; hi: string }

const LEAVES: Record<string, LeafPal> = {
  oak: { outline: '#163410', dark: '#22501a', mid: '#3c7e28', light: '#78b846', hi: '#b8e273' },
  oak2: { outline: '#122c14', dark: '#1d4520', mid: '#336e30', light: '#68a650', hi: '#a4d888' },
  autumn: { outline: '#3a260c', dark: '#6a4212', mid: '#a86e1c', light: '#e2ae3e', hi: '#f8de86' },
  scrub: { outline: '#2a2e0e', dark: '#3c481a', mid: '#62722c', light: '#9caa4a', hi: '#d0d888' },
  willow: { outline: '#20280e', dark: '#33401a', mid: '#55652c', light: '#8a9c48', hi: '#bccb7a' },
};

/** Tree kinds used for forest tiles on each terrain (TERRAIN_IDS order). */
export function forestTreeKinds(terrain: number): TreeKind[] {
  switch (terrain) {
    case 0: return ['oak', 'oak', 'oak2', 'oak2', 'oak', 'pine'];
    case 1: return ['autumn', 'oak2', 'pine', 'pine', 'autumn'];
    case 2: return ['palm', 'palm', 'palm', 'cactus'];
    case 3: return ['snowpine'];
    case 4: return ['willow', 'willow', 'dead', 'willow'];
    case 5: return ['pine', 'pine', 'scrub', 'pine'];
    case 6: return ['charred'];
    default: return ['oak'];
  }
}

/** Cached tree sprite; anchor = centre of the trunk base. */
export function treeSprite(kind: TreeKind, variant: number, T: number): Sprite {
  const key = `tree|${kind}|${variant}|${Math.round(T)}`;
  return cachedSprite(key, () => {
    const k = T / 48;
    const w = Math.ceil(T * 1.1), h = Math.ceil(T * 1.7);
    const r = new Prng(variant * 7919 + kind.length * 104729 + kind.charCodeAt(0) * 31);
    return makeSprite(w, h, w / 2, h - Math.ceil(3 * k), (ctx) => {
      switch (kind) {
        case 'oak': case 'oak2': case 'autumn': drawLeafy(ctx, k, r, LEAVES[kind], 1); break;
        case 'scrub': drawLeafy(ctx, k, r, LEAVES.scrub, 0.78); break;
        case 'pine': drawPine(ctx, k, r, false); break;
        case 'snowpine': drawPine(ctx, k, r, true); break;
        case 'palm': drawPalm(ctx, k, r); break;
        case 'cactus': drawCactus(ctx, k, r); break;
        case 'dead': drawDead(ctx, k, r, false); break;
        case 'charred': drawDead(ctx, k, r, true); break;
        case 'willow': drawWillow(ctx, k, r); break;
      }
    });
  });
}

function trunk(ctx: Ctx, k: number, topY: number, w: number, light: string, dark: string, outline: string): void {
  ctx.beginPath();
  ctx.moveTo(-w - 1.8 * k, 0);
  ctx.quadraticCurveTo(-w * 0.9, -2.5 * k, -w * 0.75, topY);
  ctx.lineTo(w * 0.75, topY);
  ctx.quadraticCurveTo(w * 0.9, -2.5 * k, w + 2 * k, 0);
  ctx.quadraticCurveTo(0, 1.2 * k, -w - 1.8 * k, 0);
  ctx.closePath();
  const g = ctx.createLinearGradient(-w, 0, w, 0);
  g.addColorStop(0, light);
  g.addColorStop(0.55, dark);
  g.addColorStop(1, outline);
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = outline;
  ctx.lineWidth = 0.9 * k;
  ctx.stroke();
}

interface Blob { x: number; y: number; r: number }

function blobPath(blobs: Blob[]): Path2D {
  const p = new Path2D();
  for (const b of blobs) {
    p.moveTo(b.x + b.r, b.y);
    p.arc(b.x, b.y, b.r, 0, Math.PI * 2);
  }
  return p;
}

/** Shade a clumpy crown: outline, per-clump radial light, global top-left to bottom-right falloff, specks. */
function shadeCrown(ctx: Ctx, k: number, r: Prng, blobs: Blob[], pal: LeafPal, cx: number, cy: number, R: number): void {
  const sil = blobPath(blobs);
  ctx.lineWidth = 2.4 * k;
  ctx.strokeStyle = pal.outline;
  ctx.stroke(sil);
  ctx.fillStyle = pal.dark;
  ctx.fill(sil);
  const order = blobs.slice().sort((a, b) => a.y - b.y);
  for (const b of order) {
    const g = ctx.createRadialGradient(b.x - b.r * 0.38, b.y - b.r * 0.42, b.r * 0.08, b.x, b.y, b.r * 1.05);
    g.addColorStop(0, pal.light);
    g.addColorStop(0.5, pal.mid);
    g.addColorStop(1, pal.dark);
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.arc(b.x, b.y, b.r, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = pal.outline;
    ctx.globalAlpha = 0.45;
    ctx.lineWidth = 1.1 * k;
    ctx.beginPath();
    ctx.arc(b.x, b.y, b.r - 0.5 * k, -0.05 * Math.PI, 0.8 * Math.PI);
    ctx.stroke();
    ctx.globalAlpha = 1;
  }
  ctx.save();
  ctx.clip(sil);
  const lg = ctx.createLinearGradient(cx - R, cy - R, cx + R, cy + R);
  lg.addColorStop(0, 'rgba(255,255,210,0.18)');
  lg.addColorStop(0.45, 'rgba(0,0,0,0)');
  lg.addColorStop(1, 'rgba(0,16,0,0.38)');
  ctx.fillStyle = lg;
  ctx.fillRect(cx - R * 1.6, cy - R * 1.6, R * 3.2, R * 3.2);
  // leaf specks: light on the upper-left, dark on the lower-right
  for (let i = 0; i < 46; i++) {
    const a = r.range(0, Math.PI * 2);
    const d = Math.sqrt(r.next()) * R * 1.05;
    const x = cx + Math.cos(a) * d, y = cy + Math.sin(a) * d * 0.9;
    const lit = (x - cx) + (y - cy) < -R * 0.15;
    ctx.fillStyle = lit ? pal.hi : pal.outline;
    ctx.globalAlpha = lit ? 0.7 : 0.4;
    ctx.beginPath();
    ctx.ellipse(x, y, 1.3 * k, 0.9 * k, -0.5, 0, Math.PI * 2);
    ctx.fill();
  }
  ctx.globalAlpha = 1;
  ctx.restore();
}

/** Large clumpy leaf crown centred at (cx, cy) with radius R (town trees, giant trees). */
export function drawLeafCrown(ctx: Ctx, k: number, seed: number, cx: number, cy: number, R: number, pal: 'oak' | 'oak2' | 'autumn' | 'scrub' | 'willow' = 'oak', clumps = 9): void {
  const r = new Prng(seed);
  const blobs: Blob[] = [{ x: cx, y: cy, r: R * 0.6 }];
  for (let i = 0; i < clumps; i++) {
    const a = -Math.PI / 2 + (i / clumps) * Math.PI * 2 + r.range(-0.25, 0.25);
    blobs.push({ x: cx + Math.cos(a) * R * 0.58, y: cy + Math.sin(a) * R * 0.46, r: R * r.range(0.36, 0.48) });
  }
  blobs.push({ x: cx + r.range(-0.15, 0.15) * R, y: cy - R * 0.5, r: R * 0.38 });
  shadeCrown(ctx, k, r, blobs, LEAVES[pal], cx, cy, R);
}

/** Broadleaf tree: short trunk and a round, clumpy crown. */
function drawLeafy(ctx: Ctx, k: number, r: Prng, pal: LeafPal, size: number): void {
  const R = r.range(13.5, 15.5) * k * size;
  const cy = -r.range(24, 27) * k * size;
  trunk(ctx, k, cy + R * 0.4, 2.4 * k * size, '#8c6844', '#5a3e24', '#2e1e10');
  // a couple of branches into the crown
  ctx.strokeStyle = '#4a321c';
  ctx.lineWidth = 1.6 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(0, cy + R * 0.5);
  ctx.lineTo(-R * 0.35, cy + R * 0.05);
  ctx.moveTo(0, cy + R * 0.55);
  ctx.lineTo(R * 0.3, cy + R * 0.1);
  ctx.stroke();
  const blobs: Blob[] = [{ x: 0, y: cy, r: R * 0.62 }];
  const n = 7;
  for (let i = 0; i < n; i++) {
    const a = -Math.PI / 2 + (i / n) * Math.PI * 2 + r.range(-0.25, 0.25);
    blobs.push({ x: Math.cos(a) * R * 0.56, y: cy + Math.sin(a) * R * 0.48, r: R * r.range(0.42, 0.54) });
  }
  blobs.push({ x: r.range(-0.15, 0.15) * R, y: cy - R * 0.55, r: R * 0.4 });
  shadeCrown(ctx, k, r, blobs, pal, 0, cy, R);
}

/** Conifer with drooping, scalloped tiers; optionally snow-laden. */
function drawPine(ctx: Ctx, k: number, r: Prng, snowy: boolean): void {
  const sc = r.range(0.84, 1.1);
  const H = r.range(38, 46) * k * sc;
  const W = r.range(24, 28) * k * sc;
  trunk(ctx, k, -6 * k, 1.9 * k, '#7a5a3a', '#4a3020', '#24160c');
  const tiers = 5;
  const c = snowy
    ? { light: '#4f8268', mid: '#2e5e4c', dark: '#1b3e34', outline: '#0f2a22' }
    : { light: '#5a9840', mid: '#33702e', dark: '#1f4d24', outline: '#102f15' };
  for (let i = 0; i < tiers; i++) {
    const yb = -4 * k - i * ((H - 10 * k) / tiers) * 0.98;
    const yt = i === tiers - 1 ? -H : yb - (H / tiers) * 1.95;
    const hw = (W / 2) * (1 - i * 0.17) * r.range(0.94, 1.06);
    const p = new Path2D();
    p.moveTo(r.range(-0.6, 0.6) * k, yt);
    p.quadraticCurveTo(hw * 0.5, yb - (yb - yt) * 0.45, hw, yb);
    // scalloped needle clumps along the bottom edge
    const sc2 = 4;
    let x = hw;
    for (let z = 1; z <= sc2; z++) {
      const nx = hw - (2 * hw * z) / sc2;
      p.quadraticCurveTo((x + nx) / 2, yb + r.range(2, 3.4) * k, nx, yb - (z === sc2 ? 0 : r.range(0.6, 1.6) * k));
      x = nx;
    }
    p.quadraticCurveTo(-hw * 0.5, yb - (yb - yt) * 0.45, 0, yt);
    p.closePath();
    const g = ctx.createLinearGradient(-hw, yt, hw, yb);
    g.addColorStop(0, c.light);
    g.addColorStop(0.4, c.mid);
    g.addColorStop(0.68, c.dark);
    g.addColorStop(1, c.outline);
    ctx.fillStyle = g;
    ctx.fill(p);
    ctx.save();
    ctx.clip(p);
    // needle strokes: light on the left, dark on the right, angled down along the branches
    ctx.lineWidth = 0.8 * k;
    for (let q = 0; q < 18; q++) {
      const px = r.range(-hw, hw);
      const py = r.range(yt + (yb - yt) * 0.25, yb + 1 * k);
      const left = px < hw * 0.1;
      ctx.strokeStyle = left ? 'rgba(170,225,130,0.4)' : 'rgba(0,18,0,0.35)';
      ctx.beginPath();
      ctx.moveTo(px, py);
      ctx.lineTo(px + (px < 0 ? -1.6 : 1.6) * k, py + 2.2 * k);
      ctx.stroke();
    }
    // shadow cast by the tier above
    if (i < tiers - 1) {
      ctx.fillStyle = 'rgba(0,20,10,0.28)';
      ctx.beginPath();
      ctx.ellipse(hw * 0.15, yt + (yb - yt) * 0.32, hw * 0.75, 2.4 * k, 0, 0, Math.PI * 2);
      ctx.fill();
    }
    if (snowy) {
      // snow lying on the branches: lumps on the upper slopes, brighter on the left
      for (let q = 0; q < 6; q++) {
        const t = r.range(0.2, 0.85);
        const side = q % 2 === 0 ? -1 : 1;
        const sx = side * hw * t * r.range(0.6, 0.95);
        const sy = yt + (yb - yt) * (0.25 + t * 0.6);
        ctx.fillStyle = side < 0 ? '#ffffff' : '#c4d4e8';
        ctx.beginPath();
        ctx.ellipse(sx, sy, r.range(2.2, 3.6) * k, r.range(1.1, 1.6) * k, side * 0.35, 0, Math.PI * 2);
        ctx.fill();
      }
      ctx.fillStyle = 'rgba(255,255,255,0.9)';
      ctx.beginPath();
      ctx.ellipse(-hw * 0.1, yt + (yb - yt) * 0.18, hw * 0.25, 1.4 * k, 0, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.restore();
    ctx.strokeStyle = c.outline;
    ctx.lineWidth = 1 * k;
    ctx.stroke(p);
  }
}

/** Leaning palm with a ringed trunk and drooping fronds. */
function drawPalm(ctx: Ctx, k: number, r: Prng): void {
  const H = r.range(34, 40) * k;
  const lean = r.range(-8, 8) * k;
  const top = { x: lean, y: -H };
  const ctrl = { x: lean * 0.05, y: -H * 0.55 };
  const pt = (t: number) => ({
    x: (1 - t) * (1 - t) * 0 + 2 * (1 - t) * t * ctrl.x + t * t * top.x,
    y: 2 * (1 - t) * t * ctrl.y + t * t * top.y,
  });
  // trunk: dark outline, body, light side, ring marks
  ctx.lineCap = 'round';
  const trunkPath = new Path2D();
  trunkPath.moveTo(0, 0);
  trunkPath.quadraticCurveTo(ctrl.x, ctrl.y, top.x, top.y);
  ctx.strokeStyle = '#3c2814';
  ctx.lineWidth = 5.6 * k;
  ctx.stroke(trunkPath);
  ctx.strokeStyle = '#8a6a44';
  ctx.lineWidth = 3.8 * k;
  ctx.stroke(trunkPath);
  ctx.save();
  ctx.translate(-1 * k, 0);
  ctx.strokeStyle = 'rgba(230,200,150,0.55)';
  ctx.lineWidth = 1.1 * k;
  ctx.stroke(trunkPath);
  ctx.restore();
  ctx.strokeStyle = '#4a321a';
  ctx.lineWidth = 0.9 * k;
  for (let i = 1; i < 11; i++) {
    const a = pt(i / 11);
    ctx.beginPath();
    ctx.moveTo(a.x - 2.2 * k, a.y + 0.6 * k);
    ctx.quadraticCurveTo(a.x, a.y + 1.6 * k, a.x + 2.2 * k, a.y + 0.6 * k);
    ctx.stroke();
  }
  // fronds: back (upper) ones darker, front (drooping) lighter
  const fronds: { a: number; len: number; back: boolean }[] = [];
  const n = 8;
  for (let i = 0; i < n; i++) {
    const a = -Math.PI + (i / (n - 1)) * Math.PI + r.range(-0.15, 0.15);
    fronds.push({ a, len: r.range(15, 19) * k, back: Math.sin(a) < -0.75 });
  }
  fronds.sort((p, q) => Number(q.back) - Number(p.back));
  for (const f of fronds) {
    const dx = Math.cos(f.a), dy = Math.sin(f.a);
    const tip = { x: top.x + dx * f.len, y: top.y + dy * f.len * 0.55 + f.len * 0.45 * (1 - Math.abs(dy)) };
    const mid = { x: top.x + dx * f.len * 0.55, y: top.y + dy * f.len * 0.5 - 3 * k };
    const nx = -dy, ny = dx;
    const wdt = 3.4 * k;
    const leaf = new Path2D();
    leaf.moveTo(top.x, top.y);
    leaf.quadraticCurveTo(mid.x + nx * wdt, mid.y + ny * wdt, tip.x, tip.y);
    leaf.quadraticCurveTo(mid.x - nx * wdt, mid.y - ny * wdt, top.x, top.y);
    const g = ctx.createLinearGradient(top.x, top.y - 4 * k, tip.x, tip.y + 4 * k);
    g.addColorStop(0, f.back ? '#3f7a26' : '#6fb23e');
    g.addColorStop(1, f.back ? '#1f4a16' : '#2f6a1e');
    ctx.fillStyle = g;
    ctx.fill(leaf);
    ctx.strokeStyle = '#173a10';
    ctx.lineWidth = 0.9 * k;
    ctx.stroke(leaf);
    // midrib + serrations
    ctx.strokeStyle = 'rgba(200,230,140,0.5)';
    ctx.lineWidth = 0.7 * k;
    ctx.beginPath();
    ctx.moveTo(top.x, top.y);
    ctx.quadraticCurveTo(mid.x, mid.y, tip.x, tip.y);
    ctx.stroke();
    ctx.strokeStyle = 'rgba(16,40,10,0.55)';
    for (let s = 0.25; s < 0.95; s += 0.14) {
      const px = (1 - s) * (1 - s) * top.x + 2 * (1 - s) * s * mid.x + s * s * tip.x;
      const py = (1 - s) * (1 - s) * top.y + 2 * (1 - s) * s * mid.y + s * s * tip.y;
      ctx.beginPath();
      ctx.moveTo(px, py);
      ctx.lineTo(px + nx * wdt * 0.9 + dx * 1.5 * k, py + ny * wdt * 0.9 + 1.5 * k);
      ctx.stroke();
    }
  }
  // coconuts
  for (let i = 0; i < 3; i++) {
    const x = top.x + (i - 1) * 2.4 * k, y = top.y + 2.2 * k + (i % 2) * 1.2 * k;
    const g = ctx.createRadialGradient(x - 0.6 * k, y - 0.6 * k, 0, x, y, 2 * k);
    g.addColorStop(0, '#a07a44');
    g.addColorStop(1, '#3e2a14');
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.arc(x, y, 1.9 * k, 0, Math.PI * 2);
    ctx.fill();
  }
}

/** Branching saguaro-like cactus drawn with layered round strokes. */
function drawCactus(ctx: Ctx, k: number, r: Prng): void {
  const H = r.range(24, 31) * k;
  const p = new Path2D();
  p.moveTo(0, 0);
  p.lineTo(0, -H);
  const ly = -H * r.range(0.38, 0.5), lx = -r.range(7, 9) * k;
  p.moveTo(0, ly);
  p.lineTo(lx + 2 * k, ly);
  p.quadraticCurveTo(lx, ly, lx, ly - 3 * k);
  p.lineTo(lx, ly - H * r.range(0.25, 0.35));
  if (r.chance(0.8)) {
    const ry = -H * r.range(0.55, 0.65), rx = r.range(6.5, 8.5) * k;
    p.moveTo(0, ry);
    p.lineTo(rx - 2 * k, ry);
    p.quadraticCurveTo(rx, ry, rx, ry - 3 * k);
    p.lineTo(rx, ry - H * r.range(0.2, 0.3));
  }
  ctx.lineCap = 'round';
  ctx.lineJoin = 'round';
  ctx.strokeStyle = '#1c3a14';
  ctx.lineWidth = 8 * k;
  ctx.stroke(p);
  ctx.strokeStyle = '#3f7a2e';
  ctx.lineWidth = 6.2 * k;
  ctx.stroke(p);
  ctx.save();
  ctx.translate(1.2 * k, 0.4 * k);
  ctx.strokeStyle = '#2a5a20';
  ctx.lineWidth = 3 * k;
  ctx.stroke(p);
  ctx.restore();
  ctx.save();
  ctx.translate(-1.5 * k, -0.3 * k);
  ctx.strokeStyle = '#7cba52';
  ctx.lineWidth = 1.6 * k;
  ctx.stroke(p);
  ctx.restore();
  // spines
  ctx.fillStyle = 'rgba(255,250,210,0.8)';
  for (let i = 0; i < 18; i++) {
    const y = -r.range(2, H - 2);
    ctx.fillRect(r.range(-2.5, 2.5) * k, y, 0.8 * k, 0.8 * k);
  }
  if (r.chance(0.5)) {
    ctx.fillStyle = '#ff6f9a';
    ctx.beginPath();
    ctx.arc(0, -H - 0.5 * k, 1.8 * k, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = '#ffd0e0';
    ctx.beginPath();
    ctx.arc(-0.5 * k, -H - 1 * k, 0.7 * k, 0, Math.PI * 2);
    ctx.fill();
  }
}

interface Seg { x0: number; y0: number; x1: number; y1: number; cx: number; cy: number; w: number }

/** Bare, twisted tree (swamp) or a charred, ember-speckled one (lava). */
function drawDead(ctx: Ctx, k: number, r: Prng, charred: boolean): void {
  const segs: Seg[] = [];
  const grow = (x: number, y: number, a: number, len: number, w: number, depth: number) => {
    const x1 = x + Math.cos(a) * len, y1 = y + Math.sin(a) * len;
    const bend = r.range(-0.35, 0.35) * len;
    segs.push({ x0: x, y0: y, x1, y1, cx: (x + x1) / 2 - Math.sin(a) * bend, cy: (y + y1) / 2 + Math.cos(a) * bend * 0.3, w });
    if (depth <= 0) return;
    const nb = depth > 1 ? 2 : r.int(1, 2);
    for (let i = 0; i < nb; i++) {
      const na = a + (i === 0 ? -1 : 1) * r.range(0.35, 0.75);
      grow(x1, y1, na, len * r.range(0.6, 0.75), w * 0.62, depth - 1);
    }
  };
  grow(0, 0, -Math.PI / 2 + r.range(-0.15, 0.15), r.range(16, 20) * k, 4.4 * k, charred ? 2 : 3);
  const pal = charred
    ? { outline: '#0e0a08', bark: '#2c2420', light: '#5a4a40' }
    : { outline: '#20180f', bark: '#5c4a38', light: '#9a8466' };
  ctx.lineCap = 'round';
  const pass = (color: string, extra: number, dx: number) => {
    ctx.strokeStyle = color;
    for (const s of segs) {
      ctx.lineWidth = Math.max(0.6 * k, s.w + extra);
      ctx.beginPath();
      ctx.moveTo(s.x0 + dx, s.y0);
      ctx.quadraticCurveTo(s.cx + dx, s.cy, s.x1 + dx, s.y1);
      ctx.stroke();
    }
  };
  pass(pal.outline, 1.8 * k, 0);
  pass(pal.bark, 0, 0);
  ctx.globalAlpha = 0.7;
  for (const s of segs) {
    ctx.strokeStyle = pal.light;
    ctx.lineWidth = Math.max(0.5 * k, s.w * 0.35);
    ctx.beginPath();
    ctx.moveTo(s.x0 - s.w * 0.25, s.y0);
    ctx.quadraticCurveTo(s.cx - s.w * 0.25, s.cy, s.x1 - s.w * 0.25, s.y1);
    ctx.stroke();
  }
  ctx.globalAlpha = 1;
  if (charred) {
    // glowing embers in the cracks of the bark
    for (let i = 0; i < 3; i++) {
      const s = segs[r.int(0, Math.min(segs.length - 1, 4))];
      const t = r.next();
      const x = s.x0 + (s.x1 - s.x0) * t, y = s.y0 + (s.y1 - s.y0) * t;
      const g = ctx.createRadialGradient(x, y, 0, x, y, 3 * k);
      g.addColorStop(0, 'rgba(255,210,90,0.95)');
      g.addColorStop(0.35, 'rgba(255,110,20,0.7)');
      g.addColorStop(1, 'rgba(255,60,0,0)');
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.arc(x, y, 3 * k, 0, Math.PI * 2);
      ctx.fill();
    }
  } else {
    // hanging moss
    ctx.strokeStyle = 'rgba(120,138,90,0.85)';
    ctx.lineWidth = 0.9 * k;
    for (const s of segs) {
      if (s.w > 2.5 * k || r.chance(0.4)) continue;
      const len = r.range(4, 9) * k;
      ctx.beginPath();
      ctx.moveTo(s.x1, s.y1);
      ctx.quadraticCurveTo(s.x1 + 1.5 * k, s.y1 + len * 0.5, s.x1 - 0.5 * k, s.y1 + len);
      ctx.stroke();
    }
  }
}

/** Swamp willow: low dome crown with drooping strands. */
function drawWillow(ctx: Ctx, k: number, r: Prng): void {
  const pal = LEAVES.willow;
  const R = r.range(14, 16) * k;
  const cy = -r.range(22, 25) * k;
  trunk(ctx, k, cy + R * 0.3, 2.6 * k, '#6a5a44', '#40321f', '#1e160c');
  const blobs: Blob[] = [{ x: 0, y: cy, r: R * 0.6 }];
  for (let i = 0; i < 7; i++) {
    const a = Math.PI + (i / 6) * Math.PI + r.range(-0.2, 0.2);
    blobs.push({ x: Math.cos(a) * R * 0.62, y: cy + Math.sin(a) * R * 0.42 + R * 0.12, r: R * r.range(0.38, 0.5) });
  }
  shadeCrown(ctx, k, r, blobs, pal, 0, cy, R);
  // drooping strands over the lower half
  ctx.lineCap = 'round';
  for (let i = 0; i < 16; i++) {
    const x = r.range(-R * 0.95, R * 0.95);
    const y0 = cy + r.range(-0.1, 0.35) * R;
    const len = r.range(7, 13) * k;
    ctx.strokeStyle = i % 3 === 0 ? pal.hi : i % 3 === 1 ? pal.light : pal.dark;
    ctx.globalAlpha = 0.85;
    ctx.lineWidth = 1.1 * k;
    ctx.beginPath();
    ctx.moveTo(x, y0);
    ctx.quadraticCurveTo(x + (x > 0 ? 1.5 : -1.5) * k, y0 + len * 0.6, x + (x > 0 ? 0.8 : -0.8) * k, y0 + len);
    ctx.stroke();
  }
  ctx.globalAlpha = 1;
}
