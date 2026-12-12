// Small architecture / prop drawing kit for adventure-map objects (agent: map-art).
// Everything is drawn in a slightly oblique 3/4 view: front faces face the viewer, the depth axis
// recedes up and a little to the right (so right-hand side faces are visible, in shade). Light comes
// from the top-left; outlines are darker shades of the fill colour, never black.
import { makeCanvas, mix, shade, type Ctx } from '../paint';
import type { PlayerColor } from '../../../shared/constants';

/** Oblique depth vector per unit of depth (screen px). */
export const DX = 0.26, DY = -0.46;

export interface Mat { base: string; light: string; dark: string; deep: string; outline: string }

export function mat(base: string, outline?: string, lightAmt = 0.3): Mat {
  return { base, light: shade(base, lightAmt), dark: shade(base, -0.28), deep: shade(base, -0.48), outline: outline ?? shade(base, -0.62) };
}

export function poly(pts: number[]): Path2D {
  const p = new Path2D();
  p.moveTo(pts[0], pts[1]);
  for (let i = 2; i < pts.length; i += 2) p.lineTo(pts[i], pts[i + 1]);
  p.closePath();
  return p;
}

export function fillPath(ctx: Ctx, p: Path2D, fill: string | CanvasGradient | CanvasPattern, outline: string | null, lw: number): void {
  ctx.fillStyle = fill;
  ctx.fill(p);
  if (outline) {
    ctx.strokeStyle = outline;
    ctx.lineWidth = lw;
    ctx.lineJoin = 'round';
    ctx.stroke(p);
  }
}

export type Texture = 'stone' | 'brick' | 'plank' | 'log' | 'plaster' | null;

/** Surface texture lines clipped to a rectangle-ish face. */
export function texture(ctx: Ctx, k: number, clip: Path2D, x: number, y: number, w: number, h: number, tex: Texture, seed = 1): void {
  if (!tex) return;
  ctx.save();
  ctx.clip(clip);
  let s = seed * 9301 + 49297;
  const rnd = () => ((s = (s * 9301 + 49297) % 233280) / 233280);
  if (tex === 'stone' || tex === 'brick') {
    const rh = (tex === 'stone' ? 3.4 : 2.4) * k;
    const bw = (tex === 'stone' ? 6 : 4) * k;
    let row = 0;
    for (let yy = y + h - rh; yy > y - rh; yy -= rh, row++) {
      ctx.fillStyle = 'rgba(40,30,20,0.2)';
      ctx.fillRect(x, yy, w, 0.6 * k);
      ctx.fillStyle = 'rgba(255,255,240,0.14)';
      ctx.fillRect(x, yy + 0.6 * k, w, 0.5 * k);
      const off = (row % 2) * bw * 0.5 + rnd() * bw * 0.3;
      for (let xx = x + off; xx < x + w; xx += bw * (0.8 + rnd() * 0.4)) {
        ctx.fillStyle = 'rgba(40,30,20,0.2)';
        ctx.fillRect(xx, yy, 0.6 * k, rh);
      }
    }
  } else if (tex === 'plank') {
    for (let xx = x + 2.4 * k; xx < x + w; xx += 2.6 * k) {
      ctx.fillStyle = 'rgba(30,18,8,0.28)';
      ctx.fillRect(xx, y, 0.55 * k, h);
      ctx.fillStyle = 'rgba(255,230,190,0.1)';
      ctx.fillRect(xx + 0.55 * k, y, 0.5 * k, h);
    }
  } else if (tex === 'log') {
    const lh = 2.8 * k;
    for (let yy = y + h; yy > y; yy -= lh) {
      const g = ctx.createLinearGradient(0, yy - lh, 0, yy);
      g.addColorStop(0, 'rgba(255,230,180,0.18)');
      g.addColorStop(0.5, 'rgba(0,0,0,0)');
      g.addColorStop(1, 'rgba(30,16,6,0.35)');
      ctx.fillStyle = g;
      ctx.fillRect(x, yy - lh, w, lh);
    }
  } else if (tex === 'plaster') {
    for (let i = 0; i < (w * h) / (12 * k * k); i++) {
      ctx.fillStyle = rnd() < 0.5 ? 'rgba(80,60,40,0.1)' : 'rgba(255,255,255,0.12)';
      ctx.fillRect(x + rnd() * w, y + rnd() * h, 1.2 * k, 1.2 * k);
    }
  }
  ctx.restore();
}

/**
 * Box with front face [x, x+w] x [yb-h, yb] and oblique depth d. The right side face and the top are
 * visible. Front faces get a soft vertical light gradient and ambient occlusion at the foot.
 */
export function box(ctx: Ctx, k: number, x: number, yb: number, w: number, h: number, d: number, m: Mat, tex: Texture = null, top: Mat | null = m, seed = 1): void {
  const dx = DX * d, dy = DY * d;
  const front = poly([x, yb, x, yb - h, x + w, yb - h, x + w, yb]);
  const side = poly([x + w, yb, x + w, yb - h, x + w + dx, yb - h + dy, x + w + dx, yb + dy]);
  const g = ctx.createLinearGradient(x, yb - h, x + w * 0.4, yb);
  g.addColorStop(0, m.light);
  g.addColorStop(0.55, m.base);
  g.addColorStop(1, m.dark);
  fillPath(ctx, front, g, null, 0);
  texture(ctx, k, front, x, yb - h, w, h, tex, seed);
  const sg = ctx.createLinearGradient(x + w, 0, x + w + dx, 0);
  sg.addColorStop(0, m.dark);
  sg.addColorStop(1, m.deep);
  fillPath(ctx, side, sg, null, 0);
  texture(ctx, k, side, x + w, yb - h + dy, dx, h - dy, tex === 'log' ? 'log' : null, seed + 3);
  // ambient occlusion at the foot
  const ao = ctx.createLinearGradient(0, yb - Math.min(h, 6 * k), 0, yb);
  ao.addColorStop(0, 'rgba(20,14,8,0)');
  ao.addColorStop(1, 'rgba(20,14,8,0.28)');
  ctx.fillStyle = ao;
  ctx.fill(front);
  if (top) {
    const tp = poly([x, yb - h, x + w, yb - h, x + w + dx, yb - h + dy, x + dx, yb - h + dy]);
    fillPath(ctx, tp, top.light, null, 0);
  }
  ctx.strokeStyle = m.outline;
  ctx.lineWidth = 0.9 * k;
  ctx.lineJoin = 'round';
  ctx.beginPath();
  ctx.moveTo(x, yb);
  ctx.lineTo(x, yb - h);
  if (top) {
    ctx.lineTo(x + dx, yb - h + dy);
    ctx.lineTo(x + w + dx, yb - h + dy);
  } else ctx.lineTo(x + w, yb - h);
  ctx.lineTo(x + w + dx, yb + dy);
  ctx.lineTo(x + w, yb);
  ctx.closePath();
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(x, yb - h);
  ctx.lineTo(x + w, yb - h);
  ctx.lineTo(x + w, yb);
  ctx.moveTo(x + w, yb - h);
  if (top) ctx.lineTo(x + w + dx, yb - h + dy);
  ctx.globalAlpha = 0.6;
  ctx.stroke();
  ctx.globalAlpha = 1;
}

export type RoofTiles = 'shingle' | 'slate' | 'thatch' | 'leaf' | null;

function roofRows(ctx: Ctx, k: number, clip: Path2D, x0: number, x1: number, yTop: number, yBot: number, tiles: RoofTiles, m: Mat): void {
  if (!tiles) return;
  ctx.save();
  ctx.clip(clip);
  const rowH = (tiles === 'thatch' ? 2.2 : tiles === 'leaf' ? 2.6 : 2.3) * k;
  let row = 0;
  for (let y = yBot; y > yTop - rowH; y -= rowH, row++) {
    if (tiles === 'thatch') {
      ctx.strokeStyle = 'rgba(60,40,10,0.3)';
      ctx.lineWidth = 0.6 * k;
      for (let x = x0 + ((row * 1.7) % 2) * k; x < x1; x += 1.6 * k) {
        ctx.beginPath();
        ctx.moveTo(x, y);
        ctx.lineTo(x + 0.4 * k, y - rowH * 0.9);
        ctx.stroke();
      }
    } else if (tiles === 'leaf') {
      for (let x = x0 + (row % 2) * 1.6 * k; x < x1; x += 3.2 * k) {
        ctx.fillStyle = 'rgba(10,30,5,0.3)';
        ctx.beginPath();
        ctx.ellipse(x + 0.4 * k, y + 0.3 * k, 1.8 * k, 1.2 * k, 0, 0, Math.PI);
        ctx.fill();
        ctx.fillStyle = 'rgba(220,255,160,0.18)';
        ctx.beginPath();
        ctx.ellipse(x - 0.3 * k, y - 0.6 * k, 1.2 * k, 0.6 * k, 0, Math.PI, Math.PI * 2);
        ctx.fill();
      }
    } else {
      ctx.fillStyle = shade(m.deep, -0.1);
      ctx.globalAlpha = 0.45;
      ctx.fillRect(x0, y, x1 - x0, 0.6 * k);
      ctx.globalAlpha = 0.18;
      ctx.fillStyle = '#ffffff';
      ctx.fillRect(x0, y - rowH + 0.6 * k, x1 - x0, 0.45 * k);
      ctx.globalAlpha = 0.35;
      ctx.fillStyle = shade(m.deep, -0.1);
      const bw = (tiles === 'slate' ? 2.6 : 3.2) * k;
      for (let x = x0 + (row % 2) * bw * 0.5; x < x1; x += bw) ctx.fillRect(x, y - rowH, 0.5 * k, rowH);
      ctx.globalAlpha = 1;
    }
  }
  ctx.restore();
}

/**
 * Gable roof over a box (front face x..x+w, wall top at yb, depth d) with its ridge parallel to the
 * front. The right gable end shows the wall material `wall`.
 */
export function gableRoof(ctx: Ctx, k: number, x: number, yb: number, w: number, d: number, rh: number, m: Mat, wall: Mat, tiles: RoofTiles = 'shingle', ov = 2): void {
  const o = ov * k;
  const dx = DX * d, dy = DY * d;
  const FL = [x - o, yb + o * 0.6], FR = [x + w + o, yb + o * 0.6];
  const RL = [x - o * 0.4 + dx * 0.5, yb + dy * 0.5 - rh], RR = [x + w + o * 0.4 + dx * 0.5, yb + dy * 0.5 - rh];
  const BR = [x + w + dx, yb + dy];
  // gable end (wall material, in shade) with a small eave shadow
  const gable = poly([x + w, yb, BR[0], BR[1], RR[0] - o * 0.4, RR[1] + 1 * k]);
  fillPath(ctx, gable, wall.dark, wall.outline, 0.8 * k);
  // back slope peeking above the ridge for steep roofs
  const front = poly([FL[0], FL[1], FR[0], FR[1], RR[0], RR[1], RL[0], RL[1]]);
  const g = ctx.createLinearGradient(RL[0], RL[1], FL[0] + w * 0.3, FL[1]);
  g.addColorStop(0, m.light);
  g.addColorStop(0.5, m.base);
  g.addColorStop(1, m.dark);
  fillPath(ctx, front, g, null, 0);
  roofRows(ctx, k, front, x - o * 2, x + w + o * 2 + dx, RL[1], FL[1], tiles, m);
  // right rake edge in shade
  const rake = poly([FR[0], FR[1], FR[0] + 1.6 * k, FR[1] - 1 * k, RR[0] + 1.4 * k, RR[1] - 0.6 * k, RR[0], RR[1]]);
  fillPath(ctx, rake, m.deep, null, 0);
  ctx.strokeStyle = m.outline;
  ctx.lineWidth = 1 * k;
  ctx.lineJoin = 'round';
  ctx.stroke(front);
  // ridge highlight
  ctx.strokeStyle = m.light;
  ctx.lineWidth = 1.1 * k;
  ctx.beginPath();
  ctx.moveTo(RL[0] + 1 * k, RL[1] + 0.6 * k);
  ctx.lineTo(RR[0] - 1 * k, RR[1] + 0.6 * k);
  ctx.stroke();
}

/**
 * Front-gabled house: box walls whose gable faces the viewer, roof slopes receding in depth (left slope
 * lit, right slope in shade). Returns the apex of the front gable.
 */
export function gableFront(ctx: Ctx, k: number, x: number, yb: number, w: number, h: number, d: number, gh: number, wall: Mat, roof: Mat, tex: Texture = null, tiles: RoofTiles = 'shingle', seed = 1): [number, number] {
  const o = 1.8 * k;
  const dx = DX * d, dy = DY * d;
  box(ctx, k, x, yb, w, h, d, wall, tex, null, seed);
  const top = yb - h;
  const A = [x + w / 2, top - gh];
  const Ab = [A[0] + dx, A[1] + dy];
  // right slope (in shade)
  const right = poly([A[0], A[1], x + w + o, top + o * 0.6, x + w + o + dx, top + o * 0.6 + dy, Ab[0], Ab[1]]);
  const rg = ctx.createLinearGradient(A[0], A[1], x + w + o + dx, top + dy);
  rg.addColorStop(0, roof.base);
  rg.addColorStop(1, roof.deep);
  fillPath(ctx, right, rg, null, 0);
  roofRows(ctx, k, right, A[0], x + w + o + dx, Ab[1], top + o, tiles === 'leaf' || tiles === 'thatch' ? tiles : null, roof);
  ctx.strokeStyle = roof.outline;
  ctx.lineWidth = 1 * k;
  ctx.lineJoin = 'round';
  ctx.stroke(right);
  // left slope (lit): only its sliver beyond the front gable is visible above it
  const left = poly([A[0], A[1], Ab[0], Ab[1], x - o + dx, top + o * 0.6 + dy, x - o, top + o * 0.6]);
  const lg = ctx.createLinearGradient(x, top, Ab[0], Ab[1]);
  lg.addColorStop(0, roof.base);
  lg.addColorStop(1, roof.light);
  fillPath(ctx, left, lg, null, 0);
  roofRows(ctx, k, left, x - o, Ab[0], Ab[1], top + o, tiles === 'leaf' || tiles === 'thatch' ? tiles : null, roof);
  ctx.stroke(left);
  // front gable wall with a trim of roof edge
  const gable = poly([x, top, A[0], A[1], x + w, top]);
  const gg = ctx.createLinearGradient(x, A[1], x + w, top);
  gg.addColorStop(0, wall.light);
  gg.addColorStop(1, wall.base);
  fillPath(ctx, gable, gg, null, 0);
  texture(ctx, k, gable, x, A[1], w, gh, tex, seed + 7);
  ctx.strokeStyle = roof.dark;
  ctx.lineWidth = 2 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(x - o, top + o * 0.6);
  ctx.lineTo(A[0], A[1] - 0.6 * k);
  ctx.lineTo(x + w + o, top + o * 0.6);
  ctx.stroke();
  ctx.strokeStyle = roof.light;
  ctx.lineWidth = 0.7 * k;
  ctx.beginPath();
  ctx.moveTo(x - o + 0.4 * k, top + o * 0.6 - 0.9 * k);
  ctx.lineTo(A[0], A[1] - 1.4 * k);
  ctx.stroke();
  // ridge highlight receding
  ctx.strokeStyle = roof.light;
  ctx.lineWidth = 1 * k;
  ctx.beginPath();
  ctx.moveTo(A[0], A[1] - 0.5 * k);
  ctx.lineTo(Ab[0], Ab[1] - 0.5 * k);
  ctx.stroke();
  return [A[0], A[1]];
}

/** Pyramid (hip) roof over a square box; apex above the box centre. */
export function pyramidRoof(ctx: Ctx, k: number, x: number, yb: number, w: number, d: number, rh: number, m: Mat, tiles: RoofTiles = 'slate', ov = 2): void {
  const o = ov * k;
  const dx = DX * d, dy = DY * d;
  const FL = [x - o, yb + o * 0.5], FR = [x + w + o, yb + o * 0.5], BR = [x + w + dx + o, yb + dy + o * 0.5];
  const A = [x + w / 2 + dx / 2, yb + dy / 2 - rh];
  const front = poly([FL[0], FL[1], FR[0], FR[1], A[0], A[1]]);
  const g = ctx.createLinearGradient(FL[0], A[1], FR[0], FL[1]);
  g.addColorStop(0, m.light);
  g.addColorStop(0.6, m.base);
  g.addColorStop(1, m.dark);
  fillPath(ctx, front, g, null, 0);
  roofRows(ctx, k, front, FL[0], FR[0], A[1], FL[1], tiles, m);
  const side = poly([FR[0], FR[1], BR[0], BR[1], A[0], A[1]]);
  const sg = ctx.createLinearGradient(FR[0], 0, BR[0], 0);
  sg.addColorStop(0, m.dark);
  sg.addColorStop(1, m.deep);
  fillPath(ctx, side, sg, null, 0);
  roofRows(ctx, k, side, FR[0], BR[0], A[1], FR[1], tiles === 'slate' || tiles === 'shingle' ? null : tiles, m);
  ctx.strokeStyle = m.outline;
  ctx.lineWidth = 1 * k;
  ctx.lineJoin = 'round';
  ctx.beginPath();
  ctx.moveTo(FL[0], FL[1]);
  ctx.lineTo(FR[0], FR[1]);
  ctx.lineTo(BR[0], BR[1]);
  ctx.lineTo(A[0], A[1]);
  ctx.closePath();
  ctx.moveTo(FR[0], FR[1]);
  ctx.lineTo(A[0], A[1]);
  ctx.stroke();
}

/** Cylinder (round tower body) standing on (cx, yb). */
export function cylinder(ctx: Ctx, k: number, cx: number, yb: number, r: number, h: number, m: Mat, tex: Texture = 'stone', capTop = true): void {
  const ry = r * 0.36;
  const body = new Path2D();
  body.moveTo(cx - r, yb - h);
  body.lineTo(cx - r, yb);
  body.ellipse(cx, yb, r, ry, 0, Math.PI, 0, true);
  body.lineTo(cx + r, yb - h);
  body.ellipse(cx, yb - h, r, ry, 0, 0, Math.PI, false);
  body.closePath();
  const g = ctx.createLinearGradient(cx - r, 0, cx + r, 0);
  g.addColorStop(0, m.base);
  g.addColorStop(0.25, m.light);
  g.addColorStop(0.6, m.base);
  g.addColorStop(0.85, m.dark);
  g.addColorStop(1, m.deep);
  fillPath(ctx, body, g, null, 0);
  if (tex) {
    ctx.save();
    ctx.clip(body);
    const rh = 3.4 * k;
    let row = 0;
    for (let y = yb - rh; y > yb - h - rh; y -= rh, row++) {
      ctx.strokeStyle = 'rgba(40,30,20,0.22)';
      ctx.lineWidth = 0.6 * k;
      ctx.beginPath();
      ctx.ellipse(cx, y, r, ry, 0, 0, Math.PI);
      ctx.stroke();
      for (let a = 0.25 + (row % 2) * 0.3; a < Math.PI; a += 0.62) {
        const xx = cx - Math.cos(a) * r;
        ctx.beginPath();
        ctx.moveTo(xx, y + Math.sin(a) * ry);
        ctx.lineTo(xx, y + Math.sin(a) * ry - rh);
        ctx.stroke();
      }
    }
    ctx.restore();
  }
  const ao = ctx.createLinearGradient(0, yb - 6 * k, 0, yb + ry);
  ao.addColorStop(0, 'rgba(20,14,8,0)');
  ao.addColorStop(1, 'rgba(20,14,8,0.3)');
  ctx.fillStyle = ao;
  ctx.fill(body);
  ctx.strokeStyle = m.outline;
  ctx.lineWidth = 0.9 * k;
  ctx.stroke(body);
  if (capTop) {
    ctx.beginPath();
    ctx.ellipse(cx, yb - h, r, ry, 0, 0, Math.PI * 2);
    ctx.fillStyle = m.light;
    ctx.fill();
    ctx.stroke();
  }
}

/** Conical roof sitting on a cylinder top at (cx, yb). */
export function coneRoof(ctx: Ctx, k: number, cx: number, yb: number, r: number, rh: number, m: Mat, tiles: RoofTiles = 'slate', flare = 1.18): void {
  const R = r * flare, ry = R * 0.36;
  const p = new Path2D();
  p.moveTo(cx - R, yb);
  p.quadraticCurveTo(cx - R * 0.35, yb - rh * 0.45, cx, yb - rh);
  p.quadraticCurveTo(cx + R * 0.35, yb - rh * 0.45, cx + R, yb);
  p.ellipse(cx, yb, R, ry, 0, 0, Math.PI, false);
  p.closePath();
  const g = ctx.createLinearGradient(cx - R, 0, cx + R, 0);
  g.addColorStop(0, m.base);
  g.addColorStop(0.3, m.light);
  g.addColorStop(0.65, m.base);
  g.addColorStop(1, m.deep);
  fillPath(ctx, p, g, null, 0);
  if (tiles) {
    ctx.save();
    ctx.clip(p);
    for (let i = 1; i < 6; i++) {
      const f = i / 6;
      ctx.strokeStyle = 'rgba(0,0,0,0.22)';
      ctx.lineWidth = 0.6 * k;
      ctx.beginPath();
      ctx.ellipse(cx, yb - rh + rh * f, R * f, ry * f, 0, 0, Math.PI);
      ctx.stroke();
    }
    ctx.restore();
  }
  ctx.strokeStyle = m.outline;
  ctx.lineWidth = 1 * k;
  ctx.stroke(p);
}

/** Crenellations along a wall top (front edge from x0 to x1 at y, merlon height mh, depth d). */
export function merlons(ctx: Ctx, k: number, x0: number, x1: number, y: number, mh: number, d: number, m: Mat, spiky = false): void {
  const mw = 3.2 * k, gap = 2.4 * k;
  const n = Math.max(1, Math.floor((x1 - x0 + gap) / (mw + gap)));
  const step = (x1 - x0 - mw) / Math.max(1, n - 1);
  for (let i = 0; i < n; i++) {
    const x = x0 + i * step;
    if (spiky) {
      const p = poly([x, y, x + mw / 2 + DX * d * 0.5, y - mh * 1.6 + DY * d * 0.5, x + mw, y]);
      fillPath(ctx, p, i % 2 ? m.base : m.light, m.outline, 0.7 * k);
    } else box(ctx, k, x, y, mw, mh, d, m, null, m);
  }
}

/** Arched opening (gate or door). style: 'wood' doors, 'portcullis' iron grid, 'dark' empty. */
export function archDoor(ctx: Ctx, k: number, cx: number, yb: number, w: number, h: number, frame: Mat, style: 'wood' | 'portcullis' | 'dark' = 'wood', pointed = false): void {
  const p = new Path2D();
  p.moveTo(cx - w / 2, yb);
  p.lineTo(cx - w / 2, yb - h + w / 2);
  if (pointed) {
    p.quadraticCurveTo(cx - w / 2, yb - h + w * 0.1, cx, yb - h - w * 0.15);
    p.quadraticCurveTo(cx + w / 2, yb - h + w * 0.1, cx + w / 2, yb - h + w / 2);
  } else p.arc(cx, yb - h + w / 2, w / 2, Math.PI, 0);
  p.lineTo(cx + w / 2, yb);
  p.closePath();
  ctx.fillStyle = '#1a120c';
  ctx.fill(p);
  ctx.save();
  ctx.clip(p);
  if (style === 'wood') {
    const g = ctx.createLinearGradient(cx - w / 2, 0, cx + w / 2, 0);
    g.addColorStop(0, '#8a5c32');
    g.addColorStop(1, '#4e3018');
    ctx.fillStyle = g;
    ctx.fillRect(cx - w / 2 + 0.8 * k, yb - h - w, w - 1.6 * k, h + w);
    ctx.fillStyle = 'rgba(30,16,6,0.6)';
    for (let x = cx - w / 2 + 2 * k; x < cx + w / 2; x += 2.2 * k) ctx.fillRect(x, yb - h - w, 0.5 * k, h + w);
    ctx.fillStyle = '#2a1c10';
    ctx.fillRect(cx - 0.3 * k, yb - h - w, 0.6 * k, h + w);
    ctx.fillStyle = '#9a9488';
    ctx.fillRect(cx - w / 2, yb - h * 0.62, w, 0.8 * k);
    ctx.fillRect(cx - w / 2, yb - h * 0.25, w, 0.8 * k);
  } else if (style === 'portcullis') {
    ctx.fillStyle = 'rgba(255,190,110,0.18)';
    ctx.fillRect(cx - w / 2, yb - h * 0.5, w, h * 0.5);
    ctx.strokeStyle = '#3a3a40';
    ctx.lineWidth = 0.8 * k;
    for (let x = cx - w / 2 + 1.6 * k; x < cx + w / 2; x += 2.2 * k) {
      ctx.beginPath();
      ctx.moveTo(x, yb - h - w);
      ctx.lineTo(x, yb - 1.5 * k);
      ctx.stroke();
    }
    for (let y = yb - 2 * k; y > yb - h - w; y -= 2.4 * k) {
      ctx.beginPath();
      ctx.moveTo(cx - w / 2, y);
      ctx.lineTo(cx + w / 2, y);
      ctx.stroke();
    }
  }
  ctx.restore();
  ctx.strokeStyle = frame.light;
  ctx.lineWidth = 1.6 * k;
  ctx.stroke(p);
  ctx.strokeStyle = frame.outline;
  ctx.lineWidth = 0.7 * k;
  ctx.stroke(p);
}

/** Window: dark recess with glowing glass; optional arched top. */
export function windowLit(ctx: Ctx, k: number, x: number, y: number, w: number, h: number, glass: string, frame: string, arched = true): void {
  const p = new Path2D();
  p.moveTo(x, y + h);
  p.lineTo(x, y + (arched ? w / 2 : 0));
  if (arched) p.arc(x + w / 2, y + w / 2, w / 2, Math.PI, 0);
  else p.lineTo(x + w, y);
  p.lineTo(x + w, y + h);
  p.closePath();
  const g = ctx.createLinearGradient(x, y, x + w, y + h);
  g.addColorStop(0, shade(glass, 0.35));
  g.addColorStop(1, shade(glass, -0.25));
  ctx.fillStyle = g;
  ctx.fill(p);
  ctx.strokeStyle = frame;
  ctx.lineWidth = 0.7 * k;
  ctx.stroke(p);
  if (h > 3 * k) {
    ctx.fillStyle = frame;
    ctx.fillRect(x + w / 2 - 0.3 * k, y + 0.5 * k, 0.6 * k, h - 0.5 * k);
  }
}

/** Soft ground shadow polygon cast to the lower right. */
export function castShadow(ctx: Ctx, x: number, yb: number, w: number, h: number, alpha = 0.25): void {
  ctx.fillStyle = `rgba(10,16,6,${alpha})`;
  ctx.beginPath();
  ctx.moveTo(x, yb);
  ctx.lineTo(x + w, yb);
  ctx.lineTo(x + w + h * 0.45, yb - h * 0.12);
  ctx.lineTo(x + h * 0.45, yb - h * 0.12);
  ctx.closePath();
  ctx.fill();
}

/** Soft elliptical shadow. */
export function blobShadow(ctx: Ctx, x: number, y: number, rx: number, ry: number, alpha = 0.32): void {
  const g = ctx.createRadialGradient(0, 0, 0, 0, 0, rx);
  g.addColorStop(0, `rgba(10,16,6,${alpha})`);
  g.addColorStop(0.6, `rgba(10,16,6,${alpha * 0.6})`);
  g.addColorStop(1, 'rgba(10,16,6,0)');
  ctx.save();
  ctx.translate(x, y);
  ctx.scale(1, ry / rx);
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(0, 0, rx, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
}

/** Waving flag on a pole (per frame; cheap). Pole foot at (x, y), height h; dir = side the cloth flies to. */
export function drawFlag(ctx: Ctx, k: number, x: number, y: number, h: number, color: PlayerColor, t: number, ph = 0, dir: 1 | -1 = 1, size = 1): void {
  const top = y - h;
  ctx.strokeStyle = '#3a2814';
  ctx.lineWidth = 1.3 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(x, y);
  ctx.lineTo(x, top);
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,230,190,0.35)';
  ctx.lineWidth = 0.5 * k;
  ctx.beginPath();
  ctx.moveTo(x - 0.35 * k, y - 1 * k);
  ctx.lineTo(x - 0.35 * k, top + 1 * k);
  ctx.stroke();
  const fw = 10 * k * size, fh = 6.5 * k * size;
  const n = 5;
  const tp: [number, number][] = [], bt: [number, number][] = [];
  for (let i = 0; i <= n; i++) {
    const f = i / n;
    const wv = Math.sin(t * 5.2 - f * 3.2 + ph) * 1.5 * k * size * f;
    const xx = x + dir * fw * f * (1 - 0.04 * Math.abs(Math.sin(t * 5.2 + ph)));
    tp.push([xx, top + 1 * k + wv]);
    bt.push([xx, top + 1 * k + fh - f * 0.8 * k + wv]);
  }
  const p = new Path2D();
  p.moveTo(tp[0][0], tp[0][1]);
  for (let i = 1; i <= n; i++) p.lineTo(tp[i][0], tp[i][1]);
  // swallow-tail notch
  const tipX = tp[n][0] - dir * 2.4 * k * size;
  p.lineTo(tipX, (tp[n][1] + bt[n][1]) / 2);
  for (let i = n; i >= 0; i--) p.lineTo(bt[i][0], bt[i][1]);
  p.closePath();
  const g = ctx.createLinearGradient(x, top, x + dir * fw, top + fh);
  g.addColorStop(0, color.light);
  g.addColorStop(0.35, color.main);
  g.addColorStop(1, color.dark);
  ctx.fillStyle = g;
  ctx.fill(p);
  // fold shading following the wave
  ctx.save();
  ctx.clip(p);
  for (let i = 1; i < n; i++) {
    const s = Math.sin(t * 5.2 - (i / n) * 3.2 + ph);
    ctx.fillStyle = s > 0 ? 'rgba(255,255,255,0.14)' : 'rgba(0,0,0,0.16)';
    ctx.fillRect(tp[i][0] - (dir * fw) / n / 2, top, (dir * fw) / n, fh + 4 * k);
  }
  ctx.restore();
  ctx.strokeStyle = color.dark;
  ctx.lineWidth = 0.7 * k;
  ctx.lineJoin = 'round';
  ctx.stroke(p);
  ctx.fillStyle = '#e8c547';
  ctx.beginPath();
  ctx.arc(x, top - 0.6 * k, 1.1 * k, 0, Math.PI * 2);
  ctx.fill();
}

/** Pennant-free brazier flame (per frame). */
export function drawFlame(ctx: Ctx, k: number, x: number, y: number, s: number, t: number, ph: number, inner = '#ffe9a0', outer = '#ff7a2e'): void {
  const f = 0.85 + 0.15 * Math.sin(t * 11 + ph) + 0.08 * Math.sin(t * 17.3 + ph * 2);
  const g = ctx.createRadialGradient(x, y - 2 * k * s, 0, x, y - 2 * k * s, 9 * k * s * f);
  g.addColorStop(0, 'rgba(255,170,60,0.45)');
  g.addColorStop(1, 'rgba(255,90,20,0)');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(x, y - 2 * k * s, 9 * k * s * f, 0, Math.PI * 2);
  ctx.fill();
  const hgt = 6 * k * s * f;
  const sway = Math.sin(t * 7 + ph) * 0.8 * k * s;
  ctx.fillStyle = outer;
  ctx.beginPath();
  ctx.moveTo(x - 2.2 * k * s, y);
  ctx.quadraticCurveTo(x - 2.4 * k * s, y - hgt * 0.5, x + sway, y - hgt);
  ctx.quadraticCurveTo(x + 2.4 * k * s, y - hgt * 0.5, x + 2.2 * k * s, y);
  ctx.closePath();
  ctx.fill();
  ctx.fillStyle = inner;
  ctx.beginPath();
  ctx.moveTo(x - 1.1 * k * s, y);
  ctx.quadraticCurveTo(x - 1.2 * k * s, y - hgt * 0.35, x + sway * 0.6, y - hgt * 0.62);
  ctx.quadraticCurveTo(x + 1.2 * k * s, y - hgt * 0.35, x + 1.1 * k * s, y);
  ctx.closePath();
  ctx.fill();
}

const glowCache = new Map<string, HTMLCanvasElement>();

/** Cached soft radial glow sprite (rgb = 'r,g,b'). */
export function glowSprite(rgb: string, r: number): HTMLCanvasElement {
  const rr = Math.max(2, Math.round(r));
  const key = `${rgb}|${rr}`;
  let c = glowCache.get(key);
  if (!c) {
    const [cv, ctx] = makeCanvas(rr * 2, rr * 2);
    const g = ctx.createRadialGradient(rr, rr, 0, rr, rr, rr);
    g.addColorStop(0, `rgba(${rgb},0.75)`);
    g.addColorStop(0.35, `rgba(${rgb},0.32)`);
    g.addColorStop(1, `rgba(${rgb},0)`);
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, rr * 2, rr * 2);
    glowCache.set(key, cv);
    c = cv;
  }
  return c;
}

/** Additive glow (per frame; one cached drawImage). */
export function drawGlow(ctx: Ctx, x: number, y: number, r: number, rgb: string, alpha: number): void {
  const g = glowSprite(rgb, r);
  const prevA = ctx.globalAlpha, prevOp = ctx.globalCompositeOperation;
  ctx.globalAlpha = prevA * Math.max(0, Math.min(1, alpha));
  ctx.globalCompositeOperation = 'lighter';
  ctx.drawImage(g, x - g.width / 2, y - g.height / 2);
  ctx.globalAlpha = prevA;
  ctx.globalCompositeOperation = prevOp;
}

export { mix, shade };
