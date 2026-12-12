// Town art kit: faction styles + architectural primitives (oblique 3/4 projection, light from the
// top-left). Units are "scene units" of the 1000x460 virtual panorama. Agent: battle-art.
import type { FactionId } from '../../../shared/types';
import { mix, rgba, shade, type Ctx } from '../paint';
import { Rng } from '../../../shared/rng';

export { mix, rgba, shade, Rng };
export type { Ctx };

export interface Style {
  f: FactionId;
  wall: string; wallDark: string; trim: string;
  roof: string; roofAlt: string; wood: string; metal: string;
  glow: string; banner: string; emblem: string; accent: string;
  skyTop: string; skyMid: string; skyLow: string; far1: string; far2: string; far3: string;
  ground: string; ground2: string; path: string; foliage: string; foliage2: string;
}

export const STYLES: Record<FactionId, Style> = {
  dominion: {
    f: 'dominion',
    wall: '#ece2cc', wallDark: '#c9bb9c', trim: '#d6c39a',
    roof: '#2f5ea8', roofAlt: '#b8483a', wood: '#7a5634', metal: '#e8c547',
    glow: '#ffd77a', banner: '#2c5aa0', emblem: '#e8c547', accent: '#f5f0e1',
    skyTop: '#5d95d0', skyMid: '#a9cdea', skyLow: '#f1ead6', far1: '#9fb6cc', far2: '#86a487', far3: '#5f8a4c',
    ground: '#6e9a48', ground2: '#88ad58', path: '#cdb88c', foliage: '#4f8a3a', foliage2: '#6fa848',
  },
  sylvan: {
    f: 'sylvan',
    wall: '#9a7650', wallDark: '#6b4f2e', trim: '#c9a86a',
    roof: '#4f8a3a', roofAlt: '#7aa83e', wood: '#6b4f2e', metal: '#c9e27a',
    glow: '#f6e27a', banner: '#3f7d3a', emblem: '#c9e27a', accent: '#e8f0c0',
    skyTop: '#6aa4c4', skyMid: '#b6d8c8', skyLow: '#f2eac0', far1: '#8fb0a0', far2: '#5f8a60', far3: '#3f6a3e',
    ground: '#557f36', ground2: '#76a046', path: '#a98f62', foliage: '#3f7d3a', foliage2: '#6fae48',
  },
  covenant: {
    f: 'covenant',
    wall: '#55495e', wallDark: '#3a3044', trim: '#cfc6b0',
    roof: '#4a3260', roofAlt: '#2e2236', wood: '#3e2e2a', metal: '#cfc6b0',
    glow: '#ff7a2e', banner: '#5a3f73', emblem: '#ff7a2e', accent: '#cfc6b0',
    skyTop: '#2a1c34', skyMid: '#6a3a4a', skyLow: '#d0784a', far1: '#5a3a4a', far2: '#3e2a38', far3: '#2e2230',
    ground: '#4a4038', ground2: '#5e5246', path: '#7a6a58', foliage: '#4a4a34', foliage2: '#5e5a3a',
  },
};

export type P2 = [number, number];
/** Oblique depth axis (up-right). */
export const DX = 0.55, DY = -0.33;

export function ol(c: string): string {
  return mix(shade(c, -0.6), '#1e1008', 0.25);
}

export function path(ctx: Ctx, pts: readonly P2[], close = true): void {
  ctx.beginPath();
  pts.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
  if (close) ctx.closePath();
}

/** Fill the current path with a linear gradient between two points, then outline. */
export function fillGrad(ctx: Ctx, c0: string, c1: string, x0: number, y0: number, x1: number, y1: number, outline: string | null, lw = 1): void {
  const g = ctx.createLinearGradient(x0, y0, x1, y1);
  g.addColorStop(0, c0);
  g.addColorStop(1, c1);
  ctx.fillStyle = g;
  ctx.fill();
  if (outline) { ctx.strokeStyle = outline; ctx.lineWidth = lw; ctx.lineJoin = 'round'; ctx.stroke(); }
}

export function glow(ctx: Ctx, x: number, y: number, r: number, color: string, a = 0.6): void {
  const g = ctx.createRadialGradient(x, y, 0, x, y, r);
  g.addColorStop(0, rgba(color, a));
  g.addColorStop(0.4, rgba(color, a * 0.4));
  g.addColorStop(1, rgba(color, 0));
  ctx.save();
  ctx.globalCompositeOperation = 'lighter';
  ctx.fillStyle = g;
  ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2); ctx.fill();
  ctx.restore();
}

export function shadowEllipse(ctx: Ctx, x: number, y: number, rx: number, ry: number, a = 0.3): void {
  const g = ctx.createRadialGradient(x, y, 0, x, y, rx);
  g.addColorStop(0, `rgba(10,8,20,${a})`);
  g.addColorStop(1, 'rgba(10,8,20,0)');
  ctx.save();
  ctx.translate(x, y); ctx.scale(1, ry / rx); ctx.translate(-x, -y);
  ctx.fillStyle = g;
  ctx.beginPath(); ctx.arc(x, y, rx, 0, Math.PI * 2); ctx.fill();
  ctx.restore();
}

export type Texture = 'stone' | 'brick' | 'plank' | 'log' | 'none';

/** Masonry / plank texture over a rectangle (clip applied by caller or here). */
export function texture(ctx: Ctx, kind: Texture, x0: number, y0: number, w: number, h: number, base: string, seed: number): void {
  if (kind === 'none') return;
  const rng = new Rng(seed);
  ctx.save();
  ctx.beginPath(); ctx.rect(x0, y0, w, h); ctx.clip();
  ctx.lineWidth = 0.7;
  if (kind === 'stone' || kind === 'brick') {
    const ch = kind === 'stone' ? 7 : 4.5, cw = kind === 'stone' ? 13 : 9;
    ctx.strokeStyle = rgba(shade(base, -0.4), 0.35);
    for (let y = y0 + h; y > y0; y -= ch) {
      ctx.beginPath(); ctx.moveTo(x0, y); ctx.lineTo(x0 + w, y); ctx.stroke();
      const off = (Math.round((y0 + h - y) / ch) % 2) * cw * 0.5;
      for (let x = x0 - off; x < x0 + w; x += cw * rng.range(0.85, 1.15)) {
        ctx.beginPath(); ctx.moveTo(x, y); ctx.lineTo(x, y - ch); ctx.stroke();
      }
    }
    // a few lighter / darker stones
    for (let i = 0; i < (w * h) / 260; i++) {
      ctx.fillStyle = rgba(rng.next() < 0.5 ? shade(base, 0.25) : shade(base, -0.2), 0.25);
      ctx.fillRect(x0 + rng.next() * w, y0 + rng.next() * h, cw * 0.8, ch * 0.75);
    }
  } else if (kind === 'plank') {
    ctx.strokeStyle = rgba(shade(base, -0.45), 0.5);
    for (let x = x0 + 4; x < x0 + w; x += 5 + rng.next() * 2) {
      ctx.beginPath(); ctx.moveTo(x, y0); ctx.lineTo(x + rng.range(-0.6, 0.6), y0 + h); ctx.stroke();
    }
    ctx.strokeStyle = rgba(shade(base, 0.3), 0.25);
    for (let x = x0 + 2; x < x0 + w; x += 11) { ctx.beginPath(); ctx.moveTo(x, y0); ctx.lineTo(x, y0 + h); ctx.stroke(); }
  } else if (kind === 'log') {
    for (let y = y0 + h; y > y0; y -= 5) {
      ctx.strokeStyle = rgba(shade(base, -0.45), 0.55);
      ctx.beginPath(); ctx.moveTo(x0, y); ctx.lineTo(x0 + w, y); ctx.stroke();
      ctx.strokeStyle = rgba(shade(base, 0.3), 0.3);
      ctx.beginPath(); ctx.moveTo(x0, y - 2.2); ctx.lineTo(x0 + w, y - 2.2); ctx.stroke();
    }
  }
  ctx.restore();
}

export interface BoxOpts { tex?: Texture; seed?: number; side?: string; flatTop?: string | null; }

/** A building block: front face (w x h) whose base center is (cx, by), plus a receding right side of depth d. */
export function box(ctx: Ctx, cx: number, by: number, w: number, h: number, d: number, wall: string, o: BoxOpts = {}): void {
  const x0 = cx - w / 2, x1 = cx + w / 2, top = by - h;
  const sdx = d * DX, sdy = d * DY;
  // side face
  path(ctx, [[x1, by], [x1 + sdx, by + sdy], [x1 + sdx, top + sdy], [x1, top]]);
  const side = o.side ?? shade(wall, -0.28);
  fillGrad(ctx, side, shade(side, -0.15), x1, top, x1 + sdx, by, ol(wall));
  if (o.tex && o.tex !== 'none') {
    ctx.save();
    path(ctx, [[x1, by], [x1 + sdx, by + sdy], [x1 + sdx, top + sdy], [x1, top]]);
    ctx.clip();
    ctx.transform(1, DY / DX, 0, 1, x1, -x1 * (DY / DX));
    texture(ctx, o.tex, x1, top, sdx, h, side, (o.seed ?? 1) + 7);
    ctx.restore();
  }
  // front face
  path(ctx, [[x0, by], [x1, by], [x1, top], [x0, top]]);
  fillGrad(ctx, shade(wall, 0.12), shade(wall, -0.1), x0, top, x1, by, ol(wall));
  if (o.tex) texture(ctx, o.tex, x0, top, w, h, wall, o.seed ?? 1);
  // ambient occlusion at the base
  const ag = ctx.createLinearGradient(0, by - 8, 0, by);
  ag.addColorStop(0, 'rgba(20,12,8,0)');
  ag.addColorStop(1, 'rgba(20,12,8,0.25)');
  ctx.fillStyle = ag;
  ctx.fillRect(x0, by - 8, w, 8);
  if (o.flatTop) {
    path(ctx, [[x0, top], [x1, top], [x1 + sdx, top + sdy], [x0 + sdx, top + sdy]]);
    fillGrad(ctx, shade(o.flatTop, 0.1), shade(o.flatTop, -0.05), x0, top + sdy, x1, top, ol(o.flatTop));
  }
}

/** Gable roof over a box (ridge parallel to the front). `top` = y of the wall top. */
export function gableRoof(ctx: Ctx, cx: number, top: number, w: number, d: number, rh: number, roof: string, o = 4, tiles = true): void {
  const x0 = cx - w / 2 - o, x1 = cx + w / 2 + o;
  const rdx = (d / 2) * DX, rdy = (d / 2) * DY;
  // side gable (right)
  const gx = cx + w / 2;
  path(ctx, [[gx, top], [gx + d * DX, top + d * DY], [gx + rdx, top + rdy - rh]]);
  fillGrad(ctx, shade(roof, -0.2), shade(roof, -0.4), gx, top - rh, gx + d * DX, top, ol(roof));
  // front slope
  const pts: P2[] = [[x0, top + 2], [x1, top + 2], [x1 + rdx, top + rdy - rh], [x0 + rdx, top + rdy - rh]];
  path(ctx, pts);
  fillGrad(ctx, shade(roof, 0.18), shade(roof, -0.12), x0, top - rh, x1, top, ol(roof));
  if (tiles) {
    ctx.save();
    path(ctx, pts); ctx.clip();
    ctx.strokeStyle = rgba(shade(roof, -0.45), 0.45);
    ctx.lineWidth = 0.7;
    const rows = Math.max(2, Math.round(rh / 5));
    for (let i = 1; i < rows; i++) {
      const t = i / rows;
      ctx.beginPath();
      ctx.moveTo(x0 + rdx * t, top + 2 + (rdy - rh - 2) * t);
      ctx.lineTo(x1 + rdx * t, top + 2 + (rdy - rh - 2) * t);
      ctx.stroke();
    }
    ctx.strokeStyle = rgba(shade(roof, 0.35), 0.3);
    for (let x = x0 + 6; x < x1; x += 7) {
      ctx.beginPath(); ctx.moveTo(x, top + 2); ctx.lineTo(x + rdx, top + rdy - rh); ctx.stroke();
    }
    ctx.restore();
  }
  // ridge highlight
  ctx.beginPath(); ctx.moveTo(x0 + rdx, top + rdy - rh); ctx.lineTo(x1 + rdx, top + rdy - rh);
  ctx.strokeStyle = rgba(shade(roof, 0.5), 0.8); ctx.lineWidth = 1.2; ctx.stroke();
}

/** Four-sided pyramid roof over a square-ish block. */
export function pyramidRoof(ctx: Ctx, cx: number, top: number, w: number, d: number, rh: number, roof: string, o = 3): void {
  const x0 = cx - w / 2 - o, x1 = cx + w / 2 + o;
  const apex: P2 = [cx + (d / 2) * DX, top + (d / 2) * DY - rh];
  path(ctx, [[x1, top + 2], [x1 + d * DX, top + d * DY], apex]);
  fillGrad(ctx, shade(roof, -0.25), shade(roof, -0.42), x1, apex[1], x1 + d * DX, top, ol(roof));
  path(ctx, [[x0, top + 2], [x1, top + 2], apex]);
  fillGrad(ctx, shade(roof, 0.2), shade(roof, -0.1), x0, apex[1], x1, top, ol(roof));
}

/** Round tower with a roof. Base center (cx, by), radius r, wall height h. */
export function tower(ctx: Ctx, cx: number, by: number, r: number, h: number, wall: string, roofKind: 'cone' | 'crenel' | 'dome' | 'spike' | 'onion' | 'flat', roof: string, roofH: number, tex: Texture = 'stone', seed = 1): number {
  const top = by - h;
  // body (cylinder shading)
  ctx.beginPath();
  ctx.moveTo(cx - r, top);
  ctx.lineTo(cx - r, by);
  ctx.ellipse(cx, by, r, r * 0.3, 0, Math.PI, 0, true);
  ctx.lineTo(cx + r, top);
  ctx.closePath();
  const g = ctx.createLinearGradient(cx - r, 0, cx + r, 0);
  g.addColorStop(0, shade(wall, 0.05));
  g.addColorStop(0.3, shade(wall, 0.2));
  g.addColorStop(0.75, shade(wall, -0.15));
  g.addColorStop(1, shade(wall, -0.35));
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = ol(wall); ctx.lineWidth = 1; ctx.stroke();
  if (tex !== 'none') {
    ctx.save();
    ctx.beginPath(); ctx.rect(cx - r, top, r * 2, h + r * 0.3); ctx.clip();
    texture(ctx, tex, cx - r, top, r * 2, h, wall, seed);
    // re-apply roundness over the texture
    const g2 = ctx.createLinearGradient(cx - r, 0, cx + r, 0);
    g2.addColorStop(0, 'rgba(0,0,0,0.05)');
    g2.addColorStop(0.3, 'rgba(255,255,255,0.06)');
    g2.addColorStop(1, 'rgba(0,0,0,0.25)');
    ctx.fillStyle = g2;
    ctx.fillRect(cx - r, top, r * 2, h + r * 0.3);
    ctx.restore();
  }
  return roofOn(ctx, cx, top, r, roofKind, roof, roofH, wall);
}

/** Roof on a round top at (cx, top). Returns the y of the highest point. */
export function roofOn(ctx: Ctx, cx: number, top: number, r: number, kind: 'cone' | 'crenel' | 'dome' | 'spike' | 'onion' | 'flat', roof: string, roofH: number, wall: string): number {
  switch (kind) {
    case 'cone':
    case 'spike': {
      const o = kind === 'spike' ? r * 0.15 : r * 0.28;
      ctx.beginPath();
      ctx.moveTo(cx - r - o, top + 1);
      if (kind === 'spike') ctx.quadraticCurveTo(cx - r * 0.2, top - roofH * 0.45, cx, top - roofH);
      else ctx.lineTo(cx, top - roofH);
      if (kind === 'spike') ctx.quadraticCurveTo(cx + r * 0.2, top - roofH * 0.45, cx + r + o, top + 1);
      else ctx.lineTo(cx + r + o, top + 1);
      ctx.ellipse(cx, top + 1, r + o, (r + o) * 0.3, 0, 0, Math.PI);
      ctx.closePath();
      const g = ctx.createLinearGradient(cx - r, 0, cx + r, 0);
      g.addColorStop(0, shade(roof, 0.1));
      g.addColorStop(0.35, shade(roof, 0.28));
      g.addColorStop(1, shade(roof, -0.35));
      ctx.fillStyle = g; ctx.fill();
      ctx.strokeStyle = ol(roof); ctx.lineWidth = 1; ctx.stroke();
      // shingles
      ctx.save(); ctx.clip();
      ctx.strokeStyle = rgba(shade(roof, -0.45), 0.4); ctx.lineWidth = 0.6;
      for (let i = 1; i < 5; i++) {
        const y = top - roofH * (i / 5), rr = (r + o) * (1 - i / 5);
        ctx.beginPath(); ctx.ellipse(cx, y, rr, rr * 0.3, 0, 0, Math.PI); ctx.stroke();
      }
      ctx.restore();
      return top - roofH;
    }
    case 'dome':
    case 'onion': {
      ctx.beginPath();
      if (kind === 'onion') {
        ctx.moveTo(cx - r, top);
        ctx.bezierCurveTo(cx - r * 1.35, top - roofH * 0.45, cx - r * 0.1, top - roofH * 0.7, cx, top - roofH);
        ctx.bezierCurveTo(cx + r * 0.1, top - roofH * 0.7, cx + r * 1.35, top - roofH * 0.45, cx + r, top);
      } else {
        ctx.ellipse(cx, top, r, roofH, 0, Math.PI, 0);
      }
      ctx.ellipse(cx, top, r, r * 0.3, 0, 0, Math.PI);
      ctx.closePath();
      const g = ctx.createRadialGradient(cx - r * 0.4, top - roofH * 0.6, r * 0.05, cx, top - roofH * 0.3, r * 1.3);
      g.addColorStop(0, shade(roof, 0.5));
      g.addColorStop(0.5, roof);
      g.addColorStop(1, shade(roof, -0.4));
      ctx.fillStyle = g; ctx.fill();
      ctx.strokeStyle = ol(roof); ctx.lineWidth = 1; ctx.stroke();
      return top - roofH;
    }
    case 'crenel': {
      const n = Math.max(3, Math.round(r / 3.2));
      ctx.beginPath(); ctx.ellipse(cx, top, r * 1.08, r * 0.32, 0, 0, Math.PI * 2);
      ctx.fillStyle = shade(wall, -0.35); ctx.fill();
      for (let i = 0; i < n; i++) {
        const u = (i + 0.5) / n;
        const x = cx - r * 1.08 + u * r * 2.16;
        const bw = (r * 2.16) / n * 0.55;
        const lit = u < 0.5 ? 0.1 : -0.2;
        path(ctx, [[x - bw / 2, top + 2], [x + bw / 2, top + 2], [x + bw / 2, top - 4.5], [x - bw / 2, top - 4.5]]);
        fillGrad(ctx, shade(wall, lit + 0.1), shade(wall, lit - 0.1), x, top - 5, x, top + 2, ol(wall), 0.8);
      }
      return top - 5;
    }
    default:
      ctx.beginPath(); ctx.ellipse(cx, top, r, r * 0.3, 0, 0, Math.PI * 2);
      ctx.fillStyle = shade(wall, -0.2); ctx.fill();
      ctx.strokeStyle = ol(wall); ctx.lineWidth = 0.8; ctx.stroke();
      return top;
  }
}

/** Arched window, lit (warm glow) or dark. */
export function archWindow(ctx: Ctx, x: number, y: number, w: number, h: number, lit: string | null, frame: string): void {
  ctx.beginPath();
  ctx.moveTo(x - w / 2, y + h / 2);
  ctx.lineTo(x - w / 2, y - h / 2 + w / 2);
  ctx.arc(x, y - h / 2 + w / 2, w / 2, Math.PI, 0);
  ctx.lineTo(x + w / 2, y + h / 2);
  ctx.closePath();
  if (lit) {
    const g = ctx.createLinearGradient(0, y - h / 2, 0, y + h / 2);
    g.addColorStop(0, shade(lit, 0.35));
    g.addColorStop(1, shade(lit, -0.2));
    ctx.fillStyle = g;
  } else ctx.fillStyle = '#20161c';
  ctx.fill();
  ctx.strokeStyle = frame; ctx.lineWidth = 1.1; ctx.stroke();
  if (w > 4) {
    ctx.beginPath(); ctx.moveTo(x, y - h / 2 + 1); ctx.lineTo(x, y + h / 2); ctx.moveTo(x - w / 2, y + 0.5); ctx.lineTo(x + w / 2, y + 0.5);
    ctx.strokeStyle = rgba(shade(frame, -0.2), 0.8); ctx.lineWidth = 0.6; ctx.stroke();
  }
  if (lit) glow(ctx, x, y, w * 1.6, lit, 0.25);
}

export function rectWindow(ctx: Ctx, x: number, y: number, w: number, h: number, lit: string | null, frame: string): void {
  path(ctx, [[x - w / 2, y - h / 2], [x + w / 2, y - h / 2], [x + w / 2, y + h / 2], [x - w / 2, y + h / 2]]);
  ctx.fillStyle = lit ?? '#20161c';
  ctx.fill();
  ctx.strokeStyle = frame; ctx.lineWidth = 1; ctx.stroke();
  ctx.beginPath(); ctx.moveTo(x, y - h / 2); ctx.lineTo(x, y + h / 2);
  ctx.strokeStyle = rgba(shade(frame, -0.2), 0.8); ctx.lineWidth = 0.6; ctx.stroke();
  if (lit) glow(ctx, x, y, w * 1.4, lit, 0.2);
}

/** Arched wooden door; base center (x, by). */
export function door(ctx: Ctx, x: number, by: number, w: number, h: number, wood: string, frame: string): void {
  ctx.beginPath();
  ctx.moveTo(x - w / 2, by);
  ctx.lineTo(x - w / 2, by - h + w / 2);
  ctx.arc(x, by - h + w / 2, w / 2, Math.PI, 0);
  ctx.lineTo(x + w / 2, by);
  ctx.closePath();
  fillGrad(ctx, shade(wood, 0.1), shade(wood, -0.3), x - w / 2, by - h, x + w / 2, by, frame, 1.4);
  ctx.strokeStyle = rgba(shade(wood, -0.5), 0.7); ctx.lineWidth = 0.6;
  for (let i = 1; i < 3; i++) { ctx.beginPath(); ctx.moveTo(x - w / 2 + (w * i) / 3, by - h + 2); ctx.lineTo(x - w / 2 + (w * i) / 3, by); ctx.stroke(); }
  ctx.fillStyle = '#e8c547';
  ctx.beginPath(); ctx.arc(x + w * 0.25, by - h * 0.45, 0.9, 0, Math.PI * 2); ctx.fill();
}

/** Hanging banner with an emblem. Top-left at (x, y). */
export function banner(ctx: Ctx, x: number, y: number, w: number, h: number, S: Style): void {
  ctx.beginPath();
  ctx.moveTo(x, y);
  ctx.lineTo(x + w, y);
  ctx.lineTo(x + w, y + h);
  ctx.lineTo(x + w / 2, y + h - w * 0.35);
  ctx.lineTo(x, y + h);
  ctx.closePath();
  fillGrad(ctx, shade(S.banner, 0.2), shade(S.banner, -0.3), x, y, x + w, y + h, ol(S.banner), 0.8);
  ctx.strokeStyle = S.metal; ctx.lineWidth = 0.8;
  ctx.beginPath(); ctx.moveTo(x - 1.5, y); ctx.lineTo(x + w + 1.5, y); ctx.stroke();
  emblem(ctx, S, x + w / 2, y + h * 0.42, w * 0.3);
}

export function emblem(ctx: Ctx, S: Style, x: number, y: number, r: number): void {
  ctx.fillStyle = S.emblem;
  ctx.strokeStyle = S.emblem;
  if (S.f === 'dominion') {
    ctx.beginPath(); ctx.arc(x, y, r * 0.55, 0, Math.PI * 2); ctx.fill();
    ctx.lineWidth = Math.max(0.5, r * 0.18);
    for (let i = 0; i < 8; i++) {
      const a = (i / 8) * Math.PI * 2;
      ctx.beginPath(); ctx.moveTo(x + Math.cos(a) * r * 0.75, y + Math.sin(a) * r * 0.75); ctx.lineTo(x + Math.cos(a) * r * 1.15, y + Math.sin(a) * r * 1.15); ctx.stroke();
    }
  } else if (S.f === 'sylvan') {
    ctx.beginPath();
    ctx.moveTo(x, y - r * 1.2);
    ctx.quadraticCurveTo(x + r, y - r * 0.2, x, y + r * 1.1);
    ctx.quadraticCurveTo(x - r, y - r * 0.2, x, y - r * 1.2);
    ctx.fill();
    ctx.strokeStyle = shade(S.banner, -0.2); ctx.lineWidth = Math.max(0.4, r * 0.12);
    ctx.beginPath(); ctx.moveTo(x, y - r * 0.9); ctx.lineTo(x, y + r); ctx.stroke();
  } else {
    ctx.beginPath();
    ctx.moveTo(x, y - r * 1.3);
    ctx.quadraticCurveTo(x + r * 0.9, y - r * 0.2, x + r * 0.5, y + r * 0.6);
    ctx.quadraticCurveTo(x, y + r * 1.1, x - r * 0.5, y + r * 0.6);
    ctx.quadraticCurveTo(x - r * 0.9, y - r * 0.2, x, y - r * 1.3);
    ctx.fill();
    ctx.fillStyle = '#ffd27a';
    ctx.beginPath(); ctx.ellipse(x, y + r * 0.25, r * 0.28, r * 0.42, 0, 0, Math.PI * 2); ctx.fill();
  }
}

/** Flag on a pole: pole base at (x, by), pole height h. */
export function flag(ctx: Ctx, x: number, by: number, h: number, S: Style, flip = false): void {
  ctx.strokeStyle = '#4a3828'; ctx.lineWidth = 1.2;
  ctx.beginPath(); ctx.moveTo(x, by); ctx.lineTo(x, by - h); ctx.stroke();
  ctx.fillStyle = S.metal;
  ctx.beginPath(); ctx.arc(x, by - h - 1, 1.4, 0, Math.PI * 2); ctx.fill();
  const d = flip ? -1 : 1;
  const fw = h * 0.55, fh = h * 0.3;
  ctx.beginPath();
  ctx.moveTo(x, by - h);
  ctx.quadraticCurveTo(x + d * fw * 0.5, by - h - fh * 0.25, x + d * fw, by - h + fh * 0.1);
  ctx.lineTo(x + d * fw * 0.85, by - h + fh * 0.55);
  ctx.lineTo(x + d * fw, by - h + fh);
  ctx.quadraticCurveTo(x + d * fw * 0.5, by - h + fh * 0.8, x, by - h + fh);
  ctx.closePath();
  fillGrad(ctx, shade(S.banner, 0.25), shade(S.banner, -0.25), x, by - h, x + d * fw, by - h + fh, ol(S.banner), 0.7);
}

/** Crenellated wall top from x0 to x1 at height y (merlons). */
export function merlons(ctx: Ctx, x0: number, x1: number, y: number, size: number, wall: string): void {
  for (let x = x0; x < x1 - size * 0.4; x += size * 1.8) {
    path(ctx, [[x, y + 1], [x + size, y + 1], [x + size, y - size], [x, y - size]]);
    fillGrad(ctx, shade(wall, 0.15), shade(wall, -0.1), x, y - size, x + size, y, ol(wall), 0.8);
  }
}

/** Soft round foliage clump (lit from the top-left). */
export function foliage(ctx: Ctx, x: number, y: number, r: number, c: string, rng: Rng, lumps = 6): void {
  for (let i = 0; i < lumps; i++) {
    const a = (i / lumps) * Math.PI * 2 + rng.next() * 0.5;
    const px = x + Math.cos(a) * r * 0.45, py = y + Math.sin(a) * r * 0.32;
    const rr = r * (0.48 + rng.next() * 0.2);
    const g = ctx.createRadialGradient(px - rr * 0.4, py - rr * 0.45, rr * 0.05, px, py, rr);
    g.addColorStop(0, shade(c, 0.32));
    g.addColorStop(0.6, c);
    g.addColorStop(1, shade(c, -0.3));
    ctx.fillStyle = g;
    ctx.beginPath(); ctx.arc(px, py, rr, 0, Math.PI * 2); ctx.fill();
  }
  const g = ctx.createRadialGradient(x - r * 0.35, y - r * 0.4, r * 0.05, x, y, r * 0.8);
  g.addColorStop(0, shade(c, 0.4));
  g.addColorStop(0.6, c);
  g.addColorStop(1, shade(c, -0.25));
  ctx.fillStyle = g;
  ctx.beginPath(); ctx.arc(x, y - r * 0.08, r * 0.62, 0, Math.PI * 2); ctx.fill();
  // leaf specks
  ctx.fillStyle = rgba(shade(c, 0.5), 0.5);
  for (let i = 0; i < lumps * 2; i++) {
    const a = rng.next() * Math.PI * 2, d = rng.next() * r * 0.7;
    ctx.beginPath(); ctx.ellipse(x + Math.cos(a) * d - r * 0.15, y + Math.sin(a) * d * 0.7 - r * 0.15, 1.6, 0.9, -0.6, 0, Math.PI * 2); ctx.fill();
  }
}

/** Deciduous tree (trunk + crown); base at (x, by). */
export function tree(ctx: Ctx, x: number, by: number, h: number, trunk: string, leaf: string, rng: Rng): void {
  shadowEllipse(ctx, x + h * 0.12, by + 1, h * 0.32, h * 0.09, 0.3);
  ctx.beginPath();
  ctx.moveTo(x - h * 0.05, by);
  ctx.quadraticCurveTo(x - h * 0.03, by - h * 0.35, x - h * 0.02, by - h * 0.55);
  ctx.lineTo(x + h * 0.03, by - h * 0.55);
  ctx.quadraticCurveTo(x + h * 0.04, by - h * 0.35, x + h * 0.06, by);
  ctx.closePath();
  fillGrad(ctx, shade(trunk, 0.15), shade(trunk, -0.3), x - h * 0.05, 0, x + h * 0.06, 0, ol(trunk), 0.8);
  foliage(ctx, x, by - h * 0.68, h * 0.38, leaf, rng, 7);
}

/** Pine / fir tree. */
export function pine(ctx: Ctx, x: number, by: number, h: number, c: string, snow = false): void {
  ctx.fillStyle = '#4a3020';
  ctx.fillRect(x - h * 0.03, by - h * 0.12, h * 0.06, h * 0.12);
  for (let i = 0; i < 3; i++) {
    const y0 = by - h * (0.1 + i * 0.27), w = h * (0.32 - i * 0.07);
    path(ctx, [[x - w, y0], [x, y0 - h * 0.42], [x + w, y0]]);
    fillGrad(ctx, shade(c, 0.15), shade(c, -0.3), x - w, 0, x + w, 0, ol(c), 0.7);
    if (snow) {
      path(ctx, [[x - w * 0.45, y0 - h * 0.22], [x, y0 - h * 0.42], [x + w * 0.2, y0 - h * 0.3]]);
      ctx.fillStyle = 'rgba(255,255,255,0.8)'; ctx.fill();
    }
  }
}

/** Small flame (static) for braziers / torches. */
export function flame(ctx: Ctx, x: number, y: number, h: number, outer = '#ff7a2e', inner = '#ffd27a'): void {
  const shape = (s: number, c: string) => {
    ctx.beginPath();
    ctx.moveTo(x - h * 0.28 * s, y);
    ctx.bezierCurveTo(x - h * 0.34 * s, y - h * 0.45 * s, x - h * 0.05, y - h * 0.6 * s, x + h * 0.04, y - h * s);
    ctx.bezierCurveTo(x + h * 0.12 * s, y - h * 0.55 * s, x + h * 0.36 * s, y - h * 0.4 * s, x + h * 0.28 * s, y);
    ctx.quadraticCurveTo(x, y + h * 0.15 * s, x - h * 0.28 * s, y);
    ctx.fillStyle = c; ctx.fill();
  };
  glow(ctx, x, y - h * 0.4, h * 1.4, outer, 0.45);
  shape(1, outer);
  shape(0.62, inner);
  shape(0.3, '#fff6d8');
}

/** Small bone/skull ornament. */
export function skull(ctx: Ctx, x: number, y: number, r: number, bone: string): void {
  ctx.beginPath();
  ctx.arc(x, y - r * 0.2, r, Math.PI * 0.85, Math.PI * 2.15);
  ctx.lineTo(x + r * 0.55, y + r * 0.75);
  ctx.lineTo(x - r * 0.55, y + r * 0.75);
  ctx.closePath();
  fillGrad(ctx, shade(bone, 0.2), shade(bone, -0.25), x - r, y - r, x + r, y + r, ol(bone), 0.7);
  ctx.fillStyle = '#20141a';
  ctx.beginPath(); ctx.ellipse(x - r * 0.38, y, r * 0.26, r * 0.3, 0, 0, Math.PI * 2); ctx.fill();
  ctx.beginPath(); ctx.ellipse(x + r * 0.38, y, r * 0.26, r * 0.3, 0, 0, Math.PI * 2); ctx.fill();
}

/** Bushy ground cover strip (front edges of building plots). */
export function shrubs(ctx: Ctx, x0: number, x1: number, by: number, h: number, c: string, rng: Rng): void {
  for (let x = x0; x < x1; x += h * (0.7 + rng.next() * 0.5)) foliage(ctx, x, by - h * 0.35, h * (0.55 + rng.next() * 0.25), shade(c, rng.range(-0.1, 0.08)), rng, 4);
}
