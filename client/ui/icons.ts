// =============================================================================
// client/ui/icons.ts — procedural UI icons (owner: agent "ui-core").
//
// STABLE API. Other UI modules import these in parallel: exports are only ever ADDED, signatures never
// change.
//   resourceIcon(res, size=16)       gold coins / wood logs / ore / aether crystals / moonstone (no frame)
//   spellIcon(spell, size=32)        gold-framed glowing tile with the spell glyph (SpellDef.icon hints)
//   skillIcon(skill, size=32)        gold-framed leather tile with the skill emblem
//   artifactIcon(id, size=32)        gold-framed tile, inner tint by rarity, item shape in its color
//   statIcon(stat, size=32)          gold-framed tile: attack / defense / power / knowledge
//   miscIcon(name, size=16)          small inline glyph (no frame): movement, mana, xp, morale, luck, hp,
//                                    speed, damage, attack, defense, shots, crown, clock,
//                                    power, knowledge, hammer, castle, scroll
//   factionCrest(faction, size=32)   heraldic shield of a faction (additive helper)
//   iconEl(canvas, cls?)             fresh <canvas class="icon ..."> copy, safe to insert many times
//
// Every icon function returns a CACHED canvas: never insert it into the DOM directly (it can only live in one
// place) — wrap it with iconEl(). The backing store is size × iconPixelRatio() device pixels and its CSS size
// is `size` px, so when painting an icon into another canvas pass the size explicitly:
//   ctx.drawImage(resourceIcon('gold', 16), x, y, 16, 16)
// Light comes from the top-left; outlines are darker shades of the fill (never pure black).
// =============================================================================
import type { ArtifactId, FactionId, PrimaryStat, ResourceId, SkillId, SpellId } from '../../shared/types';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { SPELLS } from '../../shared/data/spells';
import { FACTIONS } from '../../shared/data/factions';
import { mix, rgba, shade } from '../render/paint';

export type MiscIconName =
  | 'movement' | 'mana' | 'xp' | 'morale' | 'luck' | 'hp' | 'speed' | 'damage' | 'attack' | 'defense'
  | 'shots' | 'crown' | 'clock'
  // added later (additive): frameless primary-stat glyphs and HUD markers
  | 'power' | 'knowledge' | 'hammer' | 'castle' | 'scroll';

type C = CanvasRenderingContext2D;
type Glyph = (ctx: C, px: number, color: string) => void;

const GOLD_HI = '#f3d98b';
const GOLD = '#c9a24a';
const GOLD_LO = '#6b4e1e';

// ----- canvas plumbing --------------------------------------------------------------------------------

const cache = new Map<string, HTMLCanvasElement>();

/** Device pixel ratio icons are rendered at (1..3, half steps). */
export function iconPixelRatio(): number {
  const d = typeof window !== 'undefined' ? window.devicePixelRatio || 1 : 1;
  return Math.max(1, Math.min(3, Math.round(d * 2) / 2));
}

/** Create (or fetch) a cached icon canvas. `draw` works in unit coordinates (0..1); px = device px per unit. */
function make(key: string, size: number, draw: (ctx: C, px: number) => void): HTMLCanvasElement {
  const s = Math.max(8, Math.round(Number.isFinite(size) ? size : 16));
  const dpr = iconPixelRatio();
  const k = `${key}|${s}|${dpr}`;
  const hit = cache.get(k);
  if (hit) return hit;
  const c = document.createElement('canvas');
  const px = Math.round(s * dpr);
  c.width = c.height = px;
  c.style.width = c.style.height = `${s}px`;
  c.className = 'icon';
  const ctx = c.getContext('2d');
  if (ctx) {
    ctx.scale(px, px);
    ctx.lineJoin = 'round';
    ctx.lineCap = 'round';
    try {
      draw(ctx, px);
    } catch (e) {
      console.error('[icons] draw failed', key, e);
    }
  }
  if (cache.size > 1500) cache.clear();
  cache.set(k, c);
  return c;
}

/**
 * A fresh <canvas> copy of a cached icon (same pixels, same CSS size), safe to insert any number of times.
 * The copy gets the classes `icon` and `cls` (if given) and aria-hidden.
 */
export function iconEl(canvas: HTMLCanvasElement, cls?: string): HTMLCanvasElement {
  const c = document.createElement('canvas');
  c.width = canvas.width;
  c.height = canvas.height;
  c.style.width = canvas.style.width || `${canvas.width}px`;
  c.style.height = canvas.style.height || `${canvas.height}px`;
  c.className = cls ? `icon ${cls}` : 'icon';
  c.setAttribute('aria-hidden', 'true');
  c.getContext('2d')?.drawImage(canvas, 0, 0);
  return c;
}

// ----- painting helpers (unit coordinates) -------------------------------------------------------------

/** Outline width: ~1 device px at small sizes, growing slowly with size. */
function lw(px: number, k = 1): number {
  return (Math.max(0.9, px / 26) * k) / px;
}

function rr(ctx: C, x: number, y: number, w: number, h: number, r: number): void {
  const q = Math.max(0, Math.min(r, w / 2, h / 2));
  ctx.beginPath();
  ctx.moveTo(x + q, y);
  ctx.arcTo(x + w, y, x + w, y + h, q);
  ctx.arcTo(x + w, y + h, x, y + h, q);
  ctx.arcTo(x, y + h, x, y, q);
  ctx.arcTo(x, y, x + w, y, q);
  ctx.closePath();
}

/** Fill the current path with a top-left-light diagonal gradient of `base`. */
function shadeFill(ctx: C, base: string, light = 0.42, dark = -0.38, x0 = 0.15, y0 = 0.1, x1 = 0.85, y1 = 0.9): void {
  const g = ctx.createLinearGradient(x0, y0, x1, y1);
  g.addColorStop(0, shade(base, light));
  g.addColorStop(0.5, base);
  g.addColorStop(1, shade(base, dark));
  ctx.fillStyle = g;
  ctx.fill();
}

/** Shaded fill + colored outline (darker shade of the fill). */
function solid(ctx: C, px: number, base: string, light = 0.42, dark = -0.38, k = 1): void {
  shadeFill(ctx, base, light, dark);
  ctx.strokeStyle = shade(base, -0.62);
  ctx.lineWidth = lw(px, k);
  ctx.stroke();
}

function circle(ctx: C, x: number, y: number, r: number): void {
  ctx.beginPath();
  ctx.arc(x, y, r, 0, Math.PI * 2);
}

function ellipse(ctx: C, x: number, y: number, rx: number, ry: number, rot = 0): void {
  ctx.beginPath();
  ctx.ellipse(x, y, rx, ry, rot, 0, Math.PI * 2);
}

function poly(ctx: C, pts: number[]): void {
  ctx.beginPath();
  ctx.moveTo(pts[0], pts[1]);
  for (let i = 2; i < pts.length; i += 2) ctx.lineTo(pts[i], pts[i + 1]);
  ctx.closePath();
}

function starPath(ctx: C, cx: number, cy: number, n: number, ro: number, ri: number, rot = -Math.PI / 2): void {
  ctx.beginPath();
  for (let i = 0; i < n * 2; i++) {
    const r = i % 2 ? ri : ro;
    const a = rot + (i * Math.PI) / n;
    const x = cx + Math.cos(a) * r;
    const y = cy + Math.sin(a) * r;
    if (i) ctx.lineTo(x, y);
    else ctx.moveTo(x, y);
  }
  ctx.closePath();
}

/** Tiny white 4-point sparkle. */
function sparkle(ctx: C, x: number, y: number, r: number, alpha = 0.95): void {
  ctx.save();
  ctx.fillStyle = `rgba(255,255,240,${alpha})`;
  starPath(ctx, x, y, 4, r, r * 0.28, 0);
  ctx.fill();
  ctx.restore();
}

/** Soft specular highlight ellipse. */
function gloss(ctx: C, x: number, y: number, rx: number, ry: number, alpha = 0.55, rot = -0.5): void {
  const g = ctx.createRadialGradient(x, y, 0, x, y, Math.max(rx, ry));
  g.addColorStop(0, `rgba(255,255,255,${alpha})`);
  g.addColorStop(1, 'rgba(255,255,255,0)');
  ctx.fillStyle = g;
  ellipse(ctx, x, y, rx, ry, rot);
  ctx.fill();
}

/** Run `fn` with the unit box mapped to a sub-square (x, y, s) — glyph px scales with it. */
function inBox(ctx: C, px: number, x: number, y: number, s: number, fn: (ctx: C, px: number) => void): void {
  ctx.save();
  ctx.translate(x, y);
  ctx.scale(s, s);
  fn(ctx, px * s);
  ctx.restore();
}

/** Rotate the unit box around its center, scaling by k. */
function spin(ctx: C, angle: number, k: number, fn: () => void): void {
  ctx.save();
  ctx.translate(0.5, 0.5);
  ctx.rotate(angle);
  ctx.scale(k, k);
  ctx.translate(-0.5, -0.5);
  fn();
  ctx.restore();
}

/** Glow behind the next fills (shadowBlur is in device pixels). */
function withGlow(ctx: C, px: number, color: string, blur: number, fn: () => void): void {
  ctx.save();
  ctx.shadowColor = color;
  ctx.shadowBlur = Math.max(1, px * blur);
  fn();
  ctx.restore();
}

/**
 * Gold-beveled rounded frame filling the unit box. `bg` paints the inner area (clipped).
 * Returns the inner square [x, y, s] in unit coordinates.
 */
function frame(ctx: C, px: number, bg: (ctx: C, x: number, y: number, s: number) => void, trim: string = GOLD): [number, number, number] {
  const u = 1 / px;
  const band = Math.max(1, Math.round(px * 0.075)) * u;
  const r = Math.max(2 * u, 0.13);
  rr(ctx, 0, 0, 1, 1, r);
  ctx.fillStyle = '#1b1108';
  ctx.fill();
  const g = ctx.createLinearGradient(0, 0, 1, 1);
  g.addColorStop(0, mix(trim, GOLD_HI, 0.75));
  g.addColorStop(0.45, trim);
  g.addColorStop(1, mix(trim, GOLD_LO, 0.8));
  rr(ctx, u, u, 1 - 2 * u, 1 - 2 * u, r - u);
  ctx.fillStyle = g;
  ctx.fill();
  const o = u + band;
  rr(ctx, o, o, 1 - 2 * o, 1 - 2 * o, Math.max(u, r - o));
  ctx.fillStyle = '#21150a';
  ctx.fill();
  const i = o + (px >= 22 ? u : 0);
  const s = 1 - 2 * i;
  ctx.save();
  rr(ctx, i, i, s, s, Math.max(u, r - i));
  ctx.clip();
  bg(ctx, i, i, s);
  // inner vignette for depth
  const v = ctx.createRadialGradient(0.42, 0.38, s * 0.2, 0.5, 0.5, s * 0.75);
  v.addColorStop(0, 'rgba(0,0,0,0)');
  v.addColorStop(1, 'rgba(0,0,0,0.45)');
  ctx.fillStyle = v;
  ctx.fillRect(i, i, s, s);
  ctx.restore();
  // bright bevel on the top-left of the gold band
  if (px >= 20) {
    ctx.save();
    ctx.strokeStyle = 'rgba(255,246,210,0.55)';
    ctx.lineWidth = u;
    ctx.beginPath();
    ctx.moveTo(1.5 * u, 1 - r);
    ctx.lineTo(1.5 * u, r);
    ctx.arcTo(1.5 * u, 1.5 * u, r, 1.5 * u, r - u);
    ctx.lineTo(1 - r, 1.5 * u);
    ctx.stroke();
    ctx.restore();
  }
  return [i, i, s];
}

/** Radial "magic tile" background in `color`. */
function glowBg(color: string) {
  return (ctx: C, x: number, y: number, s: number) => {
    const g = ctx.createRadialGradient(x + s * 0.45, y + s * 0.4, 0, x + s * 0.5, y + s * 0.5, s * 0.78);
    g.addColorStop(0, mix(color, '#ffffff', 0.08));
    g.addColorStop(0.35, shade(color, -0.35));
    g.addColorStop(1, shade(color, -0.82));
    ctx.fillStyle = g;
    ctx.fillRect(x, y, s, s);
  };
}

/** Dark tooled-leather background with a faint warm center. */
function leatherBg(tint = '#4a3220') {
  return (ctx: C, x: number, y: number, s: number) => {
    const g = ctx.createRadialGradient(x + s * 0.45, y + s * 0.38, 0, x + s * 0.5, y + s * 0.5, s * 0.8);
    g.addColorStop(0, shade(tint, 0.18));
    g.addColorStop(1, shade(tint, -0.6));
    ctx.fillStyle = g;
    ctx.fillRect(x, y, s, s);
    // tooled inner border
    ctx.strokeStyle = 'rgba(201,162,74,0.28)';
    ctx.lineWidth = s * 0.03;
    rr(ctx, x + s * 0.08, y + s * 0.08, s * 0.84, s * 0.84, s * 0.08);
    ctx.stroke();
  };
}

// ----- glyph library (unit box, centered at 0.5, 0.5) ----------------------------------------------------

const swordV: Glyph = (ctx, px, blade = '#dfe6ee') => {
  // blade
  poly(ctx, [0.5, 0.04, 0.565, 0.15, 0.565, 0.64, 0.435, 0.64, 0.435, 0.15]);
  const g = ctx.createLinearGradient(0.43, 0, 0.57, 0);
  g.addColorStop(0, shade(blade, 0.5));
  g.addColorStop(0.5, blade);
  g.addColorStop(0.51, shade(blade, -0.25));
  g.addColorStop(1, shade(blade, -0.45));
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = shade(blade, -0.65);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  // crossguard
  rr(ctx, 0.28, 0.62, 0.44, 0.075, 0.03);
  solid(ctx, px, '#d9b44a', 0.45, -0.4);
  // grip
  rr(ctx, 0.462, 0.69, 0.076, 0.17, 0.02);
  solid(ctx, px, '#6b4426', 0.25, -0.35);
  // pommel
  circle(ctx, 0.5, 0.9, 0.055);
  solid(ctx, px, '#d9b44a', 0.5, -0.4);
};

const sword: Glyph = (ctx, px, c) => spin(ctx, Math.PI / 4, 1.22, () => swordV(ctx, px * 1.22, c || '#dfe6ee'));

const crossedSwords: Glyph = (ctx, px, c) => {
  spin(ctx, Math.PI / 4, 1.12, () => swordV(ctx, px * 1.12, c || '#dfe6ee'));
  spin(ctx, -Math.PI / 4, 1.12, () => swordV(ctx, px * 1.12, c || '#dfe6ee'));
};

function shieldPath(ctx: C): void {
  ctx.beginPath();
  ctx.moveTo(0.18, 0.17);
  ctx.quadraticCurveTo(0.5, 0.06, 0.82, 0.17);
  ctx.lineTo(0.82, 0.46);
  ctx.bezierCurveTo(0.82, 0.7, 0.64, 0.85, 0.5, 0.94);
  ctx.bezierCurveTo(0.36, 0.85, 0.18, 0.7, 0.18, 0.46);
  ctx.closePath();
}

const shield: Glyph = (ctx, px, c = '#2e5fa8') => {
  shieldPath(ctx);
  shadeFill(ctx, c, 0.35, -0.45);
  ctx.save();
  shieldPath(ctx);
  ctx.clip();
  ctx.fillStyle = rgba(shade(c, 0.6), 0.75);
  ctx.fillRect(0.455, 0.1, 0.09, 0.9);
  ctx.fillRect(0.1, 0.36, 0.8, 0.085);
  gloss(ctx, 0.34, 0.28, 0.16, 0.1, 0.35);
  ctx.restore();
  shieldPath(ctx);
  ctx.strokeStyle = '#d9b44a';
  ctx.lineWidth = lw(px, 2.4);
  ctx.stroke();
  ctx.strokeStyle = shade('#d9b44a', -0.65);
  ctx.lineWidth = lw(px, 0.9);
  ctx.stroke();
};

const bolt: Glyph = (ctx, px, c = '#ffe36b') => {
  withGlow(ctx, px, c, 0.12, () => {
    poly(ctx, [0.6, 0.05, 0.25, 0.55, 0.46, 0.55, 0.36, 0.95, 0.77, 0.4, 0.55, 0.4, 0.7, 0.05]);
    const g = ctx.createLinearGradient(0.3, 0.05, 0.7, 0.95);
    g.addColorStop(0, '#fffbe6');
    g.addColorStop(0.45, mix(c, '#ffffff', 0.35));
    g.addColorStop(1, shade(c, -0.15));
    ctx.fillStyle = g;
    ctx.fill();
  });
  poly(ctx, [0.6, 0.05, 0.25, 0.55, 0.46, 0.55, 0.36, 0.95, 0.77, 0.4, 0.55, 0.4, 0.7, 0.05]);
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
};

function flamePath(ctx: C, k = 1, dy = 0): void {
  const P = (x: number, y: number): [number, number] => [0.5 + (x - 0.5) * k, 0.94 + (y - 0.94) * k + dy];
  ctx.beginPath();
  ctx.moveTo(...P(0.5, 0.05));
  ctx.bezierCurveTo(...P(0.64, 0.26), ...P(0.86, 0.4), ...P(0.81, 0.64));
  ctx.bezierCurveTo(...P(0.78, 0.84), ...P(0.63, 0.94), ...P(0.5, 0.94));
  ctx.bezierCurveTo(...P(0.33, 0.94), ...P(0.19, 0.82), ...P(0.2, 0.62));
  ctx.bezierCurveTo(...P(0.21, 0.47), ...P(0.33, 0.38), ...P(0.37, 0.22));
  ctx.bezierCurveTo(...P(0.44, 0.31), ...P(0.46, 0.37), ...P(0.47, 0.43));
  ctx.bezierCurveTo(...P(0.53, 0.31), ...P(0.53, 0.19), ...P(0.5, 0.05));
  ctx.closePath();
}

const flame: Glyph = (ctx, px, c = '#ff7a2e') => {
  withGlow(ctx, px, c, 0.12, () => {
    flamePath(ctx);
    const g = ctx.createRadialGradient(0.5, 0.78, 0.02, 0.5, 0.62, 0.48);
    g.addColorStop(0, '#fff1a8');
    g.addColorStop(0.35, mix(c, '#ffd36b', 0.5));
    g.addColorStop(1, shade(c, -0.3));
    ctx.fillStyle = g;
    ctx.fill();
  });
  flamePath(ctx);
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  flamePath(ctx, 0.48, -0.02);
  ctx.fillStyle = 'rgba(255,250,215,0.9)';
  ctx.fill();
};

const wing: Glyph = (ctx, px, c = '#eef6ff') => {
  const feathers = 5;
  for (let i = 0; i < feathers; i++) {
    const a = -0.95 + i * 0.36;
    const len = 0.44 - i * 0.05;
    const cx = 0.3 + Math.sin(a + 0.6) * len * 0.62;
    const cy = 0.74 - Math.cos(a + 0.6) * len * 0.62;
    ellipse(ctx, cx, cy, 0.075, len * 0.55, a + 0.6);
    solid(ctx, px, i % 2 ? shade(c, -0.08) : c, 0.3, -0.35);
  }
  ellipse(ctx, 0.33, 0.62, 0.2, 0.12, -0.6);
  solid(ctx, px, shade(c, -0.04), 0.35, -0.3);
};

const eye: Glyph = (ctx, px, c = '#b48cff') => {
  ctx.strokeStyle = mix(c, '#ffffff', 0.4);
  ctx.lineWidth = lw(px, 1.3);
  for (const [x1, y1, x2, y2] of [[0.5, 0.18, 0.5, 0.07], [0.3, 0.24, 0.24, 0.14], [0.7, 0.24, 0.76, 0.14]]) {
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    ctx.stroke();
  }
  ctx.beginPath();
  ctx.moveTo(0.07, 0.55);
  ctx.quadraticCurveTo(0.5, 0.14, 0.93, 0.55);
  ctx.quadraticCurveTo(0.5, 0.94, 0.07, 0.55);
  ctx.closePath();
  solid(ctx, px, '#f2ecdc', 0.2, -0.25);
  const g = ctx.createRadialGradient(0.46, 0.5, 0.02, 0.5, 0.55, 0.2);
  g.addColorStop(0, mix(c, '#ffffff', 0.5));
  g.addColorStop(1, shade(c, -0.45));
  circle(ctx, 0.5, 0.55, 0.18);
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  circle(ctx, 0.5, 0.55, 0.075);
  ctx.fillStyle = '#1d1424';
  ctx.fill();
  circle(ctx, 0.45, 0.49, 0.035);
  ctx.fillStyle = '#ffffff';
  ctx.fill();
};

const ice: Glyph = (ctx, px, c = '#8fe3ff') => {
  const shard = (pts: number[], tone: number) => {
    poly(ctx, pts);
    const g = ctx.createLinearGradient(pts[0], pts[1], pts[pts.length - 2], pts[pts.length - 1]);
    g.addColorStop(0, '#ffffff');
    g.addColorStop(0.5, mix(c, '#ffffff', 0.35 + tone));
    g.addColorStop(1, shade(c, -0.25));
    ctx.fillStyle = g;
    ctx.fill();
    ctx.strokeStyle = shade(c, -0.6);
    ctx.lineWidth = lw(px);
    ctx.stroke();
  };
  withGlow(ctx, px, c, 0.08, () => {
    shard([0.2, 0.3, 0.34, 0.42, 0.4, 0.8, 0.31, 0.82, 0.17, 0.5], -0.1);
    shard([0.8, 0.3, 0.83, 0.5, 0.69, 0.82, 0.6, 0.8, 0.66, 0.42], -0.1);
    shard([0.5, 0.04, 0.63, 0.3, 0.59, 0.86, 0.5, 0.96, 0.41, 0.86, 0.37, 0.3], 0.1);
  });
  ctx.strokeStyle = 'rgba(255,255,255,0.8)';
  ctx.lineWidth = lw(px, 0.9);
  ctx.beginPath();
  ctx.moveTo(0.5, 0.1);
  ctx.lineTo(0.5, 0.88);
  ctx.stroke();
};

const chain: Glyph = (ctx, px, c = '#9fd0ff') => {
  const path = () => {
    ctx.beginPath();
    ctx.moveTo(0.12, 0.14);
    ctx.lineTo(0.42, 0.4);
    ctx.lineTo(0.31, 0.5);
    ctx.lineTo(0.66, 0.7);
    ctx.lineTo(0.55, 0.77);
    ctx.lineTo(0.88, 0.92);
    ctx.moveTo(0.42, 0.4);
    ctx.lineTo(0.72, 0.3);
    ctx.lineTo(0.64, 0.2);
    ctx.lineTo(0.9, 0.1);
  };
  withGlow(ctx, px, c, 0.14, () => {
    path();
    ctx.strokeStyle = c;
    ctx.lineWidth = lw(px, 3.6);
    ctx.stroke();
  });
  path();
  ctx.strokeStyle = '#ffffff';
  ctx.lineWidth = lw(px, 1.5);
  ctx.stroke();
  for (const [x, y] of [[0.42, 0.4], [0.66, 0.7], [0.72, 0.3]]) {
    circle(ctx, x, y, 0.05);
    ctx.fillStyle = '#ffffff';
    ctx.fill();
  }
};

const star: Glyph = (ctx, px, c = '#ffd84d') => {
  starPath(ctx, 0.5, 0.54, 5, 0.44, 0.19);
  withGlow(ctx, px, rgba(c, 0.8), 0.06, () => shadeFill(ctx, c, 0.55, -0.35));
  starPath(ctx, 0.5, 0.54, 5, 0.44, 0.19);
  ctx.strokeStyle = shade(c, -0.62);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  gloss(ctx, 0.42, 0.42, 0.1, 0.07, 0.6);
};

const fallingStar: Glyph = (ctx, px, c = '#ffb347') => {
  for (const [ox, oy, w] of [[0, 0, 2.6], [-0.12, 0.1, 1.6], [0.1, -0.12, 1.6]]) {
    const g = ctx.createLinearGradient(0.42 + ox, 0.6 + oy, 0.92 + ox, 0.1 + oy);
    g.addColorStop(0, rgba(mix(c, '#ffffff', 0.4), 0.95));
    g.addColorStop(1, rgba(c, 0));
    ctx.strokeStyle = g;
    ctx.lineWidth = lw(px, w);
    ctx.beginPath();
    ctx.moveTo(0.42 + ox, 0.6 + oy);
    ctx.lineTo(0.92 + ox, 0.1 + oy);
    ctx.stroke();
  }
  starPath(ctx, 0.36, 0.66, 5, 0.27, 0.12, -Math.PI / 2 + 0.3);
  withGlow(ctx, px, c, 0.12, () => shadeFill(ctx, mix(c, '#fff2b0', 0.4), 0.5, -0.3));
  starPath(ctx, 0.36, 0.66, 5, 0.27, 0.12, -Math.PI / 2 + 0.3);
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
};

function heartPath(ctx: C): void {
  ctx.beginPath();
  ctx.moveTo(0.5, 0.9);
  ctx.bezierCurveTo(0.12, 0.64, 0.05, 0.42, 0.16, 0.25);
  ctx.bezierCurveTo(0.28, 0.08, 0.46, 0.13, 0.5, 0.3);
  ctx.bezierCurveTo(0.54, 0.13, 0.72, 0.08, 0.84, 0.25);
  ctx.bezierCurveTo(0.95, 0.42, 0.88, 0.64, 0.5, 0.9);
  ctx.closePath();
}

const heart: Glyph = (ctx, px, c = '#d8343a') => {
  heartPath(ctx);
  solid(ctx, px, c, 0.4, -0.4);
  gloss(ctx, 0.32, 0.31, 0.11, 0.07, 0.65, -0.7);
};

const swirl: Glyph = (ctx, px, c = '#7a8f3a') => {
  const path = () => {
    ctx.beginPath();
    const turns = 3.1 * Math.PI;
    for (let i = 0; i <= 60; i++) {
      const t = (i / 60) * turns;
      const r = 0.035 + (0.39 * t) / turns;
      const x = 0.5 + Math.cos(t + 1.2) * r;
      const y = 0.52 + Math.sin(t + 1.2) * r * 0.92;
      if (i) ctx.lineTo(x, y);
      else ctx.moveTo(x, y);
    }
  };
  path();
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px, 4.2);
  ctx.stroke();
  path();
  ctx.strokeStyle = mix(c, '#e6ffb0', 0.35);
  ctx.lineWidth = lw(px, 2.4);
  ctx.stroke();
};

function skullAt(ctx: C, px: number, c: string): void {
  ctx.beginPath();
  ctx.arc(0.5, 0.42, 0.31, Math.PI * 0.8, Math.PI * 2.2);
  ctx.lineTo(0.69, 0.74);
  ctx.lineTo(0.63, 0.88);
  ctx.lineTo(0.37, 0.88);
  ctx.lineTo(0.31, 0.74);
  ctx.closePath();
  solid(ctx, px, c, 0.3, -0.4);
  ctx.fillStyle = '#2a1d2c';
  ellipse(ctx, 0.385, 0.48, 0.08, 0.085);
  ctx.fill();
  ellipse(ctx, 0.615, 0.48, 0.08, 0.085);
  ctx.fill();
  poly(ctx, [0.5, 0.58, 0.46, 0.66, 0.54, 0.66]);
  ctx.fill();
  ctx.strokeStyle = shade(c, -0.55);
  ctx.lineWidth = lw(px, 0.9);
  ctx.beginPath();
  for (const x of [0.44, 0.5, 0.56]) {
    ctx.moveTo(x, 0.76);
    ctx.lineTo(x, 0.87);
  }
  ctx.stroke();
}

const skull: Glyph = (ctx, px, c = '#e8e0cc') => skullAt(ctx, px, c === '#8a5ab0' ? '#e8e0cc' : c);

const gate: Glyph = (ctx, px, c = '#5fd3ff') => {
  ctx.beginPath();
  ctx.moveTo(0.16, 0.94);
  ctx.lineTo(0.16, 0.46);
  ctx.arc(0.5, 0.46, 0.34, Math.PI, Math.PI * 2);
  ctx.lineTo(0.84, 0.94);
  ctx.closePath();
  ctx.moveTo(0.3, 0.94);
  ctx.lineTo(0.7, 0.94);
  ctx.lineTo(0.7, 0.48);
  ctx.arc(0.5, 0.48, 0.2, 0, Math.PI, true);
  ctx.closePath();
  shadeFill(ctx, '#9a9184', 0.35, -0.45);
  ctx.strokeStyle = '#4a443c';
  ctx.lineWidth = lw(px);
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(0.3, 0.94);
  ctx.lineTo(0.3, 0.48);
  ctx.arc(0.5, 0.48, 0.2, Math.PI, Math.PI * 2);
  ctx.lineTo(0.7, 0.94);
  ctx.closePath();
  const g = ctx.createRadialGradient(0.5, 0.6, 0.02, 0.5, 0.62, 0.32);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.4, mix(c, '#ffffff', 0.3));
  g.addColorStop(1, shade(c, -0.4));
  withGlow(ctx, px, c, 0.1, () => {
    ctx.fillStyle = g;
    ctx.fill();
  });
  ctx.strokeStyle = 'rgba(255,255,255,0.7)';
  ctx.lineWidth = lw(px, 0.9);
  ctx.beginPath();
  ctx.arc(0.5, 0.64, 0.1, 0.2, Math.PI * 1.6);
  ctx.stroke();
};

const boot: Glyph = (ctx, px, c = '#8a5a32') => {
  ctx.beginPath();
  ctx.moveTo(0.3, 0.1);
  ctx.lineTo(0.6, 0.1);
  ctx.lineTo(0.6, 0.55);
  ctx.bezierCurveTo(0.7, 0.6, 0.88, 0.64, 0.9, 0.78);
  ctx.lineTo(0.9, 0.86);
  ctx.lineTo(0.2, 0.86);
  ctx.lineTo(0.22, 0.66);
  ctx.bezierCurveTo(0.26, 0.5, 0.3, 0.3, 0.3, 0.1);
  ctx.closePath();
  solid(ctx, px, c, 0.35, -0.4);
  rr(ctx, 0.27, 0.08, 0.36, 0.11, 0.03);
  solid(ctx, px, shade(c, 0.25), 0.3, -0.3);
  rr(ctx, 0.18, 0.84, 0.74, 0.08, 0.03);
  solid(ctx, px, '#3a2414', 0.2, -0.2);
  ctx.strokeStyle = rgba(shade(c, 0.5), 0.8);
  ctx.lineWidth = lw(px, 0.9);
  ctx.beginPath();
  ctx.moveTo(0.06, 0.4);
  ctx.lineTo(0.18, 0.4);
  ctx.moveTo(0.04, 0.55);
  ctx.lineTo(0.16, 0.55);
  ctx.stroke();
};

const compass: Glyph = (ctx, px) => {
  circle(ctx, 0.5, 0.5, 0.42);
  solid(ctx, px, '#c9a24a', 0.5, -0.4);
  circle(ctx, 0.5, 0.5, 0.34);
  shadeFill(ctx, '#e8d8b0', 0.2, -0.2);
  starPath(ctx, 0.5, 0.5, 4, 0.31, 0.07, -Math.PI / 2);
  shadeFill(ctx, '#4a3a2a', 0.3, -0.3);
  poly(ctx, [0.5, 0.18, 0.56, 0.5, 0.44, 0.5]);
  ctx.fillStyle = '#c0392b';
  ctx.fill();
  starPath(ctx, 0.5, 0.5, 4, 0.2, 0.05, -Math.PI / 4);
  ctx.fillStyle = 'rgba(74,58,42,0.6)';
  ctx.fill();
  circle(ctx, 0.5, 0.5, 0.04);
  ctx.fillStyle = '#c9a24a';
  ctx.fill();
};

const spyglass: Glyph = (ctx, px) => {
  spin(ctx, -0.62, 1.08, () => {
    const seg = (x: number, w: number, hh: number, col: string) => {
      rr(ctx, x, 0.5 - hh / 2, w, hh, 0.02);
      solid(ctx, px, col, 0.35, -0.45);
    };
    seg(0.1, 0.32, 0.22, '#7a4a2a');
    seg(0.4, 0.26, 0.17, '#9a6a3a');
    seg(0.64, 0.24, 0.12, '#7a4a2a');
    for (const [x, hh] of [[0.1, 0.24], [0.39, 0.2], [0.63, 0.15], [0.86, 0.13]]) {
      rr(ctx, x, 0.5 - hh / 2, 0.04, hh, 0.01);
      solid(ctx, px, '#d9b44a', 0.5, -0.4);
    }
    ellipse(ctx, 0.1, 0.5, 0.035, 0.1);
    ctx.fillStyle = '#bfe6ff';
    ctx.fill();
  });
};

const bow: Glyph = (ctx, px) => {
  ctx.strokeStyle = '#efe6cf';
  ctx.lineWidth = lw(px, 0.9);
  ctx.beginPath();
  ctx.moveTo(0.3, 0.1);
  ctx.lineTo(0.3, 0.9);
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(0.3, 0.1);
  ctx.bezierCurveTo(0.62, 0.14, 0.82, 0.32, 0.8, 0.5);
  ctx.bezierCurveTo(0.82, 0.68, 0.62, 0.86, 0.3, 0.9);
  ctx.strokeStyle = '#4a2c14';
  ctx.lineWidth = lw(px, 3.6);
  ctx.stroke();
  ctx.strokeStyle = '#a8743c';
  ctx.lineWidth = lw(px, 2);
  ctx.stroke();
  // arrow
  ctx.strokeStyle = '#d8c39a';
  ctx.lineWidth = lw(px, 1.4);
  ctx.beginPath();
  ctx.moveTo(0.12, 0.5);
  ctx.lineTo(0.82, 0.5);
  ctx.stroke();
  poly(ctx, [0.94, 0.5, 0.8, 0.43, 0.83, 0.5, 0.8, 0.57]);
  solid(ctx, px, '#c3ccd6', 0.4, -0.4);
  poly(ctx, [0.1, 0.5, 0.18, 0.42, 0.24, 0.42, 0.18, 0.5, 0.24, 0.58, 0.18, 0.58]);
  solid(ctx, px, '#c0392b', 0.3, -0.3);
};

const banner: Glyph = (ctx, px, c = '#c0392b') => {
  rr(ctx, 0.2, 0.08, 0.06, 0.86, 0.02);
  solid(ctx, px, '#6b4426', 0.3, -0.35);
  circle(ctx, 0.23, 0.08, 0.055);
  solid(ctx, px, '#d9b44a', 0.5, -0.4);
  ctx.beginPath();
  ctx.moveTo(0.26, 0.14);
  ctx.bezierCurveTo(0.45, 0.08, 0.62, 0.2, 0.88, 0.14);
  ctx.lineTo(0.76, 0.34);
  ctx.lineTo(0.88, 0.56);
  ctx.bezierCurveTo(0.62, 0.62, 0.45, 0.5, 0.26, 0.56);
  ctx.closePath();
  solid(ctx, px, c, 0.35, -0.4);
  starPath(ctx, 0.48, 0.35, 5, 0.1, 0.045);
  ctx.fillStyle = '#f3d98b';
  ctx.fill();
};

function leafPath(ctx: C): void {
  // one heart-shaped clover leaf pointing to the center (0.5, 0.5), lobes up
  ctx.beginPath();
  ctx.moveTo(0.5, 0.48);
  ctx.bezierCurveTo(0.3, 0.38, 0.22, 0.2, 0.34, 0.12);
  ctx.bezierCurveTo(0.43, 0.07, 0.49, 0.13, 0.5, 0.2);
  ctx.bezierCurveTo(0.51, 0.13, 0.57, 0.07, 0.66, 0.12);
  ctx.bezierCurveTo(0.78, 0.2, 0.7, 0.38, 0.5, 0.48);
  ctx.closePath();
}

const clover: Glyph = (ctx, px, c = '#3fae4f') => {
  ctx.strokeStyle = shade(c, -0.35);
  ctx.lineWidth = lw(px, 2.2);
  ctx.beginPath();
  ctx.moveTo(0.52, 0.52);
  ctx.quadraticCurveTo(0.62, 0.78, 0.76, 0.94);
  ctx.stroke();
  for (let i = 0; i < 4; i++) {
    spin(ctx, (i * Math.PI) / 2 + Math.PI / 4, 1, () => {
      leafPath(ctx);
      solid(ctx, px, c, 0.4, -0.35);
    });
  }
  circle(ctx, 0.5, 0.5, 0.04);
  ctx.fillStyle = shade(c, 0.45);
  ctx.fill();
};

const book: Glyph = (ctx, px, c = '#7a2e2e') => {
  poly(ctx, [0.05, 0.26, 0.5, 0.34, 0.95, 0.26, 0.95, 0.82, 0.5, 0.9, 0.05, 0.82]);
  solid(ctx, px, c, 0.3, -0.4);
  const page = (pts: number[], flip: boolean) => {
    poly(ctx, pts);
    const g = ctx.createLinearGradient(flip ? 0.9 : 0.1, 0, 0.5, 0);
    g.addColorStop(0, '#f3e6c4');
    g.addColorStop(1, '#c9b48a');
    ctx.fillStyle = g;
    ctx.fill();
    ctx.strokeStyle = '#8a7350';
    ctx.lineWidth = lw(px, 0.8);
    ctx.stroke();
  };
  page([0.1, 0.22, 0.5, 0.3, 0.5, 0.84, 0.1, 0.76], false);
  page([0.5, 0.3, 0.9, 0.22, 0.9, 0.76, 0.5, 0.84], true);
  if (px >= 18) {
    ctx.strokeStyle = 'rgba(90,70,45,0.55)';
    ctx.lineWidth = lw(px, 0.7);
    ctx.beginPath();
    for (let i = 0; i < 4; i++) {
      const y = 0.38 + i * 0.1;
      ctx.moveTo(0.16, y - 0.02);
      ctx.lineTo(0.44, y + 0.03);
      ctx.moveTo(0.56, y + 0.03);
      ctx.lineTo(0.84, y - 0.02);
    }
    ctx.stroke();
  }
};

const owl: Glyph = (ctx, px) => {
  const body = '#8a6440';
  poly(ctx, [0.24, 0.3, 0.3, 0.1, 0.4, 0.24]);
  solid(ctx, px, shade(body, -0.1));
  poly(ctx, [0.76, 0.3, 0.7, 0.1, 0.6, 0.24]);
  solid(ctx, px, shade(body, -0.1));
  ellipse(ctx, 0.5, 0.56, 0.3, 0.36);
  solid(ctx, px, body, 0.35, -0.45);
  ellipse(ctx, 0.5, 0.68, 0.17, 0.2);
  shadeFill(ctx, '#d9c29a', 0.2, -0.2);
  for (const x of [0.37, 0.63]) {
    circle(ctx, x, 0.42, 0.115);
    solid(ctx, px, '#f1e4c2', 0.2, -0.2);
    circle(ctx, x, 0.42, 0.075);
    ctx.fillStyle = '#e8b33a';
    ctx.fill();
    circle(ctx, x, 0.42, 0.04);
    ctx.fillStyle = '#1e140c';
    ctx.fill();
  }
  poly(ctx, [0.5, 0.5, 0.46, 0.56, 0.5, 0.62, 0.54, 0.56]);
  solid(ctx, px, '#d9a33a', 0.3, -0.3);
};

const wand: Glyph = (ctx, px, c = '#ffd36b') => {
  ctx.strokeStyle = '#2e1a0c';
  ctx.lineWidth = lw(px, 4.2);
  ctx.beginPath();
  ctx.moveTo(0.16, 0.88);
  ctx.lineTo(0.6, 0.44);
  ctx.stroke();
  ctx.strokeStyle = '#7a4a2a';
  ctx.lineWidth = lw(px, 2.4);
  ctx.stroke();
  starPath(ctx, 0.68, 0.34, 5, 0.22, 0.09, -Math.PI / 2 + 0.2);
  withGlow(ctx, px, c, 0.14, () => shadeFill(ctx, mix(c, '#ffffff', 0.25), 0.5, -0.3));
  starPath(ctx, 0.68, 0.34, 5, 0.22, 0.09, -Math.PI / 2 + 0.2);
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  sparkle(ctx, 0.32, 0.3, 0.07);
  sparkle(ctx, 0.86, 0.66, 0.06);
  sparkle(ctx, 0.5, 0.12, 0.05);
};

const crystalBall: Glyph = (ctx, px, c = '#9f7fff') => {
  poly(ctx, [0.3, 0.8, 0.7, 0.8, 0.78, 0.93, 0.22, 0.93]);
  solid(ctx, px, '#c9a24a', 0.45, -0.4);
  circle(ctx, 0.5, 0.47, 0.33);
  const g = ctx.createRadialGradient(0.4, 0.36, 0.02, 0.5, 0.47, 0.34);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.3, mix(c, '#ffffff', 0.45));
  g.addColorStop(1, shade(c, -0.55));
  withGlow(ctx, px, c, 0.1, () => {
    ctx.fillStyle = g;
    ctx.fill();
  });
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,255,255,0.75)';
  ctx.lineWidth = lw(px, 1.2);
  ctx.beginPath();
  ctx.arc(0.52, 0.5, 0.14, 0.4, Math.PI * 1.5);
  ctx.stroke();
  gloss(ctx, 0.38, 0.33, 0.09, 0.05, 0.85, -0.7);
};

const purse: Glyph = (ctx, px) => {
  const leather = '#8a5a32';
  ctx.beginPath();
  ctx.moveTo(0.38, 0.3);
  ctx.bezierCurveTo(0.14, 0.42, 0.12, 0.9, 0.46, 0.9);
  ctx.lineTo(0.58, 0.9);
  ctx.bezierCurveTo(0.9, 0.9, 0.86, 0.42, 0.62, 0.3);
  ctx.closePath();
  solid(ctx, px, leather, 0.35, -0.45);
  poly(ctx, [0.36, 0.14, 0.64, 0.14, 0.6, 0.3, 0.4, 0.3]);
  solid(ctx, px, shade(leather, 0.1));
  rr(ctx, 0.34, 0.27, 0.32, 0.06, 0.03);
  solid(ctx, px, '#d9b44a', 0.45, -0.4);
  circle(ctx, 0.5, 0.62, 0.12);
  solid(ctx, px, '#e8c547', 0.5, -0.35);
  ctx.fillStyle = shade('#e8c547', -0.45);
  ctx.font = `bold ${0.16}px Georgia, serif`;
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillText('$', 0.5, 0.63);
};

const soul: Glyph = (ctx, px) => {
  ctx.save();
  ctx.lineCap = 'round';
  for (const [x, ph] of [[0.3, 0], [0.5, 1], [0.7, 2]]) {
    ctx.strokeStyle = 'rgba(140,255,200,0.75)';
    ctx.lineWidth = lw(px, 1.6);
    ctx.shadowColor = '#7dffc4';
    ctx.shadowBlur = px * 0.06;
    ctx.beginPath();
    ctx.moveTo(x, 0.42);
    ctx.bezierCurveTo(x - 0.08, 0.3 - ph * 0.02, x + 0.08, 0.2, x - 0.02 + ph * 0.02, 0.06);
    ctx.stroke();
  }
  ctx.restore();
  inBox(ctx, px, 0.16, 0.26, 0.68, (c2, p2) => skullAt(c2, p2, '#e8e0cc'));
};

const horseshoe: Glyph = (ctx, px, c = '#b9c2cc') => {
  const a0 = -Math.PI * 0.22;
  const a1 = Math.PI * 1.22;
  ctx.beginPath();
  ctx.arc(0.5, 0.46, 0.4, a0, a1);
  ctx.arc(0.5, 0.46, 0.22, a1, a0, true);
  ctx.closePath();
  solid(ctx, px, c, 0.45, -0.4);
  ctx.fillStyle = shade(c, -0.6);
  for (let i = 0; i < 6; i++) {
    const a = a0 + 0.3 + (i / 5) * (a1 - a0 - 0.6);
    circle(ctx, 0.5 + Math.cos(a) * 0.31, 0.46 + Math.sin(a) * 0.31, 0.028);
    ctx.fill();
  }
};

function dropPath(ctx: C): void {
  ctx.beginPath();
  ctx.moveTo(0.5, 0.05);
  ctx.bezierCurveTo(0.62, 0.27, 0.81, 0.43, 0.81, 0.62);
  ctx.bezierCurveTo(0.81, 0.81, 0.67, 0.94, 0.5, 0.94);
  ctx.bezierCurveTo(0.33, 0.94, 0.19, 0.81, 0.19, 0.62);
  ctx.bezierCurveTo(0.19, 0.43, 0.38, 0.27, 0.5, 0.05);
  ctx.closePath();
}

const droplet: Glyph = (ctx, px, c = '#3f8cff') => {
  dropPath(ctx);
  const g = ctx.createRadialGradient(0.4, 0.55, 0.02, 0.5, 0.62, 0.42);
  g.addColorStop(0, mix(c, '#ffffff', 0.65));
  g.addColorStop(0.5, c);
  g.addColorStop(1, shade(c, -0.45));
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = shade(c, -0.62);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  gloss(ctx, 0.38, 0.6, 0.06, 0.12, 0.75, 0.2);
};

const burst: Glyph = (ctx, px, c = '#ff6a2a') => {
  starPath(ctx, 0.5, 0.5, 9, 0.47, 0.24, -Math.PI / 2 + 0.15);
  const g = ctx.createRadialGradient(0.5, 0.5, 0.02, 0.5, 0.5, 0.47);
  g.addColorStop(0, '#fff6c0');
  g.addColorStop(0.45, mix(c, '#ffd36b', 0.4));
  g.addColorStop(1, shade(c, -0.2));
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
};

const arrow: Glyph = (ctx, px) => {
  ctx.strokeStyle = '#4a2c14';
  ctx.lineWidth = lw(px, 3);
  ctx.beginPath();
  ctx.moveTo(0.2, 0.8);
  ctx.lineTo(0.72, 0.28);
  ctx.stroke();
  ctx.strokeStyle = '#c99a5a';
  ctx.lineWidth = lw(px, 1.5);
  ctx.stroke();
  poly(ctx, [0.9, 0.1, 0.62, 0.22, 0.7, 0.3, 0.78, 0.38]);
  solid(ctx, px, '#c3ccd6', 0.45, -0.4);
  poly(ctx, [0.2, 0.8, 0.1, 0.72, 0.12, 0.62, 0.24, 0.72]);
  solid(ctx, px, '#e8e2d0', 0.2, -0.3);
  poly(ctx, [0.2, 0.8, 0.28, 0.9, 0.38, 0.88, 0.28, 0.76]);
  solid(ctx, px, '#c0392b', 0.3, -0.3);
};

const crown: Glyph = (ctx, px, c = '#e8c547') => {
  poly(ctx, [0.12, 0.74, 0.1, 0.32, 0.31, 0.52, 0.5, 0.18, 0.69, 0.52, 0.9, 0.32, 0.88, 0.74]);
  solid(ctx, px, c, 0.5, -0.4);
  rr(ctx, 0.1, 0.68, 0.8, 0.16, 0.03);
  solid(ctx, px, shade(c, -0.08), 0.45, -0.45);
  for (const [x, y] of [[0.1, 0.3], [0.5, 0.16], [0.9, 0.3]]) {
    circle(ctx, x, y, 0.055);
    solid(ctx, px, c, 0.6, -0.3);
  }
  const gems: [number, string][] = [[0.3, '#c0392b'], [0.5, '#2e6fd8'], [0.7, '#c0392b']];
  for (const [x, col] of gems) {
    circle(ctx, x, 0.76, 0.045);
    solid(ctx, px, col, 0.5, -0.3);
  }
};

const hourglass: Glyph = (ctx, px) => {
  // glass
  ctx.beginPath();
  ctx.moveTo(0.28, 0.16);
  ctx.lineTo(0.72, 0.16);
  ctx.quadraticCurveTo(0.72, 0.38, 0.54, 0.5);
  ctx.quadraticCurveTo(0.72, 0.62, 0.72, 0.84);
  ctx.lineTo(0.28, 0.84);
  ctx.quadraticCurveTo(0.28, 0.62, 0.46, 0.5);
  ctx.quadraticCurveTo(0.28, 0.38, 0.28, 0.16);
  ctx.closePath();
  ctx.fillStyle = 'rgba(210,235,255,0.35)';
  ctx.fill();
  // sand
  ctx.fillStyle = '#e8c06a';
  poly(ctx, [0.36, 0.3, 0.64, 0.3, 0.5, 0.46]);
  ctx.fill();
  ctx.beginPath();
  ctx.moveTo(0.3, 0.84);
  ctx.quadraticCurveTo(0.5, 0.62, 0.7, 0.84);
  ctx.closePath();
  ctx.fill();
  ctx.strokeStyle = '#e8c06a';
  ctx.lineWidth = lw(px, 0.8);
  ctx.beginPath();
  ctx.moveTo(0.5, 0.48);
  ctx.lineTo(0.5, 0.72);
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(0.28, 0.16);
  ctx.lineTo(0.72, 0.16);
  ctx.quadraticCurveTo(0.72, 0.38, 0.54, 0.5);
  ctx.quadraticCurveTo(0.72, 0.62, 0.72, 0.84);
  ctx.lineTo(0.28, 0.84);
  ctx.quadraticCurveTo(0.28, 0.62, 0.46, 0.5);
  ctx.quadraticCurveTo(0.28, 0.38, 0.28, 0.16);
  ctx.strokeStyle = '#d8ecff';
  ctx.lineWidth = lw(px, 0.9);
  ctx.stroke();
  // frame
  for (const y of [0.07, 0.84]) {
    rr(ctx, 0.18, y, 0.64, 0.09, 0.03);
    solid(ctx, px, '#8a5a32', 0.35, -0.4);
  }
  for (const x of [0.21, 0.76]) {
    rr(ctx, x, 0.14, 0.035, 0.72, 0.01);
    solid(ctx, px, '#6b4426', 0.3, -0.3, 0.8);
  }
};

/** Hammer (construction available): iron head, wooden haft, tilted 45 degrees. */
const hammer: Glyph = (ctx, px, c = '#aab4be') => {
  spin(ctx, Math.PI / 4, 1.04, () => {
    rr(ctx, 0.445, 0.33, 0.11, 0.62, 0.045);
    solid(ctx, px, '#9a6a3a', 0.35, -0.42);
    rr(ctx, 0.2, 0.1, 0.6, 0.25, 0.05);
    solid(ctx, px, c, 0.55, -0.42);
    rr(ctx, 0.425, 0.08, 0.15, 0.29, 0.02);
    solid(ctx, px, shade(c, -0.28), 0.25, -0.3, 0.8);
  });
};

/** Rectangle whose top edge carries `n` merlons (battlements). */
function crenellated(ctx: C, x: number, y: number, w: number, h: number, n: number): void {
  const mw = w / (2 * n - 1);
  const mh = Math.min(0.08, h * 0.16);
  ctx.beginPath();
  ctx.moveTo(x, y + h);
  ctx.lineTo(x, y);
  for (let i = 0; i < n; i++) {
    ctx.lineTo(x + (2 * i + 1) * mw, y);
    if (i < n - 1) {
      ctx.lineTo(x + (2 * i + 1) * mw, y + mh);
      ctx.lineTo(x + (2 * i + 2) * mw, y + mh);
      ctx.lineTo(x + (2 * i + 2) * mw, y);
    }
  }
  ctx.lineTo(x + w, y + h);
  ctx.closePath();
}

/** Small stone fortress: two side towers, a central keep with a gate and a pennant. */
const castle: Glyph = (ctx, px, c = '#c8b48a') => {
  for (const x of [0.07, 0.65]) {
    crenellated(ctx, x, 0.36, 0.28, 0.58, 2);
    solid(ctx, px, shade(c, -0.12), 0.35, -0.42);
  }
  crenellated(ctx, 0.29, 0.2, 0.42, 0.74, 3);
  solid(ctx, px, c, 0.45, -0.38);
  // gate arch
  ctx.beginPath();
  ctx.moveTo(0.42, 0.94);
  ctx.lineTo(0.42, 0.74);
  ctx.arc(0.5, 0.74, 0.08, Math.PI, 0);
  ctx.lineTo(0.58, 0.94);
  ctx.closePath();
  ctx.fillStyle = shade(c, -0.7);
  ctx.fill();
  // pennant
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px, 0.9);
  ctx.beginPath();
  ctx.moveTo(0.5, 0.2);
  ctx.lineTo(0.5, 0.04);
  ctx.stroke();
  poly(ctx, [0.5, 0.04, 0.68, 0.08, 0.5, 0.13]);
  solid(ctx, px, '#c0392b', 0.4, -0.3, 0.7);
  if (px >= 18) {
    ctx.fillStyle = shade(c, -0.6);
    for (const x of [0.2, 0.78]) ctx.fillRect(x - 0.015, 0.52, 0.03, 0.1);
    ctx.fillRect(0.485, 0.4, 0.03, 0.12);
  }
};

/** Rolled parchment scroll with a wax seal (event log / chronicle). */
const scroll: Glyph = (ctx, px, c = '#e8d8b0') => {
  rr(ctx, 0.2, 0.2, 0.6, 0.58, 0.02);
  solid(ctx, px, c, 0.25, -0.32);
  if (px >= 14) {
    ctx.strokeStyle = 'rgba(90,64,30,0.6)';
    ctx.lineWidth = lw(px, 0.75);
    ctx.beginPath();
    for (let i = 0; i < 3; i++) {
      const y = 0.36 + i * 0.11;
      ctx.moveTo(0.29, y);
      ctx.lineTo(i === 2 ? 0.52 : 0.71, y);
    }
    ctx.stroke();
  }
  for (const y of [0.12, 0.72]) {
    rr(ctx, 0.12, y, 0.76, 0.14, 0.07);
    solid(ctx, px, shade(c, -0.14), 0.4, -0.48);
  }
  circle(ctx, 0.66, 0.66, 0.08);
  solid(ctx, px, '#b3261e', 0.45, -0.4, 0.8);
};

function mailPath(ctx: C): void {
  ctx.beginPath();
  ctx.moveTo(0.36, 0.12);
  ctx.quadraticCurveTo(0.5, 0.24, 0.64, 0.12);
  ctx.lineTo(0.8, 0.18);
  ctx.lineTo(0.94, 0.46);
  ctx.lineTo(0.8, 0.52);
  ctx.lineTo(0.74, 0.42);
  ctx.lineTo(0.74, 0.88);
  ctx.lineTo(0.26, 0.88);
  ctx.lineTo(0.26, 0.42);
  ctx.lineTo(0.2, 0.52);
  ctx.lineTo(0.06, 0.46);
  ctx.lineTo(0.2, 0.18);
  ctx.closePath();
}

const mail: Glyph = (ctx, px, c = '#b8c2cc') => {
  mailPath(ctx);
  solid(ctx, px, c, 0.4, -0.45);
  if (px >= 22) {
    ctx.save();
    mailPath(ctx);
    ctx.clip();
    ctx.strokeStyle = rgba(shade(c, -0.5), 0.45);
    ctx.lineWidth = lw(px, 0.7);
    for (let y = 0.24; y < 0.9; y += 0.07) {
      ctx.beginPath();
      for (let x = 0.1 + ((y * 100) % 2 ? 0.035 : 0); x < 0.94; x += 0.07) {
        ctx.moveTo(x + 0.03, y);
        ctx.arc(x, y, 0.03, 0, Math.PI);
      }
      ctx.stroke();
    }
    ctx.restore();
  }
  rr(ctx, 0.26, 0.7, 0.48, 0.07, 0.02);
  solid(ctx, px, '#8a5a32', 0.3, -0.3);
  circle(ctx, 0.5, 0.735, 0.04);
  solid(ctx, px, '#d9b44a', 0.5, -0.3);
};

const helm: Glyph = (ctx, px, c = '#b8c2cc') => {
  // plume
  ctx.beginPath();
  ctx.moveTo(0.5, 0.18);
  ctx.bezierCurveTo(0.6, 0.02, 0.86, 0.04, 0.94, 0.2);
  ctx.bezierCurveTo(0.8, 0.14, 0.68, 0.18, 0.6, 0.26);
  ctx.closePath();
  solid(ctx, px, '#c0392b', 0.35, -0.35);
  ctx.beginPath();
  ctx.moveTo(0.2, 0.9);
  ctx.lineTo(0.2, 0.46);
  ctx.bezierCurveTo(0.2, 0.2, 0.8, 0.2, 0.8, 0.46);
  ctx.lineTo(0.8, 0.9);
  ctx.closePath();
  solid(ctx, px, c, 0.45, -0.45);
  rr(ctx, 0.27, 0.5, 0.46, 0.07, 0.02);
  ctx.fillStyle = '#1c1612';
  ctx.fill();
  rr(ctx, 0.475, 0.3, 0.05, 0.6, 0.01);
  shadeFill(ctx, shade(c, 0.2), 0.3, -0.3);
  ctx.fillStyle = shade(c, -0.6);
  for (const [x, y] of [[0.34, 0.7], [0.34, 0.78], [0.66, 0.7], [0.66, 0.78]]) {
    circle(ctx, x, y, 0.022);
    ctx.fill();
  }
};

const amulet: Glyph = (ctx, px, c = '#ff5a5a') => {
  ctx.strokeStyle = '#d9b44a';
  ctx.lineWidth = lw(px, 1.6);
  ctx.setLineDash([lw(px, 1.6), lw(px, 1.2)]);
  ctx.beginPath();
  ctx.moveTo(0.2, 0.06);
  ctx.quadraticCurveTo(0.24, 0.46, 0.5, 0.5);
  ctx.quadraticCurveTo(0.76, 0.46, 0.8, 0.06);
  ctx.stroke();
  ctx.setLineDash([]);
  circle(ctx, 0.5, 0.67, 0.22);
  solid(ctx, px, '#d9b44a', 0.5, -0.4);
  circle(ctx, 0.5, 0.67, 0.14);
  const g = ctx.createRadialGradient(0.45, 0.62, 0.01, 0.5, 0.67, 0.15);
  g.addColorStop(0, mix(c, '#ffffff', 0.6));
  g.addColorStop(1, shade(c, -0.45));
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px, 0.9);
  ctx.stroke();
  gloss(ctx, 0.45, 0.61, 0.05, 0.03, 0.9);
};

const ring: Glyph = (ctx, px, c = '#e04a3a') => {
  ctx.beginPath();
  ctx.ellipse(0.5, 0.64, 0.32, 0.25, 0, 0, Math.PI * 2);
  ctx.ellipse(0.5, 0.66, 0.22, 0.16, 0, 0, Math.PI * 2, true);
  shadeFill(ctx, '#d9b44a', 0.55, -0.45);
  ctx.strokeStyle = shade('#d9b44a', -0.62);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  poly(ctx, [0.36, 0.38, 0.64, 0.38, 0.58, 0.46, 0.42, 0.46]);
  solid(ctx, px, '#d9b44a', 0.4, -0.4);
  poly(ctx, [0.5, 0.12, 0.66, 0.26, 0.5, 0.42, 0.34, 0.26]);
  withGlow(ctx, px, rgba(c, 0.8), 0.06, () => shadeFill(ctx, c, 0.6, -0.35));
  poly(ctx, [0.5, 0.12, 0.66, 0.26, 0.5, 0.42, 0.34, 0.26]);
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  sparkle(ctx, 0.44, 0.22, 0.05);
};

const orb: Glyph = (ctx, px, c = '#3fbf6f') => {
  circle(ctx, 0.5, 0.5, 0.32);
  const g = ctx.createRadialGradient(0.4, 0.38, 0.02, 0.5, 0.5, 0.33);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.35, mix(c, '#ffffff', 0.35));
  g.addColorStop(1, shade(c, -0.55));
  withGlow(ctx, px, c, 0.12, () => {
    ctx.fillStyle = g;
    ctx.fill();
  });
  ctx.strokeStyle = shade(c, -0.6);
  ctx.lineWidth = lw(px);
  ctx.stroke();
  ctx.strokeStyle = '#d9b44a';
  ctx.lineWidth = lw(px, 1.6);
  ctx.beginPath();
  ctx.ellipse(0.5, 0.52, 0.44, 0.12, -0.35, 0, Math.PI * 2);
  ctx.stroke();
  gloss(ctx, 0.4, 0.37, 0.09, 0.05, 0.85, -0.7);
};

// ----- resource glyphs ------------------------------------------------------------------------------------

function coin(ctx: C, px: number, x: number, y: number, rx: number, ry: number, th: number): void {
  // edge (thickness)
  ctx.beginPath();
  ctx.ellipse(x, y + th, rx, ry, 0, 0, Math.PI);
  ctx.lineTo(x - rx, y);
  ctx.ellipse(x, y, rx, ry, 0, Math.PI, 0, true);
  ctx.closePath();
  ctx.fillStyle = '#a8740f';
  ctx.fill();
  ctx.strokeStyle = '#5e3f06';
  ctx.lineWidth = lw(px, 0.9);
  ctx.stroke();
  // face
  ellipse(ctx, x, y, rx, ry);
  const g = ctx.createLinearGradient(x - rx, y - ry, x + rx, y + ry);
  g.addColorStop(0, '#fff0a6');
  g.addColorStop(0.45, '#f2c443');
  g.addColorStop(1, '#c48a12');
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = '#6b4a0a';
  ctx.stroke();
  if (px > 18) {
    ellipse(ctx, x, y, rx * 0.62, ry * 0.6);
    ctx.strokeStyle = 'rgba(140,95,10,0.6)';
    ctx.lineWidth = lw(px, 0.7);
    ctx.stroke();
  }
}

const goldPile: Glyph = (ctx, px) => {
  coin(ctx, px, 0.42, 0.74, 0.32, 0.13, 0.08);
  coin(ctx, px, 0.47, 0.6, 0.3, 0.12, 0.08);
  coin(ctx, px, 0.44, 0.46, 0.29, 0.12, 0.08);
  // a coin standing on its edge, leaning
  ctx.save();
  ctx.translate(0.76, 0.52);
  ctx.rotate(0.22);
  ellipse(ctx, 0, 0, 0.1, 0.26);
  ctx.fillStyle = '#a8740f';
  ctx.fill();
  ellipse(ctx, -0.035, 0, 0.09, 0.25);
  const g = ctx.createLinearGradient(-0.12, -0.25, 0.08, 0.25);
  g.addColorStop(0, '#fff0a6');
  g.addColorStop(0.5, '#f2c443');
  g.addColorStop(1, '#b07a10');
  ctx.fillStyle = g;
  ctx.fill();
  ctx.strokeStyle = '#6b4a0a';
  ctx.lineWidth = lw(px, 0.9);
  ctx.stroke();
  ctx.restore();
  sparkle(ctx, 0.3, 0.36, 0.09);
};

const woodLogs: Glyph = (ctx, px) => {
  const log = (x: number, y: number, r: number) => {
    // bark body receding to the upper right
    ctx.beginPath();
    ctx.moveTo(x - r * 0.7, y - r * 0.72);
    ctx.lineTo(x - r * 0.7 + 0.2, y - r * 0.72 - 0.13);
    ctx.lineTo(x + r * 0.75 + 0.2, y + r * 0.66 - 0.13);
    ctx.lineTo(x + r * 0.75, y + r * 0.66);
    ctx.closePath();
    solid(ctx, px, '#7a4a26', 0.3, -0.4);
    // end grain
    circle(ctx, x, y, r);
    const g = ctx.createRadialGradient(x - r * 0.3, y - r * 0.3, 0, x, y, r);
    g.addColorStop(0, '#f4d29a');
    g.addColorStop(1, '#c08a4c');
    ctx.fillStyle = g;
    ctx.fill();
    ctx.strokeStyle = '#4e2e14';
    ctx.lineWidth = lw(px, 1.2);
    ctx.stroke();
    if (px * r > 4) {
      ctx.strokeStyle = 'rgba(122,74,38,0.65)';
      ctx.lineWidth = lw(px, 0.7);
      circle(ctx, x, y, r * 0.55);
      ctx.stroke();
      circle(ctx, x, y, r * 0.2);
      ctx.stroke();
    }
  };
  log(0.3, 0.72, 0.17);
  log(0.64, 0.74, 0.17);
  log(0.44, 0.44, 0.17);
};

const oreRocks: Glyph = (ctx, px) => {
  const rock = (pts: number[], base: string) => {
    poly(ctx, pts);
    solid(ctx, px, base, 0.45, -0.45);
  };
  rock([0.08, 0.86, 0.14, 0.62, 0.3, 0.5, 0.46, 0.6, 0.5, 0.86], '#7d838c');
  rock([0.44, 0.88, 0.48, 0.58, 0.64, 0.44, 0.86, 0.56, 0.92, 0.88], '#8b9199');
  rock([0.26, 0.62, 0.32, 0.34, 0.5, 0.2, 0.68, 0.32, 0.66, 0.6, 0.46, 0.68], '#9aa1aa');
  // facets & metallic flecks
  ctx.strokeStyle = 'rgba(255,255,255,0.45)';
  ctx.lineWidth = lw(px, 0.8);
  ctx.beginPath();
  ctx.moveTo(0.32, 0.34);
  ctx.lineTo(0.48, 0.44);
  ctx.lineTo(0.5, 0.2);
  ctx.stroke();
  ctx.fillStyle = '#d0703a';
  for (const [x, y, r] of [[0.42, 0.52, 0.035], [0.7, 0.66, 0.03], [0.24, 0.74, 0.028]]) {
    circle(ctx, x, y, r);
    ctx.fill();
  }
  sparkle(ctx, 0.58, 0.3, 0.07, 0.85);
};

const aetherCrystals: Glyph = (ctx, px) => {
  const c = '#9b6bff';
  const crystal = (cx: number, base: number, top: number, w: number, tilt: number, tone: number) => {
    ctx.save();
    ctx.translate(cx, base);
    ctx.rotate(tilt);
    const hgt = base - top;
    poly(ctx, [-w, 0, -w, -hgt * 0.72, 0, -hgt, w, -hgt * 0.72, w, 0]);
    const g = ctx.createLinearGradient(-w, -hgt, w, 0);
    g.addColorStop(0, '#f1e6ff');
    g.addColorStop(0.4, mix(c, '#7fe0ff', 0.25 + tone));
    g.addColorStop(1, shade(c, -0.45));
    ctx.fillStyle = g;
    ctx.fill();
    ctx.strokeStyle = shade(c, -0.6);
    ctx.lineWidth = lw(px);
    ctx.stroke();
    ctx.strokeStyle = 'rgba(255,255,255,0.65)';
    ctx.lineWidth = lw(px, 0.8);
    ctx.beginPath();
    ctx.moveTo(0, -hgt);
    ctx.lineTo(-w * 0.15, -2 * 0.01);
    ctx.stroke();
    ctx.restore();
  };
  withGlow(ctx, px, '#b98cff', 0.12, () => {
    crystal(0.3, 0.88, 0.42, 0.1, -0.42, 0);
    crystal(0.7, 0.88, 0.4, 0.1, 0.42, 0);
  });
  withGlow(ctx, px, '#b98cff', 0.1, () => crystal(0.5, 0.9, 0.06, 0.13, 0, 0.15));
  ellipse(ctx, 0.5, 0.89, 0.34, 0.07);
  solid(ctx, px, '#5c5466', 0.3, -0.3);
  sparkle(ctx, 0.78, 0.22, 0.08);
};

const moonGem: Glyph = (ctx, px) => {
  ellipse(ctx, 0.5, 0.56, 0.37, 0.33);
  const g = ctx.createRadialGradient(0.38, 0.42, 0.02, 0.5, 0.56, 0.4);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.45, '#d6e4ff');
  g.addColorStop(1, '#7f97c9');
  withGlow(ctx, px, 'rgba(190,215,255,0.9)', 0.1, () => {
    ctx.fillStyle = g;
    ctx.fill();
  });
  ctx.strokeStyle = '#4f6390';
  ctx.lineWidth = lw(px, 1.1);
  ctx.stroke();
  // crescent shimmer
  ctx.save();
  ellipse(ctx, 0.5, 0.56, 0.37, 0.33);
  ctx.clip();
  ctx.beginPath();
  ctx.arc(0.56, 0.54, 0.2, 0, Math.PI * 2);
  ctx.arc(0.64, 0.48, 0.17, 0, Math.PI * 2, true);
  ctx.fillStyle = 'rgba(255,255,255,0.85)';
  ctx.fill('evenodd');
  ctx.restore();
  gloss(ctx, 0.36, 0.4, 0.09, 0.05, 0.9, -0.6);
  sparkle(ctx, 0.78, 0.26, 0.08);
};

// ----- public icon functions ------------------------------------------------------------------------------

const RESOURCE_GLYPHS: Record<ResourceId, Glyph> = {
  gold: goldPile, wood: woodLogs, ore: oreRocks, aether: aetherCrystals, moonstone: moonGem,
};

/** Resource icon (no frame): gold coins, wood logs, ore, aether crystals, moonstone. */
export function resourceIcon(res: ResourceId, size = 16): HTMLCanvasElement {
  return make(`res:${res}`, size, (ctx, px) => {
    const g = RESOURCE_GLYPHS[res] ?? goldPile;
    g(ctx, px, '');
  });
}

const SPELL_GLYPHS: Record<string, Glyph> = {
  bolt, flame, shield, wing, eye, ice, chain, star: fallingStar, heart, swirl, sword, skull, gate,
};

/** Spell icon: gold-framed glowing tile in the spell's color with its glyph (and circle pips at >= 28 px). */
export function spellIcon(spell: SpellId, size = 32): HTMLCanvasElement {
  return make(`spell:${spell}`, size, (ctx, px) => {
    const def = SPELLS[spell];
    const color = def?.icon.color ?? '#9fd0ff';
    const glyph = SPELL_GLYPHS[def?.icon.glyph ?? 'star'] ?? star;
    const [x, y, s] = frame(ctx, px, glowBg(color));
    const pad = s * 0.13;
    inBox(ctx, px, x + pad, y + pad * 0.8, s - pad * 2, (c2, p2) => glyph(c2, p2, def?.icon.glyph === 'shield' ? shade(color, -0.2) : color));
    if (def && px >= 28) {
      const n = def.level;
      const r = Math.max(1.2 / px, s * 0.035);
      for (let i = 0; i < n; i++) {
        const cx = 0.5 + (i - (n - 1) / 2) * r * 3;
        circle(ctx, cx, y + s - r * 2.2, r);
        ctx.fillStyle = GOLD_HI;
        ctx.fill();
        ctx.strokeStyle = GOLD_LO;
        ctx.lineWidth = 0.8 / px;
        ctx.stroke();
      }
    }
  });
}

const SKILL_GLYPHS: Record<SkillId, [Glyph, string]> = {
  logistics: [boot, '#8a5a32'],
  pathfinding: [compass, ''],
  scouting: [spyglass, ''],
  archery: [bow, ''],
  offense: [sword, '#dfe6ee'],
  armor: [mail, '#b8c2cc'],
  leadership: [banner, '#c0392b'],
  fortune: [clover, '#3fae4f'],
  wisdom: [owl, ''],
  sorcery: [wand, '#ffd36b'],
  mysticism: [crystalBall, '#9f7fff'],
  estates: [purse, ''],
  soulharvest: [soul, ''],
};

const SKILL_TINT: Partial<Record<SkillId, string>> = {
  offense: '#5a2a1e', armor: '#2a3a4e', archery: '#3a4a26', leadership: '#4e2a24', fortune: '#2a4a2a',
  wisdom: '#3a3050', sorcery: '#4a2a1a', mysticism: '#2e2650', soulharvest: '#2a2a36', estates: '#4a3a1a',
  logistics: '#3e3020', pathfinding: '#3a3424', scouting: '#2e3a40',
};

/** Secondary skill icon: gold-framed tooled-leather tile with the skill's emblem. */
export function skillIcon(skill: SkillId, size = 32): HTMLCanvasElement {
  return make(`skill:${skill}`, size, (ctx, px) => {
    const [glyph, col] = SKILL_GLYPHS[skill] ?? [star, '#ffd84d'];
    const [x, y, s] = frame(ctx, px, leatherBg(SKILL_TINT[skill] ?? '#4a3220'));
    const pad = s * 0.12;
    inBox(ctx, px, x + pad, y + pad, s - pad * 2, (c2, p2) => glyph(c2, p2, col));
  });
}

const ARTIFACT_GLYPHS: Record<string, Glyph> = {
  blade: sword, mail, helm, amulet, ring, boots: boot, crown, shield, orb,
};

const RARITY_TRIM: Record<string, string> = { minor: '#b08d57', major: '#d9b44a', relic: '#e8d27a' };
const RARITY_BG: Record<string, string> = { minor: '#4a3a28', major: '#24345a', relic: '#4a2466' };

/** Artifact icon: gold frame (brighter for rarer items) over a rarity-tinted background, item in its color. */
export function artifactIcon(id: ArtifactId, size = 32): HTMLCanvasElement {
  return make(`art:${id}`, size, (ctx, px) => {
    const def = ARTIFACTS[id];
    const rarity = def?.rarity ?? 'minor';
    const color = def?.icon.color ?? '#c9a24a';
    const glyph = ARTIFACT_GLYPHS[def?.icon.shape ?? 'orb'] ?? orb;
    const [x, y, s] = frame(ctx, px, rarity === 'minor' ? leatherBg(RARITY_BG.minor) : glowBg(RARITY_BG[rarity]), RARITY_TRIM[rarity]);
    if (rarity === 'relic') {
      const g = ctx.createRadialGradient(0.5, 0.5, 0, 0.5, 0.5, s * 0.5);
      g.addColorStop(0, 'rgba(255,230,140,0.35)');
      g.addColorStop(1, 'rgba(255,230,140,0)');
      ctx.fillStyle = g;
      ctx.fillRect(x, y, s, s);
    }
    const pad = s * 0.12;
    inBox(ctx, px, x + pad, y + pad, s - pad * 2, (c2, p2) => glyph(c2, p2, color));
  });
}

const STAT_GLYPHS: Record<PrimaryStat, [Glyph, string, string]> = {
  attack: [crossedSwords, '#dfe6ee', '#7a2418'],
  defense: [shield, '#2e5fa8', '#24406e'],
  power: [bolt, '#ffe36b', '#4e2a7a'],
  knowledge: [book, '#2e5a7a', '#1e4a4a'],
};

/** Primary stat icon: gold-framed tile — attack (crossed swords), defense (shield), power (bolt), knowledge (book). */
export function statIcon(stat: PrimaryStat, size = 32): HTMLCanvasElement {
  return make(`stat:${stat}`, size, (ctx, px) => {
    const [glyph, col, bg] = STAT_GLYPHS[stat] ?? STAT_GLYPHS.attack;
    const [x, y, s] = frame(ctx, px, glowBg(bg));
    const pad = s * 0.12;
    inBox(ctx, px, x + pad, y + pad, s - pad * 2, (c2, p2) => glyph(c2, p2, col));
  });
}

const MISC_GLYPHS: Record<MiscIconName, [Glyph, string]> = {
  movement: [horseshoe, '#b9c2cc'],
  mana: [droplet, '#3f8cff'],
  xp: [star, '#ffd84d'],
  morale: [banner, '#c0392b'],
  luck: [clover, '#3fae4f'],
  hp: [heart, '#d8343a'],
  speed: [wing, '#eef6ff'],
  damage: [burst, '#ff6a2a'],
  attack: [sword, '#dfe6ee'],
  defense: [shield, '#2e5fa8'],
  shots: [arrow, ''],
  crown: [crown, '#e8c547'],
  clock: [hourglass, ''],
  power: [bolt, '#ffe36b'],
  knowledge: [book, '#2e5a8a'],
  hammer: [hammer, '#aab4be'],
  castle: [castle, '#c8b48a'],
  scroll: [scroll, '#e8d8b0'],
};

/** Small inline glyph without a frame (for stat rows, bars, labels). */
export function miscIcon(name: MiscIconName, size = 16): HTMLCanvasElement {
  return make(`misc:${name}`, size, (ctx, px) => {
    const [glyph, col] = MISC_GLYPHS[name] ?? MISC_GLYPHS.xp;
    glyph(ctx, px, col);
  });
}

// ----- faction crests (additive helper) ---------------------------------------------------------------------

function sunEmblem(ctx: C, px: number, c: string): void {
  ctx.save();
  ctx.fillStyle = c;
  starPath(ctx, 0.5, 0.47, 12, 0.24, 0.15, 0);
  withGlow(ctx, px, rgba(c, 0.9), 0.06, () => shadeFill(ctx, c, 0.5, -0.3));
  circle(ctx, 0.5, 0.47, 0.12);
  shadeFill(ctx, mix(c, '#ffffff', 0.4), 0.4, -0.2);
  ctx.restore();
}

function leafEmblem(ctx: C, px: number, c: string): void {
  ctx.beginPath();
  ctx.moveTo(0.5, 0.18);
  ctx.bezierCurveTo(0.74, 0.3, 0.74, 0.6, 0.5, 0.76);
  ctx.bezierCurveTo(0.26, 0.6, 0.26, 0.3, 0.5, 0.18);
  ctx.closePath();
  solid(ctx, px, c, 0.4, -0.35);
  ctx.strokeStyle = shade(c, -0.45);
  ctx.lineWidth = lw(px, 0.9);
  ctx.beginPath();
  ctx.moveTo(0.5, 0.24);
  ctx.lineTo(0.5, 0.84);
  for (const y of [0.36, 0.48, 0.6]) {
    ctx.moveTo(0.5, y + 0.06);
    ctx.lineTo(0.38, y);
    ctx.moveTo(0.5, y + 0.06);
    ctx.lineTo(0.62, y);
  }
  ctx.stroke();
}

function emberEmblem(ctx: C, px: number, c: string): void {
  inBox(ctx, px, 0.24, 0.16, 0.52, (c2, p2) => flame(c2, p2, c));
}

/** Heraldic shield in the faction's colors with its emblem (sun / leaf / ember). */
export function factionCrest(faction: FactionId, size = 32): HTMLCanvasElement {
  return make(`crest:${faction}`, size, (ctx, px) => {
    const f = FACTIONS[faction];
    const prim = f?.colors.primary ?? '#555555';
    const sec = f?.colors.secondary ?? '#c9a24a';
    shieldPath(ctx);
    shadeFill(ctx, prim, 0.3, -0.5);
    ctx.save();
    shieldPath(ctx);
    ctx.clip();
    const v = ctx.createRadialGradient(0.42, 0.34, 0.05, 0.5, 0.5, 0.6);
    v.addColorStop(0, 'rgba(255,255,255,0.18)');
    v.addColorStop(1, 'rgba(0,0,0,0.35)');
    ctx.fillStyle = v;
    ctx.fillRect(0, 0, 1, 1);
    if (faction === 'dominion') sunEmblem(ctx, px, sec);
    else if (faction === 'sylvan') leafEmblem(ctx, px, sec);
    else emberEmblem(ctx, px, sec);
    ctx.restore();
    shieldPath(ctx);
    ctx.strokeStyle = GOLD;
    ctx.lineWidth = lw(px, 2.6);
    ctx.stroke();
    ctx.strokeStyle = GOLD_LO;
    ctx.lineWidth = lw(px, 0.9);
    ctx.stroke();
  });
}

// ----- theme textures (additive helper) ---------------------------------------------------------------------

/** Periodic value noise on a `period`×`period` lattice (wraps), so tiles are seamless. u, v in [0, 1). */
function tileNoise(seed: number, period: number): (u: number, v: number) => number {
  let s = seed >>> 0;
  const vals = new Float32Array(period * period);
  for (let i = 0; i < vals.length; i++) {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), s | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    vals[i] = ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  return (u, v) => {
    const x = u * period;
    const y = v * period;
    const ix = Math.floor(x);
    const iy = Math.floor(y);
    const fx = x - ix;
    const fy = y - iy;
    const sx = fx * fx * (3 - 2 * fx);
    const sy = fy * fy * (3 - 2 * fy);
    const x0 = ((ix % period) + period) % period;
    const y0 = ((iy % period) + period) % period;
    const x1 = (x0 + 1) % period;
    const y1 = (y0 + 1) % period;
    const a = vals[y0 * period + x0];
    const b = vals[y0 * period + x1];
    const c = vals[y1 * period + x0];
    const d = vals[y1 * period + x1];
    return a + (b - a) * sx + (c - a) * sy + (a - b - c + d) * sx * sy;
  };
}

function paintTile(size: number, fn: (u: number, v: number) => [number, number, number]): string {
  const c = document.createElement('canvas');
  c.width = c.height = size;
  const ctx = c.getContext('2d');
  if (!ctx) return '';
  const img = ctx.createImageData(size, size);
  const d = img.data;
  for (let y = 0; y < size; y++) {
    for (let x = 0; x < size; x++) {
      const [r, g, b] = fn(x / size, y / size);
      const i = (y * size + x) * 4;
      d[i] = r;
      d[i + 1] = g;
      d[i + 2] = b;
      d[i + 3] = 255;
    }
  }
  ctx.putImageData(img, 0, 0);
  return c.toDataURL('image/png');
}

function lerp3(a: [number, number, number], b: [number, number, number], t: number): [number, number, number] {
  const k = Math.max(0, Math.min(1, t));
  return [a[0] + (b[0] - a[0]) * k, a[1] + (b[1] - a[1]) * k, a[2] + (b[2] - a[2]) * k];
}

let texturesInstalled = false;

/**
 * Paint the UI theme textures (carved wood, tooled leather, parchment) as seamless tiles and expose them as
 * CSS variables on :root: --tex-wood, --tex-leather, --tex-parchment (each `url(data:...)`).
 * Idempotent; called by mountLogin / mountHud. CSS falls back to gradients until it runs.
 */
export function installThemeTextures(): void {
  if (texturesInstalled || typeof document === 'undefined') return;
  texturesInstalled = true;
  try {
    // carved wood: long horizontal grain, darker streaks and a few knots
    const g1 = tileNoise(11, 3);
    const g2 = tileNoise(12, 6);
    const fine = tileNoise(13, 48);
    const streak = tileNoise(14, 4);
    const woodDark: [number, number, number] = [30, 19, 10];
    const woodLight: [number, number, number] = [74, 50, 30];
    const wood = paintTile(192, (u, v) => {
      // stretch: low frequency along u, high along v (horizontal grain)
      const warp = g1(u, v) * 0.35;
      const grain = Math.sin((v * 22 + warp * 9 + g2(u, v * 2 % 1) * 2.2) * Math.PI * 2) * 0.5 + 0.5;
      const t = 0.3 + grain * 0.32 + (fine(u, v) - 0.5) * 0.22 + (streak(u, v) - 0.5) * 0.35;
      return lerp3(woodDark, woodLight, t);
    });
    // tooled leather: pebbled grain with soft mottling
    const l1 = tileNoise(21, 5);
    const l2 = tileNoise(22, 40);
    const l3 = tileNoise(23, 80);
    const leather = paintTile(128, (u, v) => {
      const t = 0.45 + (l1(u, v) - 0.5) * 0.5 + (l2(u, v) - 0.5) * 0.35 + (l3(u, v) - 0.5) * 0.25;
      return lerp3([28, 18, 11], [66, 45, 28], t);
    });
    // parchment: warm base, broad blotches, fine fibers and specks
    const p1 = tileNoise(31, 3);
    const p2 = tileNoise(32, 8);
    const p3 = tileNoise(33, 64);
    const p4 = tileNoise(34, 128);
    const parch = paintTile(256, (u, v) => {
      const blot = p1(u, v) * 0.6 + p2(u, v) * 0.4;
      const fiber = p3(u, (v * 3) % 1);
      const speck = p4(u, v) > 0.93 ? 0.18 : 0;
      const t = 0.62 + (blot - 0.5) * 0.55 + (fiber - 0.5) * 0.18 - speck;
      return lerp3([196, 168, 116], [246, 234, 204], t);
    });
    const root = document.documentElement.style;
    if (wood) root.setProperty('--tex-wood', `url("${wood}")`);
    if (leather) root.setProperty('--tex-leather', `url("${leather}")`);
    if (parch) root.setProperty('--tex-parchment', `url("${parch}")`);
  } catch (e) {
    console.warn('[icons] theme textures failed', e);
  }
}
