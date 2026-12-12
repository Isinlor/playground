// Adventure-map town sprites for the three factions, growing with fort level (agent: map-art).
//  Dominion: white stone, blue roofs, gold trim; round towers and a great keep.
//  Sylvan:   timber log halls with leaf roofs around a giant tree; palisade, watchtowers, tree platforms.
//  Covenant: dark stone, needle spires, violet glass, ember braziers; spiked walls and a cathedral keep.
// Static parts are baked once per (faction, fort, tile size); flags and fires are animated per frame.
import type { FactionId } from '../../../shared/types';
import { makeCanvas, type Ctx } from '../paint';
import { Prng } from './noise';
import { cachedSprite, type Sprite } from './sprite';
import { treeSprite, drawLeafCrown } from './trees';
import {
  DX, DY, archDoor, blobShadow, box, coneRoof, cylinder, fillPath, gableFront, gableRoof, mat, merlons, poly, pyramidRoof,
  windowLit, type Mat, type RoofTiles, type Texture,
} from './kit';

export interface FlagSpot { x: number; y: number; h: number; dir: 1 | -1; s: number }
export interface FireSpot { x: number; y: number; s: number }
export interface GlowSpot { x: number; y: number; r: number; color: string }

export interface TownArt {
  sprite: Sprite;
  /** Flag pole feet relative to the anchor (bottom-centre of the footprint). */
  flags: FlagSpot[];
  /** Brazier flames relative to the anchor. */
  fires: FireSpot[];
  /** Soft pulsing glows (lanterns, magic windows) relative to the anchor. */
  glows: GlowSpot[];
}

const artCache = new Map<string, TownArt>();

/** Town art for a faction at fort level 0..3 (0 = no fort). Anchor = bottom-centre of the 3x2 footprint. */
export function townArt(faction: FactionId, fort: number, T: number): TownArt {
  const key = `town|${faction}|${fort}|${Math.round(T)}`;
  let a = artCache.get(key);
  if (a) return a;
  const flags: FlagSpot[] = [], fires: FireSpot[] = [], glows: GlowSpot[] = [];
  const sprite = cachedSprite(key, () => {
    const w = Math.ceil(T * 3.9), h = Math.ceil(T * 3.9);
    const ax = Math.round(w / 2), ay = h - Math.ceil(T * 0.2);
    const [c, ctx] = makeCanvas(w, h);
    ctx.translate(ax, ay);
    const k = T / 48;
    const b: Builder = { ctx, k, u: T, flags, fires, glows, r: new Prng(fort * 131 + faction.length * 17) };
    if (faction === 'dominion') dominion(b, fort);
    else if (faction === 'sylvan') sylvan(b, fort);
    else covenant(b, fort);
    return { c, ax, ay };
  });
  a = { sprite, flags, fires, glows };
  artCache.set(key, a);
  return a;
}

interface Builder {
  ctx: Ctx;
  k: number;
  u: number;
  flags: FlagSpot[];
  fires: FireSpot[];
  glows: GlowSpot[];
  r: Prng;
}

// ------------------------------------------------------------------------------------------------
// shared pieces

function plaza(b: Builder, inner: string, outer: string, stones: string | null): void {
  const { ctx, u, k, r } = b;
  ctx.save();
  ctx.translate(0, -0.85 * u);
  ctx.scale(1, 0.55);
  const g = ctx.createRadialGradient(0, 0, 0.2 * u, 0, 0, 1.6 * u);
  g.addColorStop(0, inner);
  g.addColorStop(0.72, outer);
  g.addColorStop(1, 'rgba(0,0,0,0)');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(0, 0, 1.6 * u, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
  if (stones) {
    for (let i = 0; i < 70; i++) {
      const a = r.range(0, Math.PI * 2), d = Math.sqrt(r.next()) * 1.35 * u;
      const x = Math.cos(a) * d, y = -0.85 * u + Math.sin(a) * d * 0.5;
      ctx.fillStyle = r.chance(0.5) ? stones : 'rgba(255,255,240,0.18)';
      ctx.globalAlpha = 0.5;
      ctx.beginPath();
      ctx.ellipse(x, y, 1.6 * k, 1 * k, 0, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.globalAlpha = 1;
  }
}

interface HouseOpt {
  wall: Mat; roof: Mat; tex?: Texture; tiles?: RoofTiles; glass?: string; frame?: string; door?: boolean;
  rh?: number; arched?: boolean; pointed?: boolean; chimney?: boolean;
  /** Gable facing the viewer (default for narrow houses). */
  front?: boolean;
}

/** A house: box walls, windows, door and a gable roof. (x = left of the front face, yb = ground line). */
function house(b: Builder, x: number, yb: number, w: number, h: number, d: number, o: HouseOpt): void {
  const { ctx, k } = b;
  blobShadow(ctx, x + w * 0.6, yb + 1 * k, w * 0.75, 4 * k, 0.3);
  if (o.front ?? w < 0.55 * b.u) {
    frontHouse(b, x, yb, w, h, d * 1.4, o);
    return;
  }
  box(ctx, k, x, yb, w, h, d, o.wall, o.tex ?? null, null, Math.round(x));
  const glass = o.glass ?? '#ffd27a';
  const frame = o.frame ?? o.wall.outline;
  const nw = Math.max(1, Math.round(w / (11 * k)));
  const ww = 2.8 * k, wh = Math.min(h * 0.4, 4.6 * k);
  for (let i = 0; i < nw; i++) {
    const cx = x + ((i + 0.5) / nw) * w;
    if (o.door && nw > 1 && i === Math.floor(nw / 2)) continue;
    windowLit(ctx, k, cx - ww / 2, yb - h * 0.72, ww, wh, glass, frame, o.arched ?? true);
  }
  if (o.door) {
    const cx = x + (nw > 1 ? (Math.floor(nw / 2) + 0.5) / nw : 0.5) * w;
    archDoor(ctx, k, cx, yb, 3.6 * k, Math.min(h * 0.62, 7 * k), o.wall, 'wood', o.pointed);
  }
  if (o.chimney) box(ctx, k, x + w * 0.7, yb - h - (o.rh ?? h) * 0.45, 2.6 * k, (o.rh ?? h) * 0.55, 2.6 * k, mat('#8a7e70'), 'brick');
  gableRoof(ctx, k, x, yb - h, w, d, o.rh ?? h * 0.9, o.roof, o.wall, o.tiles ?? 'shingle');
}

function frontHouse(b: Builder, x: number, yb: number, w: number, h: number, d: number, o: HouseOpt): void {
  const { ctx, k } = b;
  const gh = o.rh ?? h * 0.9;
  if (o.chimney) box(ctx, k, x + w * 0.62 + DX * d * 0.6, yb - h - gh * 0.7 + DY * d * 0.6, 2.6 * k, gh * 0.9, 2.6 * k, mat('#8a7e70'), 'brick');
  const [ax, ay] = gableFront(ctx, k, x, yb, w, h, d, gh, o.wall, o.roof, o.tex ?? null, o.tiles ?? 'shingle', Math.round(x * 3));
  const glass = o.glass ?? '#ffd27a';
  const frame = o.frame ?? o.wall.outline;
  // round attic window in the gable, door and windows below
  windowLit(ctx, k, ax - 1.3 * k, ay + gh * 0.45, 2.6 * k, 2.8 * k, glass, frame, true);
  if (o.door ?? true) archDoor(ctx, k, x + w * 0.5, yb, 3.4 * k, Math.min(h * 0.66, 6.6 * k), o.wall, 'wood', o.pointed);
  for (const fx of [0.2, 0.8]) {
    if (w < 16 * k) break;
    windowLit(ctx, k, x + w * fx - 1.3 * k, yb - h * 0.75, 2.6 * k, Math.min(h * 0.4, 4.2 * k), glass, frame, o.arched ?? true);
  }
}

function roundTower(b: Builder, cx: number, yb: number, r: number, h: number, wall: Mat, roof: Mat | null, rh: number, glass: string, tiles: RoofTiles = 'slate', crenel = false): number {
  const { ctx, k } = b;
  blobShadow(ctx, cx + r * 0.5, yb + 1 * k, r * 1.5, r * 0.5, 0.32);
  cylinder(ctx, k, cx, yb, r, h, wall, 'stone', !roof || crenel);
  windowLit(ctx, k, cx - r * 0.35 - 1.2 * k, yb - h * 0.62, 2.4 * k, 4 * k, glass, wall.outline, true);
  if (h > 20 * k) windowLit(ctx, k, cx - r * 0.1 - 1.2 * k, yb - h * 0.32, 2.4 * k, 4 * k, glass, wall.outline, true);
  let top = yb - h;
  if (crenel) {
    // corbelled parapet with merlons
    cylinder(ctx, k, cx, top, r * 1.12, 3 * k, wall, null, true);
    for (let i = 0; i < 5; i++) {
      const a = Math.PI * (0.12 + i * 0.19);
      const mx = cx - Math.cos(a) * r * 1.0;
      box(ctx, k, mx - 1.4 * k, top - 3 * k + Math.sin(a) * r * 0.36, 2.8 * k, 3 * k, 1.5 * k, wall, null, wall);
    }
    top -= 3 * k;
  }
  if (roof) coneRoof(ctx, k, cx, top, r, rh, roof, tiles);
  return roof ? top - rh : top - 3 * k;
}

function finial(b: Builder, x: number, y: number, col = '#e8c547'): void {
  const { ctx, k } = b;
  ctx.strokeStyle = '#7a5a14';
  ctx.lineWidth = 1 * k;
  ctx.beginPath();
  ctx.moveTo(x, y);
  ctx.lineTo(x, y - 4 * k);
  ctx.stroke();
  ctx.fillStyle = col;
  ctx.beginPath();
  ctx.arc(x, y - 4.5 * k, 1.3 * k, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = '#7a5a14';
  ctx.lineWidth = 0.5 * k;
  ctx.stroke();
}

/** Straight wall with walk, merlons and outline. */
function wall(b: Builder, x0: number, x1: number, yb: number, h: number, d: number, m: Mat, spiky = false): void {
  const { ctx, k } = b;
  blobShadow(ctx, (x0 + x1) / 2 + 3 * k, yb + 1 * k, (x1 - x0) * 0.55, 3 * k, 0.3);
  box(ctx, k, x0, yb, x1 - x0, h, d, m, 'stone', m, Math.round(x0 * 7));
  merlons(ctx, k, x0 + 0.5 * k, x1 - 0.5 * k, yb - h, 2.6 * k, d * 0.45, m, spiky);
}

/** Side wall receding from the front corner (fx, fy) up the screen to (bx, by): top walk + visible face. */
function sideWall(b: Builder, fx: number, fy: number, bx: number, by: number, h: number, m: Mat, outerRight: boolean, spiky = false): void {
  const { ctx, k } = b;
  const t = 3.2 * k; // wall thickness on screen
  // visible face: outer face for the right wall, inner face for the left wall (both face right)
  const faceX = outerRight ? t : t;
  const face = poly([fx + faceX, fy, fx + faceX, fy - h, bx + faceX, by - h, bx + faceX, by]);
  const g = ctx.createLinearGradient(0, by - h, 0, fy);
  g.addColorStop(0, m.dark);
  g.addColorStop(1, m.deep);
  fillPath(ctx, face, g, m.outline, 0.8 * k);
  const top = poly([fx, fy - h, fx + t, fy - h, bx + t, by - h, bx, by - h]);
  fillPath(ctx, top, m.light, m.outline, 0.7 * k);
  // merlons along the outer edge
  const n = Math.max(2, Math.round(Math.hypot(bx - fx, by - fy) / (5.5 * k)));
  for (let i = 0; i <= n; i++) {
    const f = i / n;
    const x = fx + (bx - fx) * f + (outerRight ? t - 1.6 * k : 0), y = fy + (by - fy) * f - h;
    if (spiky) fillPath(ctx, poly([x, y, x + 0.8 * k, y - 4 * k, x + 1.6 * k, y]), m.light, m.outline, 0.6 * k);
    else fillPath(ctx, poly([x, y, x, y - 2.6 * k, x + 1.8 * k, y - 2.6 * k, x + 1.8 * k, y]), m.light, m.outline, 0.6 * k);
  }
}

// ------------------------------------------------------------------------------------------------
// Dominion of the Sun

function dominion(b: Builder, fort: number): void {
  const { ctx, u, k } = b;
  const stone = mat('#e8e1d0', '#6a6252', 0.45);
  const stoneD = mat('#d4ccb8', '#5e5646', 0.4);
  const roof = mat('#3266b4', '#142a56', 0.35);
  const glass = '#ffd98a';
  plaza(b, 'rgba(196,186,160,0.95)', 'rgba(170,160,132,0.6)', 'rgba(110,100,80,0.6)');
  const back = fort >= 1;
  if (back) {
    // back wall and back towers
    wall(b, -1.18 * u, 1.18 * u, -1.62 * u, 0.3 * u, 3 * k, stoneD);
    if (fort >= 2) {
      for (const sx of [-1, 1]) {
        const top = roundTower(b, sx * 1.2 * u, -1.6 * u, 0.13 * u, 0.5 * u, stoneD, roof, 0.3 * u, glass);
        finial(b, sx * 1.2 * u, top);
      }
    }
  }
  // trees behind the houses
  tree(b, -0.95 * u, -1.5 * u, 'oak', 1);
  tree(b, 1.0 * u, -1.45 * u, 'oak2', 2);
  // back houses
  house(b, -1.15 * u, -1.22 * u, 0.5 * u, 0.26 * u, 0.3 * u, { wall: stone, roof, tex: 'plaster', glass, rh: 0.24 * u, chimney: true });
  house(b, 0.62 * u, -1.25 * u, 0.48 * u, 0.26 * u, 0.3 * u, { wall: stone, roof, tex: 'plaster', glass, rh: 0.24 * u });
  if (fort >= 3) {
    // the great keep with corner turrets
    const kx = -0.36 * u, kw = 0.72 * u, kyb = -1.0 * u, kh = 1.2 * u, kd = 0.36 * u;
    blobShadow(ctx, kx + kw * 0.7, kyb + 2 * k, kw * 0.8, 6 * k, 0.35);
    box(ctx, k, kx, kyb, kw, kh, kd, stone, 'stone', stone, 77);
    // banners of gold and blue hanging on the keep front
    for (const bx of [kx + kw * 0.2, kx + kw * 0.8]) {
      ctx.fillStyle = roof.base;
      ctx.beginPath();
      ctx.moveTo(bx - 2.4 * k, kyb - kh * 0.9);
      ctx.lineTo(bx + 2.4 * k, kyb - kh * 0.9);
      ctx.lineTo(bx + 2.4 * k, kyb - kh * 0.55);
      ctx.lineTo(bx, kyb - kh * 0.5);
      ctx.lineTo(bx - 2.4 * k, kyb - kh * 0.55);
      ctx.closePath();
      ctx.fill();
      ctx.strokeStyle = '#e8c547';
      ctx.lineWidth = 0.8 * k;
      ctx.stroke();
      ctx.fillStyle = '#e8c547';
      ctx.beginPath();
      ctx.arc(bx, kyb - kh * 0.72, 1.3 * k, 0, Math.PI * 2);
      ctx.fill();
    }
    windowLit(ctx, k, kx + kw / 2 - 2 * k, kyb - kh * 0.85, 4 * k, 7 * k, glass, stone.outline);
    windowLit(ctx, k, kx + kw / 2 - 2 * k, kyb - kh * 0.5, 4 * k, 7 * k, glass, stone.outline);
    archDoor(ctx, k, kx + kw / 2, kyb, 6 * k, 9 * k, stone, 'wood');
    merlons(ctx, k, kx + 1 * k, kx + kw - 1 * k, kyb - kh, 3 * k, kd * 0.5, stone);
    pyramidRoof(ctx, k, kx + 4 * k, kyb - kh - 2 * k, kw - 8 * k, kd * 0.8, 0.55 * u, roof, 'slate', 1);
    const apexX = kx + kw / 2 + DX * kd * 0.4, apexY = kyb - kh - 2 * k + DY * kd * 0.4 - 0.55 * u;
    finial(b, apexX, apexY);
    b.flags.push({ x: apexX, y: apexY - 4 * k, h: 12 * k, dir: 1, s: 1.15 });
    for (const sx of [0, 1]) {
      const tx = kx + sx * kw + (sx ? DX * kd * 0.5 : 0);
      const ty = kyb - kh + (sx ? DY * kd * 0.5 : 0);
      const top = roundTower(b, tx, ty + 2 * k, 0.09 * u, 0.22 * u, stone, roof, 0.3 * u, glass);
      finial(b, tx, top);
    }
    // side houses in front of the keep
    house(b, -1.3 * u, -0.48 * u, 0.56 * u, 0.28 * u, 0.32 * u, { wall: stone, roof, tex: 'plaster', glass, door: true, rh: 0.26 * u, front: true });
    house(b, 0.72 * u, -0.52 * u, 0.52 * u, 0.28 * u, 0.3 * u, { wall: stone, roof, tex: 'plaster', glass, door: true, rh: 0.26 * u, chimney: true });
  } else {
    // town hall with a chapel tower
    const hx = -0.5 * u, hw = 0.82 * u, hyb = -0.88 * u;
    house(b, hx, hyb, hw, 0.36 * u, 0.4 * u, { wall: stone, roof, tex: 'stone', glass, door: true, rh: 0.32 * u, arched: true });
    const tx = 0.36 * u, tw = 0.24 * u, th = 0.72 * u + fort * 0.08 * u;
    box(ctx, k, tx, hyb + 1 * k, tw, th, tw, stone, 'stone', stone, 5);
    windowLit(ctx, k, tx + tw / 2 - 1.5 * k, hyb - th * 0.82, 3 * k, 5 * k, glass, stone.outline);
    // gold clock/sun disc
    ctx.fillStyle = '#e8c547';
    ctx.beginPath();
    ctx.arc(tx + tw / 2, hyb - th * 0.5, 2.6 * k, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = '#8a6a1a';
    ctx.lineWidth = 0.7 * k;
    ctx.stroke();
    pyramidRoof(ctx, k, tx, hyb - th + 1 * k, tw, tw, 0.42 * u, roof, 'slate', 1.5);
    const ax2 = tx + tw / 2 + DX * tw / 2, ay2 = hyb - th + 1 * k + DY * tw / 2 - 0.42 * u;
    finial(b, ax2, ay2);
    b.flags.push({ x: ax2, y: ay2 - 4 * k, h: 11 * k, dir: 1, s: 1 });
    if (fort === 0) {
      house(b, -1.32 * u, -0.42 * u, 0.5 * u, 0.26 * u, 0.3 * u, { wall: stone, roof, tex: 'plaster', glass, door: true, rh: 0.24 * u });
      house(b, 0.78 * u, -0.46 * u, 0.48 * u, 0.26 * u, 0.3 * u, { wall: stone, roof, tex: 'plaster', glass, door: true, rh: 0.24 * u, chimney: true });
      tree(b, -0.55 * u, -0.12 * u, 'oak', 3);
      // low hedge-and-post fence along the front
      fence(b, -1.4 * u, -0.6 * u, -0.06 * u, '#7a5a34');
      fence(b, 0.6 * u, 1.4 * u, -0.06 * u, '#7a5a34');
    } else {
      house(b, -1.28 * u, -0.5 * u, 0.5 * u, 0.26 * u, 0.3 * u, { wall: stone, roof, tex: 'plaster', glass, door: true, rh: 0.24 * u });
      house(b, 0.74 * u, -0.54 * u, 0.48 * u, 0.26 * u, 0.3 * u, { wall: stone, roof, tex: 'plaster', glass, rh: 0.24 * u, chimney: true });
    }
  }
  if (fort >= 1) {
    sideWall(b, -1.42 * u, -0.12 * u, -1.2 * u, -1.6 * u, 0.3 * u, stoneD, false);
    sideWall(b, 1.36 * u, -0.12 * u, 1.16 * u, -1.6 * u, 0.3 * u, stoneD, true);
    const wh = fort >= 2 ? 0.4 * u : 0.34 * u;
    wall(b, -1.4 * u, -0.3 * u, -0.08 * u, wh, 3.4 * k, stone);
    wall(b, 0.3 * u, 1.4 * u, -0.08 * u, wh, 3.4 * k, stone);
    if (fort === 1) {
      // simple gate arch and square bastions at the corners
      box(ctx, k, -0.3 * u, -0.08 * u, 0.6 * u, wh + 2 * k, 3.4 * k, stone, 'stone', stone, 9);
      archDoor(ctx, k, 0, -0.08 * u, 0.28 * u, 0.3 * u, stone, 'portcullis');
      merlons(ctx, k, -0.3 * u, 0.3 * u, -0.08 * u - wh - 2 * k, 2.8 * k, 1.6 * k, stone);
      for (const sx of [-1, 1]) {
        const bx = sx * 1.4 * u - 0.14 * u;
        box(ctx, k, bx, -0.02 * u, 0.28 * u, 0.5 * u, 0.22 * u, stone, 'stone', stone, 11);
        merlons(ctx, k, bx, bx + 0.28 * u, -0.02 * u - 0.5 * u, 3 * k, 0.1 * u, stone);
      }
      b.flags.push({ x: 1.4 * u, y: -0.02 * u - 0.5 * u - 2 * k, h: 12 * k, dir: 1, s: 1 });
    } else {
      // gatehouse flanked by towers, round corner towers
      const gh = 0.56 * u;
      box(ctx, k, -0.3 * u, -0.06 * u, 0.6 * u, gh, 4 * k, stone, 'stone', stone, 13);
      archDoor(ctx, k, 0, -0.06 * u, 0.26 * u, 0.32 * u, stone, 'portcullis');
      ctx.fillStyle = '#e8c547';
      ctx.beginPath();
      ctx.arc(0, -0.06 * u - gh * 0.78, 2.6 * k, 0, Math.PI * 2);
      ctx.fill();
      ctx.strokeStyle = '#8a6a1a';
      ctx.lineWidth = 0.7 * k;
      ctx.stroke();
      merlons(ctx, k, -0.3 * u, 0.3 * u, -0.06 * u - gh, 3 * k, 2 * k, stone);
      for (const sx of [-1, 1]) {
        const top = roundTower(b, sx * 0.34 * u, -0.02 * u, 0.12 * u, 0.62 * u, stone, roof, 0.34 * u, glass);
        finial(b, sx * 0.34 * u, top);
      }
      const th = fort >= 3 ? 0.98 * u : 0.84 * u;
      for (const sx of [-1, 1]) {
        const top = roundTower(b, sx * 1.4 * u, 0, 0.2 * u, th, stone, roof, 0.5 * u, glass, 'slate', true);
        finial(b, sx * 1.4 * u, top);
        b.flags.push({ x: sx * 1.4 * u, y: top - 4 * k, h: 12 * k, dir: 1, s: 1 });
      }
    }
  }
}

function fence(b: Builder, x0: number, x1: number, y: number, col: string): void {
  const { ctx, k } = b;
  const m = mat(col);
  ctx.strokeStyle = m.dark;
  ctx.lineWidth = 1.1 * k;
  ctx.beginPath();
  ctx.moveTo(x0, y - 3.4 * k);
  ctx.lineTo(x1, y - 3.4 * k);
  ctx.moveTo(x0, y - 1.6 * k);
  ctx.lineTo(x1, y - 1.6 * k);
  ctx.stroke();
  for (let x = x0; x <= x1 + 0.1; x += 5 * k) {
    fillPath(ctx, poly([x - 0.8 * k, y, x - 0.8 * k, y - 4.6 * k, x, y - 5.4 * k, x + 0.8 * k, y - 4.6 * k, x + 0.8 * k, y]), m.light, m.outline, 0.5 * k);
  }
}

function tree(b: Builder, x: number, y: number, kind: 'oak' | 'oak2' | 'pine' | 'dead' | 'willow' | 'autumn', v: number): void {
  const s = treeSprite(kind, v, b.u);
  blobShadow(b.ctx, x + 2 * b.k, y, 7 * b.k, 2.5 * b.k, 0.3);
  b.ctx.drawImage(s.c, Math.round(x - s.ax), Math.round(y - s.ay));
}

// ------------------------------------------------------------------------------------------------
// Sylvan Circle

function sylvan(b: Builder, fort: number): void {
  const { ctx, u, k } = b;
  const logs = mat('#a06c3c', '#3e2410', 0.3);
  const logsD = mat('#8a5a32', '#34200e', 0.3);
  const leaf = mat('#6c9a3c', '#26400f', 0.35);
  const thatch = mat('#b8964e', '#4e3814', 0.3);
  const glass = '#ffe08a';
  plaza(b, 'rgba(150,124,74,0.9)', 'rgba(120,104,60,0.5)', 'rgba(80,60,30,0.5)');
  // the giant tree
  const R = (0.82 + fort * 0.08) * u;
  const tyb = -1.25 * u;
  const crownY = tyb - 1.05 * u - fort * 0.06 * u;
  blobShadow(ctx, 0.25 * u, tyb + 2 * k, 0.75 * u, 0.22 * u, 0.35);
  // roots and trunk
  const tw = 0.15 * u;
  const trunk = new Path2D();
  trunk.moveTo(-tw * 2.6, tyb + 2 * k);
  trunk.quadraticCurveTo(-tw * 1.1, tyb - 2 * k, -tw, tyb - 0.3 * u);
  trunk.quadraticCurveTo(-tw * 0.9, crownY + R * 0.6, -tw * 1.8, crownY + R * 0.2);
  trunk.lineTo(tw * 1.8, crownY + R * 0.2);
  trunk.quadraticCurveTo(tw * 0.9, crownY + R * 0.6, tw, tyb - 0.3 * u);
  trunk.quadraticCurveTo(tw * 1.1, tyb - 2 * k, tw * 2.8, tyb + 2 * k);
  trunk.quadraticCurveTo(0, tyb + 4 * k, -tw * 2.6, tyb + 2 * k);
  trunk.closePath();
  const tg = ctx.createLinearGradient(-tw * 2, 0, tw * 2, 0);
  tg.addColorStop(0, '#9a7650');
  tg.addColorStop(0.45, '#6e4e30');
  tg.addColorStop(1, '#3a2614');
  fillPath(ctx, trunk, tg, '#2a1a0c', 1.1 * k);
  // bark grooves
  ctx.save();
  ctx.clip(trunk);
  ctx.strokeStyle = 'rgba(30,16,6,0.45)';
  ctx.lineWidth = 0.8 * k;
  for (let i = -3; i <= 3; i++) {
    ctx.beginPath();
    ctx.moveTo(i * tw * 0.5, tyb);
    ctx.quadraticCurveTo(i * tw * 0.3 + 2 * k, (tyb + crownY) / 2, i * tw * 0.55, crownY + R * 0.3);
    ctx.stroke();
  }
  ctx.restore();
  // a door in the trunk
  archDoor(ctx, k, 0, tyb - 1 * k, 5 * k, 9 * k, logs, 'wood');
  windowLit(ctx, k, -tw * 0.6, tyb - 0.42 * u, 2.6 * k, 3.6 * k, glass, '#2a1a0c');
  // big boughs
  ctx.strokeStyle = '#4a321c';
  ctx.lineCap = 'round';
  for (const [dx, dy, w2] of [[-0.55, 0.15, 3.2], [0.6, 0.1, 3], [-0.2, -0.25, 2.4], [0.3, -0.3, 2.2]] as const) {
    ctx.lineWidth = w2 * k;
    ctx.beginPath();
    ctx.moveTo(0, crownY + R * 0.45);
    ctx.quadraticCurveTo(dx * R * 0.4, crownY + R * 0.3, dx * R, crownY + dy * R);
    ctx.stroke();
  }
  drawLeafCrown(ctx, k, 4100 + fort, 0, crownY, R, 'oak', 12);
  // second, offset crown mass for a broader canopy
  drawLeafCrown(ctx, k, 4200 + fort, -R * 0.55, crownY + R * 0.3, R * 0.55, 'oak2', 8);
  drawLeafCrown(ctx, k, 4300 + fort, R * 0.6, crownY + R * 0.25, R * 0.55, 'oak', 8);
  // lanterns among the leaves
  const lanterns = [[-0.45, 0.35], [0.4, 0.45], [0.05, 0.6], [-0.7, 0.55], [0.75, 0.5]];
  for (const [lx, ly] of lanterns.slice(0, 3 + Math.min(2, fort))) {
    const x = lx * R, y = crownY + ly * R;
    ctx.strokeStyle = 'rgba(40,24,10,0.8)';
    ctx.lineWidth = 0.5 * k;
    ctx.beginPath();
    ctx.moveTo(x, y - 4 * k);
    ctx.lineTo(x, y);
    ctx.stroke();
    ctx.fillStyle = '#ffe9a8';
    ctx.beginPath();
    ctx.arc(x, y + 1 * k, 1.4 * k, 0, Math.PI * 2);
    ctx.fill();
    b.glows.push({ x, y: y + 1 * k, r: 6 * k, color: '255,214,120' });
  }
  if (fort >= 3) {
    // tree platform with a hall in the branches
    const py = crownY + R * 0.62;
    ctx.fillStyle = '#6e4a28';
    ctx.beginPath();
    ctx.ellipse(0, py, R * 0.62, R * 0.16, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = '#2e1a0a';
    ctx.lineWidth = 1 * k;
    ctx.stroke();
    ctx.fillStyle = '#a07040';
    ctx.beginPath();
    ctx.ellipse(0, py - 1.2 * k, R * 0.6, R * 0.14, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.stroke();
    house(b, -0.22 * u, py - 0.5 * k, 0.44 * u, 0.2 * u, 0.2 * u, { wall: logs, roof: leaf, tex: 'log', tiles: 'leaf', glass, rh: 0.22 * u });
    b.flags.push({ x: 0.36 * u, y: py - 1 * k, h: 16 * k, dir: 1, s: 1.1 });
  }
  // timber halls left and right
  const hallRoofH = 0.34 * u;
  hall(b, -1.36 * u, -0.78 * u, 0.74 * u, 0.26 * u, 0.36 * u, logs, leaf, hallRoofH, glass);
  hall(b, 0.6 * u, -0.86 * u, 0.7 * u, 0.26 * u, 0.36 * u, logs, leaf, hallRoofH, glass);
  if (fort < 3) b.flags.push({ x: 0.6 * u + 0.35 * u + DX * 0.18 * u, y: -0.86 * u - 0.26 * u + DY * 0.18 * u - hallRoofH + 1 * k, h: 10 * k, dir: 1, s: 0.95 });
  // druid huts in front
  hut(b, -0.78 * u, -0.28 * u, 0.15 * u, thatch, logsD, glass);
  hut(b, 0.86 * u, -0.3 * u, 0.14 * u, thatch, logsD, glass);
  tree(b, -1.25 * u, -1.5 * u, 'oak2', 4);
  tree(b, 1.28 * u, -1.55 * u, 'pine', 5);
  if (fort === 0) {
    tree(b, -1.3 * u, -0.1 * u, 'oak', 6);
    tree(b, 1.32 * u, -0.06 * u, 'oak2', 7);
    // ring of standing stones
    for (const sx of [-0.45, 0.45]) {
      fillPath(ctx, poly([sx * u - 1.6 * k, -0.1 * u, sx * u - 1.2 * k, -0.1 * u - 7 * k, sx * u + 1.4 * k, -0.1 * u - 7.6 * k, sx * u + 1.8 * k, -0.1 * u]), '#9a968a', '#4a463e', 0.8 * k);
    }
  }
  if (fort >= 1) {
    // palisade of sharpened logs with a timber gate
    palisadeReturn(b, -1.44 * u, -0.08 * u, logsD, -1);
    palisadeReturn(b, 1.44 * u, -0.08 * u, logsD, 1);
    palisade(b, -1.44 * u, -0.34 * u, -0.06 * u, 0.4 * u, logsD);
    palisade(b, 0.34 * u, 1.44 * u, -0.06 * u, 0.4 * u, logsD);
    // gate frame
    const gx = 0.34 * u;
    for (const sx of [-1, 1]) box(ctx, k, sx * gx - (sx > 0 ? 0 : 4 * k), -0.04 * u, 4 * k, 0.52 * u, 4 * k, logs, 'plank', logs);
    box(ctx, k, -gx, -0.04 * u - 0.5 * u, gx * 2 + 4 * k, 4 * k, 4 * k, logs, 'log', logs);
    archDoor(ctx, k, 2 * k, -0.04 * u, gx * 2 - 4 * k, 0.4 * u, logs, 'wood');
    // antler crest over the gate
    ctx.strokeStyle = '#e8dcc0';
    ctx.lineWidth = 1.2 * k;
    ctx.lineCap = 'round';
    for (const sx of [-1, 1]) {
      ctx.beginPath();
      ctx.moveTo(2 * k, -0.6 * u);
      ctx.quadraticCurveTo(sx * 6 * k, -0.66 * u, sx * 8 * k + 2 * k, -0.76 * u);
      ctx.moveTo(sx * 4 * k + 2 * k, -0.64 * u);
      ctx.lineTo(sx * 4.5 * k + 2 * k, -0.71 * u);
      ctx.stroke();
    }
  }
  if (fort >= 2) {
    for (const sx of [-1, 1]) watchtower(b, sx * 1.36 * u, 0.02 * u, logs, leaf, fort >= 3 ? 0.78 * u : 0.66 * u);
  }
}

function hall(b: Builder, x: number, yb: number, w: number, h: number, d: number, logs: Mat, roof: Mat, rh: number, glass: string): void {
  const { ctx, k } = b;
  // stone footing
  box(ctx, k, x - 1 * k, yb + 1 * k, w + 2 * k, 2.4 * k, d, mat('#8e8676'), 'stone', null);
  house(b, x, yb - 1.4 * k, w, h, d, { wall: logs, roof, tex: 'log', tiles: 'leaf', glass, door: true, rh, arched: false });
  // carved crossed gable beams at the ridge ends
  const rx = x + w + DX * d * 0.5, ry = yb - 1.4 * k - h + DY * d * 0.5 - rh;
  ctx.strokeStyle = '#5a3a1c';
  ctx.lineWidth = 1.3 * k;
  ctx.lineCap = 'round';
  for (const px of [x - 1 * k + DX * d * 0.5, rx]) {
    ctx.beginPath();
    ctx.moveTo(px - 3 * k, ry - 3 * k);
    ctx.lineTo(px + 2 * k, ry + 2 * k);
    ctx.moveTo(px + 3 * k, ry - 3 * k);
    ctx.lineTo(px - 2 * k, ry + 2 * k);
    ctx.stroke();
  }
}

function hut(b: Builder, cx: number, yb: number, r: number, roof: Mat, wallM: Mat, glass: string): void {
  const { ctx, k } = b;
  blobShadow(ctx, cx + r * 0.5, yb + 1 * k, r * 1.5, r * 0.5, 0.3);
  cylinder(ctx, k, cx, yb, r, r * 1.0, wallM, null, false);
  ctx.save();
  ctx.beginPath();
  ctx.rect(cx - r, yb - r * 1.0, r * 2, r * 1.4);
  ctx.clip();
  ctx.strokeStyle = 'rgba(30,16,6,0.35)';
  ctx.lineWidth = 0.6 * k;
  for (let x = cx - r; x < cx + r; x += 2.2 * k) {
    ctx.beginPath();
    ctx.moveTo(x, yb - r);
    ctx.lineTo(x, yb + r * 0.3);
    ctx.stroke();
  }
  ctx.restore();
  archDoor(ctx, k, cx - r * 0.2, yb + 0.5 * k, 3.4 * k, r * 0.8, wallM, 'dark');
  ctx.fillStyle = 'rgba(255,200,110,0.5)';
  ctx.fillRect(cx - r * 0.2 - 1 * k, yb - r * 0.4, 2 * k, r * 0.4);
  coneRoof(ctx, k, cx, yb - r * 1.0, r, r * 1.5, roof, 'thatch', 1.3);
  void glass;
}

function palisade(b: Builder, x0: number, x1: number, yb: number, h: number, m: Mat): void {
  const { ctx, k } = b;
  blobShadow(ctx, (x0 + x1) / 2 + 3 * k, yb + 1 * k, (x1 - x0) * 0.55, 3 * k, 0.3);
  const lw = 3.2 * k;
  const n = Math.round((x1 - x0) / lw);
  for (let i = 0; i < n; i++) {
    const x = x0 + i * lw;
    const hh = h * (0.9 + ((i * 37) % 7) / 60);
    const p = poly([x, yb, x, yb - hh, x + lw / 2, yb - hh - 3 * k, x + lw, yb - hh, x + lw, yb]);
    const g = ctx.createLinearGradient(x, 0, x + lw, 0);
    g.addColorStop(0, m.light);
    g.addColorStop(0.5, m.base);
    g.addColorStop(1, m.dark);
    fillPath(ctx, p, g, m.outline, 0.7 * k);
  }
  // binding ropes
  ctx.strokeStyle = 'rgba(60,40,20,0.8)';
  ctx.lineWidth = 0.8 * k;
  for (const f of [0.3, 0.7]) {
    ctx.beginPath();
    ctx.moveTo(x0, yb - h * f);
    ctx.lineTo(x0 + n * lw, yb - h * f);
    ctx.stroke();
  }
}

/** A short run of stakes turning back from the end of the front palisade. */
function palisadeReturn(b: Builder, x: number, yb: number, m: Mat, side: -1 | 1): void {
  const { ctx, k, u } = b;
  for (let i = 6; i >= 1; i--) {
    const f = i / 6;
    const sx = x + side * (1 - f) * 0 - (side > 0 ? 3.2 * k : 0) + f * 0.08 * u * -side;
    const sy = yb - f * 0.42 * u;
    const h = 0.38 * u;
    const p = poly([sx, sy, sx, sy - h, sx + 1.6 * k, sy - h - 2.8 * k, sx + 3.2 * k, sy - h, sx + 3.2 * k, sy]);
    fillPath(ctx, p, i % 2 ? m.base : m.dark, m.outline, 0.6 * k);
  }
}

function watchtower(b: Builder, cx: number, yb: number, logs: Mat, roof: Mat, h: number): void {
  const { ctx, k } = b;
  blobShadow(ctx, cx + 4 * k, yb + 1 * k, 10 * k, 3 * k, 0.3);
  const w = 0.3 * b.u;
  // stilts with cross bracing
  ctx.strokeStyle = logs.outline;
  ctx.lineCap = 'round';
  for (const [x0, x1] of [[-w / 2, -w / 2 + 2 * k], [w / 2, w / 2 - 2 * k]]) {
    ctx.lineWidth = 2.6 * k;
    ctx.beginPath();
    ctx.moveTo(cx + x0, yb);
    ctx.lineTo(cx + x1, yb - h * 0.62);
    ctx.stroke();
    ctx.strokeStyle = logs.base;
    ctx.lineWidth = 1.6 * k;
    ctx.stroke();
    ctx.strokeStyle = logs.outline;
  }
  ctx.lineWidth = 1 * k;
  ctx.beginPath();
  ctx.moveTo(cx - w / 2, yb - 2 * k);
  ctx.lineTo(cx + w / 2 - 2 * k, yb - h * 0.6);
  ctx.moveTo(cx + w / 2, yb - 2 * k);
  ctx.lineTo(cx - w / 2 + 2 * k, yb - h * 0.6);
  ctx.stroke();
  // cabin
  const cy = yb - h * 0.62;
  box(ctx, k, cx - w / 2 - 1 * k, cy, w + 2 * k, h * 0.26, w * 0.6, logs, 'plank', logs);
  windowLit(ctx, k, cx - 1.6 * k, cy - h * 0.2, 3.2 * k, 3.2 * k, '#ffe08a', logs.outline, false);
  pyramidRoof(ctx, k, cx - w / 2 - 1 * k, cy - h * 0.26, w + 2 * k, w * 0.6, h * 0.34, roof, 'leaf', 2.2);
  const ax = cx + DX * w * 0.3 + 1 * k, ay = cy - h * 0.26 + DY * w * 0.3 - h * 0.34;
  b.flags.push({ x: ax, y: ay + 1 * k, h: 10 * k, dir: 1, s: 0.95 });
}

// ------------------------------------------------------------------------------------------------
// Ashen Covenant

function covenant(b: Builder, fort: number): void {
  const { ctx, u, k } = b;
  const stone = mat('#5a5462', '#1a1620', 0.28);
  const stoneD = mat('#4a4452', '#16121c', 0.25);
  const slate = mat('#3c3448', '#110c16', 0.32);
  const bone = mat('#d2c8b0', '#5a5040', 0.3);
  const violet = '#b47cff';
  plaza(b, 'rgba(84,76,82,0.92)', 'rgba(70,62,66,0.55)', 'rgba(30,24,28,0.6)');
  if (fort >= 1) {
    wall(b, -1.16 * u, 1.16 * u, -1.62 * u, 0.3 * u, 3 * k, stoneD, true);
    if (fort >= 2) for (const sx of [-1, 1]) spireTower(b, sx * 1.18 * u, -1.6 * u, 0.2 * u, 0.5 * u, stoneD, slate, 0.5 * u, violet, false);
  }
  // dead trees and a graveyard behind
  tree(b, -1.0 * u, -1.5 * u, 'dead', 1);
  tree(b, 1.05 * u, -1.48 * u, 'dead', 2);
  graves(b, -0.95 * u, -1.32 * u);
  house(b, -1.18 * u, -1.2 * u, 0.46 * u, 0.28 * u, 0.28 * u, { wall: stoneD, roof: slate, tex: 'stone', tiles: 'slate', glass: violet, rh: 0.36 * u, pointed: true });
  house(b, 0.66 * u, -1.24 * u, 0.44 * u, 0.28 * u, 0.28 * u, { wall: stoneD, roof: slate, tex: 'stone', tiles: 'slate', glass: violet, rh: 0.36 * u });
  if (fort >= 3) {
    // cathedral keep: tall nave with a needle spire and two flanking spires
    const kx = -0.36 * u, kw = 0.72 * u, kyb = -0.98 * u, kh = 0.95 * u, kd = 0.4 * u;
    blobShadow(ctx, kx + kw * 0.7, kyb + 2 * k, kw * 0.8, 6 * k, 0.35);
    box(ctx, k, kx, kyb, kw, kh, kd, stone, 'stone', stone, 21);
    // rose window
    const rwx = kx + kw / 2, rwy = kyb - kh * 0.66;
    ctx.fillStyle = '#1a1020';
    ctx.beginPath();
    ctx.arc(rwx, rwy, 6 * k, 0, Math.PI * 2);
    ctx.fill();
    const rg = ctx.createRadialGradient(rwx - 1.5 * k, rwy - 1.5 * k, 0, rwx, rwy, 5.2 * k);
    rg.addColorStop(0, '#ecd8ff');
    rg.addColorStop(0.5, violet);
    rg.addColorStop(1, '#5a2a9a');
    ctx.fillStyle = rg;
    ctx.beginPath();
    ctx.arc(rwx, rwy, 5 * k, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = '#2a1a36';
    ctx.lineWidth = 0.7 * k;
    for (let i = 0; i < 6; i++) {
      const a = (i / 6) * Math.PI * 2;
      ctx.beginPath();
      ctx.moveTo(rwx, rwy);
      ctx.lineTo(rwx + Math.cos(a) * 5 * k, rwy + Math.sin(a) * 5 * k);
      ctx.stroke();
    }
    ctx.strokeStyle = bone.base;
    ctx.lineWidth = 1 * k;
    ctx.beginPath();
    ctx.arc(rwx, rwy, 6 * k, 0, Math.PI * 2);
    ctx.stroke();
    b.glows.push({ x: rwx, y: rwy, r: 12 * k, color: '180,124,255' });
    archDoor(ctx, k, rwx, kyb, 6 * k, 10 * k, bone, 'dark', true);
    ctx.fillStyle = 'rgba(180,124,255,0.35)';
    ctx.fillRect(rwx - 2 * k, kyb - 6 * k, 4 * k, 6 * k);
    merlons(ctx, k, kx + 1 * k, kx + kw - 1 * k, kyb - kh, 3 * k, kd * 0.5, stone, true);
    // needle spire
    const sx0 = kx + kw * 0.22, sw = kw * 0.56;
    box(ctx, k, sx0, kyb - kh - 1 * k, sw, 0.3 * u, kd * 0.6, stone, 'stone', stone, 23);
    windowLit(ctx, k, sx0 + sw / 2 - 1.6 * k, kyb - kh - 0.24 * u, 3.2 * k, 7 * k, violet, '#1a1020', true);
    b.glows.push({ x: sx0 + sw / 2, y: kyb - kh - 0.18 * u, r: 7 * k, color: '180,124,255' });
    pyramidRoof(ctx, k, sx0, kyb - kh - 1 * k - 0.3 * u, sw, kd * 0.6, 1.0 * u, slate, 'slate', 1.5);
    const apx = sx0 + sw / 2 + DX * kd * 0.3, apy = kyb - kh - 1 * k - 0.3 * u + DY * kd * 0.3 - 1.0 * u;
    b.flags.push({ x: apx, y: apy + 1 * k, h: 11 * k, dir: 1, s: 1.1 });
    for (const sx of [0, 1]) spireTower(b, kx + sx * kw + (sx ? 2 * k : -2 * k), kyb + 1 * k, 0.16 * u, 0.62 * u, stone, slate, 0.62 * u, violet, false);
    house(b, -1.3 * u, -0.46 * u, 0.5 * u, 0.28 * u, 0.3 * u, { wall: stone, roof: slate, tex: 'stone', tiles: 'slate', glass: violet, door: true, rh: 0.36 * u, pointed: true });
    house(b, 0.76 * u, -0.5 * u, 0.48 * u, 0.28 * u, 0.3 * u, { wall: stone, roof: slate, tex: 'stone', tiles: 'slate', glass: violet, door: true, rh: 0.36 * u, pointed: true });
  } else {
    // dark chapel with a bell spire
    const cx0 = -0.48 * u, cw = 0.78 * u, cyb = -0.86 * u;
    house(b, cx0, cyb, cw, 0.36 * u, 0.4 * u, { wall: stone, roof: slate, tex: 'stone', tiles: 'slate', glass: violet, door: true, rh: 0.42 * u, pointed: true });
    const sx0 = 0.34 * u, sw = 0.22 * u, sh = 0.62 * u + fort * 0.1 * u;
    box(ctx, k, sx0, cyb + 1 * k, sw, sh, sw, stone, 'stone', stone, 25);
    windowLit(ctx, k, sx0 + sw / 2 - 1.4 * k, cyb - sh * 0.82, 2.8 * k, 6 * k, violet, '#1a1020', true);
    b.glows.push({ x: sx0 + sw / 2, y: cyb - sh * 0.75, r: 6 * k, color: '180,124,255' });
    pyramidRoof(ctx, k, sx0, cyb - sh + 1 * k, sw, sw, 0.62 * u, slate, 'slate', 1.5);
    const apx = sx0 + sw / 2 + DX * sw / 2, apy = cyb - sh + 1 * k + DY * sw / 2 - 0.62 * u;
    b.flags.push({ x: apx, y: apy + 1 * k, h: 10 * k, dir: 1, s: 1 });
    house(b, -1.3 * u, -0.44 * u, 0.48 * u, 0.26 * u, 0.3 * u, { wall: stone, roof: slate, tex: 'stone', tiles: 'slate', glass: violet, door: true, rh: 0.34 * u, pointed: true });
    house(b, 0.78 * u, -0.48 * u, 0.46 * u, 0.26 * u, 0.3 * u, { wall: stone, roof: slate, tex: 'stone', tiles: 'slate', glass: violet, door: true, rh: 0.34 * u });
    if (fort === 0) {
      brazier(b, -0.3 * u, -0.28 * u, bone);
      brazier(b, 0.3 * u, -0.28 * u, bone);
      graves(b, 0.55 * u, -0.08 * u);
    }
  }
  if (fort >= 1) {
    sideWall(b, -1.42 * u, -0.12 * u, -1.18 * u, -1.6 * u, 0.3 * u, stoneD, false, true);
    sideWall(b, 1.36 * u, -0.12 * u, 1.14 * u, -1.6 * u, 0.3 * u, stoneD, true, true);
    const wh = fort >= 2 ? 0.4 * u : 0.34 * u;
    wall(b, -1.4 * u, -0.3 * u, -0.08 * u, wh, 3.4 * k, stone, true);
    wall(b, 0.3 * u, 1.4 * u, -0.08 * u, wh, 3.4 * k, stone, true);
    // gate with bone arch and iron portcullis
    const gh = fort >= 2 ? 0.58 * u : wh + 3 * k;
    box(ctx, k, -0.3 * u, -0.06 * u, 0.6 * u, gh, 4 * k, stone, 'stone', stone, 27);
    archDoor(ctx, k, 0, -0.06 * u, 0.26 * u, 0.32 * u, bone, 'portcullis', true);
    // skull keystone
    ctx.fillStyle = bone.light;
    ctx.beginPath();
    ctx.arc(0, -0.06 * u - 0.36 * u, 2.2 * k, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = '#1a1020';
    ctx.fillRect(-1.3 * k, -0.06 * u - 0.36 * u - 0.6 * k, 0.9 * k, 0.9 * k);
    ctx.fillRect(0.4 * k, -0.06 * u - 0.36 * u - 0.6 * k, 0.9 * k, 0.9 * k);
    merlons(ctx, k, -0.3 * u, 0.3 * u, -0.06 * u - gh, 3 * k, 2 * k, stone, true);
    brazier(b, -0.42 * u, 0.02 * u, bone);
    brazier(b, 0.42 * u, 0.02 * u, bone);
    if (fort >= 2) {
      const th = fort >= 3 ? 0.9 * u : 0.78 * u;
      for (const sx of [-1, 1]) spireTower(b, sx * 1.38 * u, 0, 0.3 * u, th, stone, slate, 0.62 * u, violet, true);
    } else {
      for (const sx of [-1, 1]) {
        const bx = sx * 1.4 * u - 0.14 * u;
        box(ctx, k, bx, -0.02 * u, 0.28 * u, 0.5 * u, 0.22 * u, stone, 'stone', stone, 29);
        merlons(ctx, k, bx, bx + 0.28 * u, -0.02 * u - 0.5 * u, 3 * k, 0.1 * u, stone, true);
      }
      b.flags.push({ x: 1.4 * u, y: -0.02 * u - 0.5 * u - 2 * k, h: 12 * k, dir: 1, s: 1 });
    }
  }
}

/** Square tower with a needle spire. */
function spireTower(b: Builder, cx: number, yb: number, w: number, h: number, wallM: Mat, roof: Mat, rh: number, glass: string, flag: boolean): void {
  const { ctx, k } = b;
  blobShadow(ctx, cx + w * 0.5, yb + 1 * k, w * 1.1, w * 0.3, 0.32);
  const x = cx - w / 2;
  box(ctx, k, x, yb, w, h, w * 0.8, wallM, 'stone', wallM, Math.round(cx));
  windowLit(ctx, k, cx - 1.4 * k, yb - h * 0.78, 2.8 * k, 6 * k, glass, '#1a1020', true);
  b.glows.push({ x: cx, y: yb - h * 0.72, r: 6 * k, color: '180,124,255' });
  if (h > 24 * k) windowLit(ctx, k, cx - 1.4 * k, yb - h * 0.42, 2.8 * k, 5 * k, glass, '#1a1020', true);
  // spiky corbel
  merlons(ctx, k, x, x + w, yb - h, 2.4 * k, w * 0.4, wallM, true);
  pyramidRoof(ctx, k, x + 1 * k, yb - h - 1 * k, w - 2 * k, w * 0.8, rh, roof, 'slate', 1.6);
  const apx = x + w / 2 + DX * w * 0.4, apy = yb - h - 1 * k + DY * w * 0.4 - rh;
  ctx.strokeStyle = '#2a2230';
  ctx.lineWidth = 0.9 * k;
  ctx.beginPath();
  ctx.moveTo(apx, apy);
  ctx.lineTo(apx, apy - 3 * k);
  ctx.stroke();
  if (flag) b.flags.push({ x: apx, y: apy - 2 * k, h: 10 * k, dir: 1, s: 1 });
}

function brazier(b: Builder, x: number, yb: number, bone: Mat): void {
  const { ctx, k } = b;
  blobShadow(ctx, x + 1.5 * k, yb + 0.5 * k, 4 * k, 1.5 * k, 0.35);
  ctx.strokeStyle = '#2a2228';
  ctx.lineWidth = 1.1 * k;
  ctx.beginPath();
  ctx.moveTo(x - 2.4 * k, yb);
  ctx.lineTo(x, yb - 6 * k);
  ctx.lineTo(x + 2.4 * k, yb);
  ctx.moveTo(x, yb);
  ctx.lineTo(x, yb - 6 * k);
  ctx.stroke();
  const bowl = new Path2D();
  bowl.moveTo(x - 3.4 * k, yb - 7 * k);
  bowl.quadraticCurveTo(x, yb - 3 * k, x + 3.4 * k, yb - 7 * k);
  bowl.closePath();
  fillPath(ctx, bowl, '#3a3036', '#120e12', 0.7 * k);
  ctx.fillStyle = bone.light;
  ctx.fillRect(x - 3.4 * k, yb - 7.6 * k, 6.8 * k, 0.8 * k);
  b.fires.push({ x, y: yb - 7.2 * k, s: 0.9 });
}

function graves(b: Builder, x: number, y: number): void {
  const { ctx, k } = b;
  for (let i = 0; i < 4; i++) {
    const gx = x + (i % 2) * 7 * k + (i > 1 ? 3 * k : 0), gy = y + (i > 1 ? 5 * k : 0);
    fillPath(ctx, poly([gx - 1.6 * k, gy, gx - 1.6 * k, gy - 3.4 * k, gx, gy - 4.6 * k, gx + 1.6 * k, gy - 3.4 * k, gx + 1.6 * k, gy]), '#8a8490', '#2a2630', 0.6 * k);
    ctx.fillStyle = 'rgba(30,24,30,0.6)';
    ctx.fillRect(gx - 0.3 * k, gy - 3.4 * k, 0.6 * k, 2 * k);
    ctx.fillRect(gx - 1 * k, gy - 2.8 * k, 2 * k, 0.6 * k);
  }
}
