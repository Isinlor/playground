// Town buildings for every faction. Each painter draws at base center (x, by) in scene units.
// Agent: battle-art.
import type { BuildingId } from '../../../shared/types';
import {
  archWindow, banner, box, door, DX, DY, emblem, fillGrad, flag, flame, foliage, gableRoof, glow, merlons, mix, ol,
  path, pine, pyramidRoof, rectWindow, rgba, roofOn, Rng, shade, shadowEllipse, shrubs, skull, texture, tower, tree,
  type Ctx, type Style,
} from './kit';

export function drawBuilding(ctx: Ctx, S: Style, id: BuildingId, x: number, by: number, seed: number): void {
  const rng = new Rng(seed);
  ctx.save();
  ctx.lineJoin = 'round';
  ctx.lineCap = 'round';
  switch (id) {
    case 'hall1': case 'hall2': case 'hall3': case 'hall4': hall(ctx, S, rng, x, by, Number(id[4])); break;
    case 'fort1': case 'fort2': case 'fort3': fortKeep(ctx, S, rng, x, by, Number(id[4])); break;
    case 'tavern': tavern(ctx, S, rng, x, by); break;
    case 'market': market(ctx, S, rng, x, by); break;
    case 'treasury': treasury(ctx, S, rng, x, by); break;
    case 'guild1': case 'guild2': case 'guild3': guild(ctx, S, rng, x, by, Number(id[5])); break;
    default: dwelling(ctx, S, rng, x, by, Number(id[5])); break;
  }
  ctx.restore();
}

// ----- shared bits -------------------------------------------------------------------------------------------

function ground(ctx: Ctx, x: number, by: number, w: number, a = 0.32): void {
  shadowEllipse(ctx, x + w * 0.12, by + 2, w * 0.62, w * 0.1, a);
}

function windowsRow(ctx: Ctx, S: Style, x0: number, x1: number, y: number, n: number, w: number, h: number, lit = true): void {
  for (let i = 0; i < n; i++) {
    const x = x0 + ((i + 0.5) / n) * (x1 - x0);
    archWindow(ctx, x, y, w, h, lit && (i + n) % 3 !== 1 ? S.glow : null, ol(S.wall));
  }
}

function chimneySmoke(ctx: Ctx, x: number, y: number, dark = false): void {
  for (let i = 0; i < 4; i++) {
    const r = 3 + i * 2.2;
    const g = ctx.createRadialGradient(x + i * 3, y - i * 7, 0, x + i * 3, y - i * 7, r);
    g.addColorStop(0, dark ? 'rgba(60,50,60,0.45)' : 'rgba(235,235,235,0.5)');
    g.addColorStop(1, 'rgba(235,235,235,0)');
    ctx.fillStyle = g;
    ctx.beginPath(); ctx.arc(x + i * 3, y - i * 7, r, 0, Math.PI * 2); ctx.fill();
  }
}

function leafRoof(ctx: Ctx, S: Style, cx: number, top: number, w: number, d: number, rh: number, rng: Rng): void {
  gableRoof(ctx, cx, top, w, d, rh, S.roof, 5, false);
  // leafy thatch scallops
  const x0 = cx - w / 2 - 5, x1 = cx + w / 2 + 5;
  const rdx = (d / 2) * DX, rdy = (d / 2) * DY;
  for (let row = 0; row < 3; row++) {
    const t = row / 3;
    const y = top + 2 + (rdy - rh - 2) * t;
    for (let x = x0 + rdx * t; x < x1 + rdx * t - 2; x += 6) {
      ctx.beginPath(); ctx.ellipse(x + 3, y - 1, 3.6, 2.4, 0, 0, Math.PI);
      ctx.fillStyle = shade(row % 2 ? S.roof : S.roofAlt, rng.range(-0.1, 0.1));
      ctx.fill();
      ctx.strokeStyle = rgba(ol(S.roof), 0.6); ctx.lineWidth = 0.5; ctx.stroke();
    }
  }
}

function lantern(ctx: Ctx, x: number, y: number, c: string): void {
  ctx.strokeStyle = '#3a2a1a'; ctx.lineWidth = 0.7;
  ctx.beginPath(); ctx.moveTo(x, y - 6); ctx.lineTo(x, y - 2.5); ctx.stroke();
  ctx.beginPath(); ctx.ellipse(x, y, 2.2, 2.8, 0, 0, Math.PI * 2);
  ctx.fillStyle = c; ctx.fill();
  glow(ctx, x, y, 9, c, 0.5);
}

function bigTreeTrunk(ctx: Ctx, S: Style, x: number, by: number, w: number, h: number, rng: Rng): void {
  const bark = S.f === 'sylvan' ? '#6b4f2e' : '#3e3434';
  // roots
  for (const s of [-1, 1]) {
    for (let i = 0; i < 2; i++) {
      ctx.beginPath();
      ctx.moveTo(x + s * w * 0.3, by - h * 0.12);
      ctx.quadraticCurveTo(x + s * w * (0.55 + i * 0.2), by - 3, x + s * w * (0.8 + i * 0.35), by + 1);
      ctx.lineTo(x + s * w * (0.5 + i * 0.2), by + 1);
      ctx.closePath();
      fillGrad(ctx, shade(bark, s < 0 ? 0.1 : -0.2), shade(bark, -0.3), x, by - h * 0.1, x + s * w, by, ol(bark), 0.8);
    }
  }
  ctx.beginPath();
  ctx.moveTo(x - w / 2, by);
  ctx.bezierCurveTo(x - w * 0.42, by - h * 0.4, x - w * 0.34, by - h * 0.7, x - w * 0.3, by - h);
  ctx.lineTo(x + w * 0.3, by - h);
  ctx.bezierCurveTo(x + w * 0.34, by - h * 0.7, x + w * 0.42, by - h * 0.4, x + w / 2, by);
  ctx.closePath();
  fillGrad(ctx, shade(bark, 0.22), shade(bark, -0.38), x - w / 2, 0, x + w / 2, 0, ol(bark), 1.1);
  ctx.strokeStyle = rgba(shade(bark, -0.5), 0.55); ctx.lineWidth = 0.8;
  for (let i = 0; i < 6; i++) {
    const gx = x - w * 0.35 + (i / 5) * w * 0.7 + rng.range(-2, 2);
    ctx.beginPath(); ctx.moveTo(gx, by - h + 4); ctx.bezierCurveTo(gx + rng.range(-4, 4), by - h * 0.6, gx + rng.range(-4, 4), by - h * 0.3, gx * 1 + (gx - x) * 0.25, by - 2); ctx.stroke();
  }
}

function canopy(ctx: Ctx, x: number, y: number, rx: number, ry: number, c: string, rng: Rng, glowC: string | null = null): void {
  const n = 9;
  for (let i = 0; i < n; i++) {
    const a = (i / n) * Math.PI * 2;
    foliage(ctx, x + Math.cos(a) * rx * 0.62, y + Math.sin(a) * ry * 0.55, Math.min(rx, ry) * 0.62, shade(c, rng.range(-0.08, 0.06)), rng, 5);
  }
  foliage(ctx, x, y, Math.min(rx, ry) * 0.8, c, rng, 6);
  if (glowC) for (let i = 0; i < 8; i++) {
    const a = rng.next() * Math.PI * 2, d = rng.next();
    glow(ctx, x + Math.cos(a) * rx * 0.8 * d, y + Math.sin(a) * ry * 0.7 * d, 6 + rng.next() * 5, glowC, 0.55);
  }
}

// ----- hall --------------------------------------------------------------------------------------------------

function hall(ctx: Ctx, S: Style, rng: Rng, x: number, by: number, lv: number): void {
  if (S.f === 'sylvan') return sylvanHall(ctx, S, rng, x, by, lv);
  const dom = S.f === 'dominion';
  const wall = S.wall;
  const tex = dom ? 'stone' : 'brick';
  ground(ctx, x, by, 120 + lv * 30);
  if (lv >= 4) {
    // grand capitol / black cathedral
    const w = 200;
    // side towers
    for (const s of [-1, 1]) {
      const tx = x + s * (w / 2 + 6);
      const top = tower(ctx, tx, by, 16, 120, wall, dom ? 'cone' : 'spike', S.roof, dom ? 58 : 80, tex, 3 + s);
      if (dom) flag(ctx, tx, top + 2, 22, S, s < 0);
      else glow(ctx, tx, top + 8, 10, S.glow, 0.4);
      windowsRow(ctx, S, tx - 6, tx + 6, by - 70, 1, 6, 14);
      windowsRow(ctx, S, tx - 6, tx + 6, by - 100, 1, 5, 10);
    }
    box(ctx, x, by, w, 66, 40, wall, { tex, seed: 11 });
    gableRoof(ctx, x, by - 66, w, 40, 26, S.roof, 5);
    // colonnade / buttresses
    for (let i = 0; i < 9; i++) {
      const cx = x - w / 2 + 12 + i * ((w - 24) / 8);
      if (dom) {
        path(ctx, [[cx - 3.5, by], [cx + 3.5, by], [cx + 3, by - 52], [cx - 3, by - 52]]);
        fillGrad(ctx, shade(S.accent, 0.1), shade(S.accent, -0.3), cx - 3.5, 0, cx + 3.5, 0, ol(S.accent), 0.8);
        ctx.fillStyle = S.trim; ctx.fillRect(cx - 5, by - 55, 10, 4);
      } else {
        path(ctx, [[cx - 4, by], [cx + 4, by], [cx + 2, by - 58], [cx, by - 64], [cx - 2, by - 58]]);
        fillGrad(ctx, shade(S.wallDark, 0.1), shade(S.wallDark, -0.3), cx - 4, 0, cx + 4, 0, ol(S.wallDark), 0.8);
        if (i % 2 === 0) skull(ctx, cx, by - 40, 3, S.trim);
      }
    }
    if (dom) { path(ctx, [[x - w / 2, by - 52], [x + w / 2, by - 52], [x + w / 2, by - 58], [x - w / 2, by - 58]]); fillGrad(ctx, S.trim, shade(S.trim, -0.2), 0, by - 58, 0, by - 52, ol(S.trim), 0.8); }
    windowsRow(ctx, S, x - w / 2 + 10, x + w / 2 - 10, by - 30, 8, 7, 16);
    // stairs
    for (let i = 0; i < 4; i++) {
      path(ctx, [[x - 30 - i * 4, by + 1 - i * 0], [x + 30 + i * 4, by + 1], [x + 30 + i * 4, by - 2 - i * 0], [x - 30 - i * 4, by - 2]]);
    }
    door(ctx, x, by, 22, 34, S.wood, ol(S.wall));
    // central drum + dome / spire
    const drumTop = tower(ctx, x + 8, by - 92, 34, 34, wall, 'flat', S.roof, 0, tex, 9);
    windowsRow(ctx, S, x - 16, x + 32, by - 108, 4, 6, 14);
    if (dom) {
      const t = roofOn(ctx, x + 8, drumTop, 34, 'dome', S.metal, 44, wall);
      ctx.fillStyle = S.metal;
      ctx.fillRect(x + 6.5, t - 16, 3, 16);
      emblem(ctx, S, x + 8, t - 20, 6);
      glow(ctx, x + 8, t - 20, 18, '#fff3a0', 0.4);
    } else {
      const t = roofOn(ctx, x + 8, drumTop, 34, 'spike', S.roof, 110, wall);
      glow(ctx, x + 8, t + 30, 14, S.glow, 0.5);
      archWindow(ctx, x + 8, drumTop - 26, 9, 16, S.glow, ol(S.wall));
    }
    banner(ctx, x - 70, by - 64, 12, 28, S);
    banner(ctx, x + 58, by - 64, 12, 28, S);
    return;
  }
  const w = lv === 1 ? 92 : lv === 2 ? 112 : 136;
  const h = lv === 1 ? 40 : lv === 2 ? 46 : 54;
  if (lv === 3) {
    for (const s of [-1, 1]) {
      const tx = x + s * (w / 2 + 2);
      const top = tower(ctx, tx, by, 13, 84, wall, dom ? 'cone' : 'spike', S.roof, dom ? 40 : 56, tex, 5 + s);
      if (dom) flag(ctx, tx, top + 1, 18, S, s < 0);
      windowsRow(ctx, S, tx - 5, tx + 5, by - 58, 1, 5, 11);
    }
  }
  box(ctx, x, by, w, h, 34, wall, { tex, seed: 21 + lv });
  gableRoof(ctx, x, by - h, w, 34, dom ? 26 : 36, S.roof, 4);
  windowsRow(ctx, S, x - w / 2 + 6, x + w / 2 - 6, by - h * 0.55, lv === 1 ? 4 : 6, 7, 14);
  door(ctx, x, by, 16, 24, S.wood, ol(S.wall));
  if (!dom) {
    // bone trim along the eaves
    for (let i = 0; i < 6; i++) skull(ctx, x - w / 2 + 8 + i * ((w - 16) / 5), by - h - 2, 2.6, S.trim);
  }
  if (lv >= 2) {
    // central tower
    const tw = lv === 2 ? 30 : 34, th = lv === 2 ? 84 : 100;
    box(ctx, x + 6, by - h + 10, tw, th - h + 10, 24, wall, { tex, seed: 31 });
    const top = by - th;
    if (dom) {
      pyramidRoof(ctx, x + 6, top, tw, 24, lv === 2 ? 34 : 20, S.roof);
      if (lv === 3) {
        const t = roofOn(ctx, x + 6 + 12 * DX, top - 12, 16, 'dome', S.metal, 18, wall);
        flag(ctx, x + 6 + 12 * DX, t + 2, 16, S);
      } else flag(ctx, x + 6 + 12 * DX, top + 12 * DY - 34 + 2, 18, S);
    } else {
      pyramidRoof(ctx, x + 6, top, tw, 24, lv === 2 ? 56 : 70, S.roof);
      glow(ctx, x + 6, top - 20, 10, S.glow, 0.35);
    }
    archWindow(ctx, x + 6, top + 22, 9, 16, S.glow, ol(S.wall));
    if (dom) emblem(ctx, S, x + 6, top + 40, 5);
    else skull(ctx, x + 6, top + 40, 4, S.trim);
  }
  if (dom) {
    banner(ctx, x - w / 2 + 8, by - h + 4, 10, 22, S);
    banner(ctx, x + w / 2 - 18, by - h + 4, 10, 22, S);
  } else {
    flame(ctx, x - 16, by - 6, 10, S.glow);
    flame(ctx, x + 16, by - 6, 10, S.glow);
  }
}

function sylvanHall(ctx: Ctx, S: Style, rng: Rng, x: number, by: number, lv: number): void {
  ground(ctx, x, by, 120 + lv * 30);
  const tw = 30 + lv * 8, th = 90 + lv * 34;
  // great tree
  bigTreeTrunk(ctx, S, x, by, tw, th, rng);
  // branches
  ctx.strokeStyle = ol('#6b4f2e'); ctx.lineWidth = 7;
  for (const s of [-1, 1]) {
    ctx.beginPath(); ctx.moveTo(x + s * tw * 0.2, by - th * 0.9); ctx.quadraticCurveTo(x + s * tw * 0.8, by - th * 1.0, x + s * tw * 1.4, by - th * 1.08); ctx.stroke();
  }
  ctx.strokeStyle = '#6b4f2e'; ctx.lineWidth = 5;
  for (const s of [-1, 1]) {
    ctx.beginPath(); ctx.moveTo(x + s * tw * 0.2, by - th * 0.9); ctx.quadraticCurveTo(x + s * tw * 0.8, by - th * 1.0, x + s * tw * 1.4, by - th * 1.08); ctx.stroke();
  }
  canopy(ctx, x, by - th - 18 - lv * 4, 50 + lv * 18, 34 + lv * 10, lv >= 4 ? mix(S.foliage, '#7fbf4a', 0.3) : S.foliage, rng, lv >= 3 ? S.glow : null);
  // longhouse at the foot
  box(ctx, x - tw * 0.2, by, 76, 26, 26, S.wall, { tex: 'plank', seed: 5 });
  leafRoof(ctx, S, x - tw * 0.2, by - 26, 76, 26, 20, rng);
  door(ctx, x - tw * 0.2, by, 14, 20, '#5a3e22', ol(S.wall));
  rectWindow(ctx, x - tw * 0.2 - 24, by - 13, 7, 7, S.glow, ol(S.wall));
  rectWindow(ctx, x - tw * 0.2 + 24, by - 13, 7, 7, S.glow, ol(S.wall));
  banner(ctx, x - tw * 0.2 - 38, by - 28, 9, 20, S);
  // treehouses
  if (lv >= 2) treehouse(ctx, S, rng, x + tw * 0.45, by - th * 0.55, 38, 20);
  if (lv >= 3) {
    treehouse(ctx, S, rng, x - tw * 0.55, by - th * 0.78, 34, 18);
    // rope bridge
    ctx.strokeStyle = '#8a6a3a'; ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.moveTo(x - tw * 0.4, by - th * 0.78); ctx.quadraticCurveTo(x, by - th * 0.6, x + tw * 0.4, by - th * 0.56); ctx.stroke();
  }
  if (lv >= 4) {
    treehouse(ctx, S, rng, x + tw * 0.2, by - th * 0.98, 44, 24);
    for (let i = 0; i < 6; i++) lantern(ctx, x - 60 + i * 24, by - th * (0.45 + (i % 3) * 0.12), S.glow);
  }
  for (let i = 0; i < lv + 1; i++) lantern(ctx, x - tw * 0.5 - 6 + i * 14, by - 34, S.glow);
}

function treehouse(ctx: Ctx, S: Style, rng: Rng, x: number, y: number, w: number, h: number): void {
  // platform
  path(ctx, [[x - w * 0.7, y], [x + w * 0.7, y], [x + w * 0.7 + 10 * DX * 2, y + 10 * DY * 2], [x - w * 0.7 + 10 * DX * 2, y + 10 * DY * 2]]);
  fillGrad(ctx, '#a07a4a', '#6b4f2e', x, y - 8, x, y, ol('#8a6a3a'), 0.8);
  ctx.fillStyle = '#5a3e22'; ctx.fillRect(x - w * 0.7, y, w * 1.4, 3);
  // supports
  ctx.strokeStyle = '#5a3e22'; ctx.lineWidth = 2;
  ctx.beginPath(); ctx.moveTo(x - w * 0.5, y + 3); ctx.lineTo(x - w * 0.15, y + 18); ctx.moveTo(x + w * 0.5, y + 3); ctx.lineTo(x + w * 0.15, y + 18); ctx.stroke();
  box(ctx, x, y - 1, w, h, 18, S.wall, { tex: 'plank', seed: Math.round(x) });
  leafRoof(ctx, S, x, y - 1 - h, w, 18, 16, rng);
  rectWindow(ctx, x, y - h * 0.5, 7, 7, S.glow, ol(S.wall));
}

// ----- fortifications (wall line drawn by the scene; this is the keep / gate / tower set) ---------------------

/** Defensive wall segment across the scene (behind the town). */
export function wallLine(ctx: Ctx, S: Style, x0: number, x1: number, by: number, lv: number, rng: Rng): void {
  const h = 30 + lv * 4;
  if (S.f === 'sylvan') {
    // palisade of sharpened logs (+ thorn hedge at lv 2+)
    for (let x = x0; x < x1; x += 6.5) {
      const lh = h + rng.range(-3, 3);
      path(ctx, [[x, by], [x + 6, by], [x + 6, by - lh], [x + 3, by - lh - 6], [x, by - lh]]);
      fillGrad(ctx, shade('#8a6a44', 0.15), shade('#8a6a44', -0.3), x, 0, x + 6, 0, ol('#8a6a44'), 0.6);
    }
    ctx.strokeStyle = '#4a3420'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(x0, by - h * 0.35); ctx.lineTo(x1, by - h * 0.35); ctx.moveTo(x0, by - h * 0.7); ctx.lineTo(x1, by - h * 0.7); ctx.stroke();
    if (lv >= 2) {
      for (let x = x0; x < x1; x += 12) foliage(ctx, x, by - 4, 9, shade('#3f6a2e', rng.range(-0.1, 0.05)), rng, 4);
      ctx.strokeStyle = '#5a3a24'; ctx.lineWidth = 0.8;
      for (let x = x0; x < x1; x += 7) { ctx.beginPath(); ctx.moveTo(x, by - 8); ctx.lineTo(x + 3, by - 13); ctx.stroke(); }
    }
    return;
  }
  const dom = S.f === 'dominion';
  const wall = dom ? shade(S.wall, -0.06) : S.wallDark;
  path(ctx, [[x0, by], [x1, by], [x1, by - h], [x0, by - h]]);
  fillGrad(ctx, shade(wall, 0.1), shade(wall, -0.15), x0, by - h, x0, by, ol(wall));
  texture(ctx, 'stone', x0, by - h, x1 - x0, h, wall, 77);
  // walkway top
  path(ctx, [[x0, by - h], [x1, by - h], [x1 + 6, by - h - 4], [x0 + 6, by - h - 4]]);
  ctx.fillStyle = shade(wall, -0.25); ctx.fill();
  merlons(ctx, x0, x1, by - h - 3, 6, wall);
  if (!dom) {
    for (let x = x0 + 10; x < x1; x += 34) skull(ctx, x, by - h * 0.5, 3, S.trim);
    ctx.strokeStyle = S.trim; ctx.lineWidth = 1;
    for (let x = x0 + 4; x < x1; x += 9) { ctx.beginPath(); ctx.moveTo(x, by - h - 9); ctx.lineTo(x + 1.5, by - h - 15); ctx.stroke(); }
  }
}

/** Wall towers at lv >= 2 (drawn after the wall line). */
export function wallTowers(ctx: Ctx, S: Style, xs: number[], by: number, lv: number, rng: Rng): void {
  for (const x of xs) {
    if (S.f === 'sylvan') {
      // wooden watchtower
      ctx.strokeStyle = '#5a3e22'; ctx.lineWidth = 2.6;
      ctx.beginPath(); ctx.moveTo(x - 9, by); ctx.lineTo(x - 6, by - 52); ctx.moveTo(x + 9, by); ctx.lineTo(x + 6, by - 52);
      ctx.moveTo(x - 8, by - 15); ctx.lineTo(x + 8, by - 35); ctx.moveTo(x + 8, by - 15); ctx.lineTo(x - 8, by - 35); ctx.stroke();
      box(ctx, x, by - 50, 22, 14, 12, '#8a6a44', { tex: 'plank', seed: Math.round(x) });
      leafRoof(ctx, S, x, by - 64, 22, 12, 14, rng);
      continue;
    }
    const dom = S.f === 'dominion';
    const t = tower(ctx, x, by + 2, 13, 58 + lv * 4, dom ? S.wall : S.wallDark, dom ? 'cone' : 'spike', S.roof, dom ? 30 : 42, 'stone', Math.round(x));
    archWindow(ctx, x - 2, by - 36, 4.5, 9, dom ? null : S.glow, ol(S.wall));
    if (dom) flag(ctx, x, t + 1, 14, S);
  }
}

/** Gatehouse in the wall line. */
export function gatehouse(ctx: Ctx, S: Style, x: number, by: number, lv: number, rng: Rng): void {
  if (S.f === 'sylvan') {
    for (const s of [-1, 1]) {
      ctx.save();
      wallTowers(ctx, S, [x + s * 20], by, lv, rng);
      ctx.restore();
    }
    // gate of woven branches
    path(ctx, [[x - 13, by], [x + 13, by], [x + 13, by - 30], [x, by - 38], [x - 13, by - 30]]);
    fillGrad(ctx, '#7a5a34', '#4a3420', x - 13, 0, x + 13, 0, ol('#7a5a34'), 1);
    ctx.strokeStyle = '#3a2a18'; ctx.lineWidth = 0.8;
    for (let i = -2; i <= 2; i++) { ctx.beginPath(); ctx.moveTo(x + i * 5, by); ctx.lineTo(x + i * 5, by - 32 + Math.abs(i) * 2); ctx.stroke(); }
    return;
  }
  const dom = S.f === 'dominion';
  const wall = dom ? S.wall : S.wallDark;
  for (const s of [-1, 1]) {
    const t = tower(ctx, x + s * 22, by + 2, 12, 64, wall, dom ? 'crenel' : 'spike', S.roof, dom ? 0 : 36, 'stone', 40 + s);
    if (dom) flag(ctx, x + s * 22, t, 16, S, s < 0);
  }
  box(ctx, x, by, 36, 52, 16, wall, { tex: 'stone', seed: 41 });
  merlons(ctx, x - 18, x + 18, by - 52, 5, wall);
  // gate arch with portcullis
  ctx.beginPath(); ctx.moveTo(x - 10, by); ctx.lineTo(x - 10, by - 22); ctx.arc(x, by - 22, 10, Math.PI, 0); ctx.lineTo(x + 10, by); ctx.closePath();
  ctx.fillStyle = '#1e1414'; ctx.fill();
  ctx.strokeStyle = ol(wall); ctx.lineWidth = 1.2; ctx.stroke();
  ctx.strokeStyle = dom ? '#6a6a70' : '#3a3036'; ctx.lineWidth = 1.1;
  for (let i = -2; i <= 2; i++) { ctx.beginPath(); ctx.moveTo(x + i * 4, by - 29 + Math.abs(i) * 1.2); ctx.lineTo(x + i * 4, by - 6); ctx.stroke(); }
  for (let j = 0; j < 4; j++) { ctx.beginPath(); ctx.moveTo(x - 9.5, by - 26 + j * 6); ctx.lineTo(x + 9.5, by - 26 + j * 6); ctx.stroke(); }
  if (dom) banner(ctx, x - 6, by - 48, 12, 16, S);
  else { skull(ctx, x, by - 40, 5, S.trim); flame(ctx, x - 16, by - 50, 8, S.glow); flame(ctx, x + 16, by - 50, 8, S.glow); }
}

/** The keep / bastion that appears at fort level 3 (and the citadel tower at 2). */
function fortKeep(ctx: Ctx, S: Style, rng: Rng, x: number, by: number, lv: number): void {
  if (lv < 2) return;
  ground(ctx, x, by, 120);
  if (S.f === 'sylvan') {
    // Grove Bastion: an ancient fortified tree
    const tw = lv === 3 ? 50 : 36, th = lv === 3 ? 150 : 100;
    bigTreeTrunk(ctx, S, x, by, tw, th, rng);
    canopy(ctx, x, by - th - 20, lv === 3 ? 74 : 54, lv === 3 ? 42 : 32, shade(S.foliage, -0.05), rng);
    // fortified platforms with palisades
    for (const [py, pw] of (lv === 3 ? [[0.45, 70], [0.8, 56]] : [[0.6, 54]]) as [number, number][]) {
      const y = by - th * py;
      path(ctx, [[x - pw / 2, y], [x + pw / 2, y], [x + pw / 2 + 8, y - 5], [x - pw / 2 + 8, y - 5]]);
      ctx.fillStyle = '#7a5a34'; ctx.fill();
      for (let px = x - pw / 2; px < x + pw / 2; px += 5) {
        path(ctx, [[px, y], [px + 4.5, y], [px + 4.5, y - 10], [px + 2.2, y - 13], [px, y - 10]]);
        fillGrad(ctx, '#9a7a50', '#5a4028', px, 0, px + 4.5, 0, ol('#8a6a44'), 0.5);
      }
    }
    flag(ctx, x + 6, by - th * 0.8 - 12, 22, S);
    return;
  }
  const dom = S.f === 'dominion';
  const wall = dom ? S.wall : S.wallDark;
  if (lv === 2) {
    const t = tower(ctx, x, by, 22, 110, wall, dom ? 'cone' : 'spike', S.roof, dom ? 50 : 76, 'stone', 51);
    windowsRow(ctx, S, x - 10, x + 10, by - 74, 2, 5, 11);
    if (dom) flag(ctx, x, t + 1, 22, S);
    else glow(ctx, x, by - 80, 18, S.glow, 0.35);
    return;
  }
  // castle keep: square keep + corner towers
  for (const s of [-1, 1]) {
    const tx = x + s * 40;
    const t = tower(ctx, tx, by, 15, 112, wall, dom ? 'cone' : 'spike', S.roof, dom ? 50 : 72, 'stone', 60 + s);
    if (dom) flag(ctx, tx, t + 1, 20, S, s < 0);
    archWindow(ctx, tx - 2, by - 80, 5, 10, dom ? null : S.glow, ol(S.wall));
  }
  box(ctx, x, by, 66, 120, 34, wall, { tex: 'stone', seed: 71 });
  merlons(ctx, x - 33, x + 33, by - 120, 6, wall);
  const t2 = tower(ctx, x + 8, by - 120, 18, 36, wall, dom ? 'cone' : 'spike', S.roof, dom ? 46 : 80, 'stone', 72);
  if (dom) flag(ctx, x + 8, t2 + 1, 26, S);
  else { glow(ctx, x + 8, by - 150, 24, S.glow, 0.45); chimneySmoke(ctx, x + 8, t2 - 4, true); }
  windowsRow(ctx, S, x - 26, x + 26, by - 92, 3, 7, 14);
  windowsRow(ctx, S, x - 26, x + 26, by - 56, 3, 7, 14);
  if (dom) banner(ctx, x - 7, by - 40, 14, 30, S);
  else skull(ctx, x, by - 30, 7, S.trim);
}

// ----- tavern ------------------------------------------------------------------------------------------------

function tavern(ctx: Ctx, S: Style, rng: Rng, x: number, by: number): void {
  ground(ctx, x, by, 100);
  if (S.f === 'sylvan') {
    // a great hollow stump with a round door and a mushroom roof
    const w = 64, h = 48;
    bigTreeTrunk(ctx, S, x, by, w, h, rng);
    ctx.beginPath(); ctx.ellipse(x, by - h, w * 0.32, 6, 0, 0, Math.PI * 2);
    ctx.fillStyle = '#c9a774'; ctx.fill(); ctx.strokeStyle = ol('#c9a774'); ctx.lineWidth = 0.8; ctx.stroke();
    // mushroom cap roof
    ctx.beginPath(); ctx.ellipse(x + 2, by - h - 8, w * 0.62, 20, 0, Math.PI, 0);
    ctx.quadraticCurveTo(x + 2, by - h - 2, x + 2 - w * 0.62, by - h - 8);
    fillGrad(ctx, '#d0603a', '#8a3020', x - w * 0.6, by - h - 28, x + w * 0.6, by - h, ol('#b04a2a'), 1);
    ctx.fillStyle = '#f4ecd8';
    for (const [dx, dy, r] of [[-18, -18, 4], [4, -24, 5], [22, -14, 3.5], [-4, -12, 3]] as const) { ctx.beginPath(); ctx.ellipse(x + dx, by - h + dy, r, r * 0.6, 0, 0, Math.PI * 2); ctx.fill(); }
    // round door + windows
    ctx.beginPath(); ctx.arc(x, by - 10, 10, Math.PI, 0); ctx.lineTo(x + 10, by); ctx.lineTo(x - 10, by); ctx.closePath();
    fillGrad(ctx, '#5a8a3a', '#355a22', x - 10, by - 20, x + 10, by, ol('#5a8a3a'), 1.1);
    ctx.fillStyle = '#e8c547'; ctx.beginPath(); ctx.arc(x + 4, by - 9, 1.2, 0, Math.PI * 2); ctx.fill();
    rectWindow(ctx, x - 20, by - 30, 8, 8, S.glow, '#4a3420');
    rectWindow(ctx, x + 20, by - 26, 8, 8, S.glow, '#4a3420');
    lantern(ctx, x - 14, by - 22, S.glow);
    lantern(ctx, x + 14, by - 22, S.glow);
    sign(ctx, S, x + w * 0.5 + 6, by - 30, 'mug');
    barrels(ctx, x - w * 0.55, by, 2);
    return;
  }
  const dom = S.f === 'dominion';
  const w = 74, h = 44;
  const plaster = dom ? '#f2e8d2' : '#5a4e58';
  box(ctx, x, by, w, h, 30, plaster, { tex: 'none' });
  // timber framing
  ctx.strokeStyle = dom ? '#6a4628' : '#2a1e22'; ctx.lineWidth = 2.2;
  const x0 = x - w / 2, x1 = x + w / 2;
  ctx.beginPath();
  ctx.moveTo(x0 + 1, by - h * 0.5); ctx.lineTo(x1 - 1, by - h * 0.5);
  for (let i = 0; i <= 4; i++) { const bx = x0 + 1 + (i / 4) * (w - 2); ctx.moveTo(bx, by - h + 1); ctx.lineTo(bx, by); }
  ctx.moveTo(x0 + 1, by - h + 1); ctx.lineTo(x0 + w / 4, by - h * 0.5);
  ctx.moveTo(x1 - 1, by - h + 1); ctx.lineTo(x1 - w / 4, by - h * 0.5);
  ctx.stroke();
  const roof = dom ? S.roofAlt : S.roof;
  gableRoof(ctx, x, by - h, w, 30, 26, roof, 5);
  // chimney
  box(ctx, x + w * 0.3, by - h - 18, 8, 16, 6, dom ? '#a85a40' : '#3a3036', { tex: 'brick', seed: 3 });
  chimneySmoke(ctx, x + w * 0.3 + 2, by - h - 38, !dom);
  rectWindow(ctx, x - 22, by - h * 0.74, 9, 8, S.glow, ol(plaster));
  rectWindow(ctx, x + 22, by - h * 0.74, 9, 8, S.glow, ol(plaster));
  rectWindow(ctx, x - 22, by - h * 0.25, 9, 8, S.glow, ol(plaster));
  door(ctx, x + 6, by, 13, 19, S.wood, ol(plaster));
  sign(ctx, S, x1 + 4, by - h * 0.62, dom ? 'mug' : 'skull');
  barrels(ctx, x0 - 8, by, 2);
  if (!dom) lantern(ctx, x - 6, by - 26, '#9fe08a');
}

function sign(ctx: Ctx, S: Style, x: number, y: number, kind: 'mug' | 'skull'): void {
  ctx.strokeStyle = '#3a2a1a'; ctx.lineWidth = 1.4;
  ctx.beginPath(); ctx.moveTo(x - 6, y); ctx.lineTo(x + 10, y); ctx.moveTo(x + 2, y); ctx.lineTo(x + 2, y + 3); ctx.moveTo(x + 8, y); ctx.lineTo(x + 8, y + 3); ctx.stroke();
  path(ctx, [[x, y + 3], [x + 11, y + 3], [x + 11, y + 13], [x, y + 13]]);
  fillGrad(ctx, '#a07a4a', '#6a4a2a', x, y + 3, x + 11, y + 13, ol('#8a6a3a'), 0.8);
  if (kind === 'mug') {
    ctx.fillStyle = S.f === 'sylvan' ? '#c9e27a' : '#e8c547';
    ctx.fillRect(x + 3, y + 5.5, 4, 5.5);
    ctx.strokeStyle = ctx.fillStyle; ctx.lineWidth = 0.9;
    ctx.beginPath(); ctx.arc(x + 7.5, y + 8, 1.6, -Math.PI / 2, Math.PI / 2); ctx.stroke();
  } else skull(ctx, x + 5.5, y + 8, 2.6, S.trim);
}

function barrels(ctx: Ctx, x: number, by: number, n: number): void {
  for (let i = 0; i < n; i++) {
    const bx = x + i * 9, bh = 10;
    ctx.beginPath(); ctx.ellipse(bx, by - bh, 4, 1.6, 0, 0, Math.PI * 2);
    ctx.moveTo(bx - 4, by - bh);
    ctx.quadraticCurveTo(bx - 5.2, by - bh / 2, bx - 4, by);
    ctx.lineTo(bx + 4, by);
    ctx.quadraticCurveTo(bx + 5.2, by - bh / 2, bx + 4, by - bh);
    fillGrad(ctx, '#a07040', '#5a3a1e', bx - 5, 0, bx + 5, 0, ol('#8a5a30'), 0.7);
    ctx.strokeStyle = '#4a4040'; ctx.lineWidth = 0.8;
    ctx.beginPath(); ctx.moveTo(bx - 4.6, by - bh * 0.3); ctx.lineTo(bx + 4.6, by - bh * 0.3); ctx.moveTo(bx - 4.6, by - bh * 0.72); ctx.lineTo(bx + 4.6, by - bh * 0.72); ctx.stroke();
  }
}

// ----- market ------------------------------------------------------------------------------------------------

function market(ctx: Ctx, S: Style, rng: Rng, x: number, by: number): void {
  ground(ctx, x, by, 110);
  const cols: [string, string][] = S.f === 'dominion' ? [[S.roof, '#f5f0e1'], ['#b8483a', '#f5f0e1'], [S.metal, '#f5f0e1']]
    : S.f === 'sylvan' ? [['#3f7d3a', '#e8f0c0'], ['#a8742e', '#f2e2b0'], ['#7aa83e', '#f2f0d0']]
    : [['#5a3f73', '#cfc6b0'], ['#8a2e2e', '#cfc6b0'], ['#3a3044', '#ff9a5e']];
  const stalls: [number, number][] = [[-38, -6], [0, 4], [38, -4]];
  stalls.sort((a, b) => a[1] - b[1]);
  stalls.forEach(([dx, dy], i) => {
    const sx = x + dx, sy = by + dy;
    const [c1, c2] = cols[i % cols.length];
    // counter with goods
    box(ctx, sx, sy, 30, 11, 12, S.f === 'covenant' ? '#4a3a36' : '#9a7448', { tex: 'plank', seed: i + 3 });
    const goods = ['#e0a030', '#c03a2a', '#7aa83e', '#d8c8a0', '#8a5ab8'];
    for (let g = 0; g < 5; g++) {
      ctx.beginPath(); ctx.ellipse(sx - 11 + g * 5.5, sy - 12, 2.6, 1.8, 0, 0, Math.PI * 2);
      ctx.fillStyle = goods[(g + i) % goods.length]; ctx.fill();
      ctx.strokeStyle = 'rgba(40,20,10,0.5)'; ctx.lineWidth = 0.5; ctx.stroke();
    }
    // poles
    ctx.strokeStyle = '#4a3420'; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(sx - 15, sy); ctx.lineTo(sx - 15, sy - 30); ctx.moveTo(sx + 15, sy); ctx.lineTo(sx + 15, sy - 30); ctx.stroke();
    // striped awning
    const ax0 = sx - 18, ax1 = sx + 18, ay = sy - 30;
    const stripes = 6;
    for (let k = 0; k < stripes; k++) {
      const u0 = k / stripes, u1 = (k + 1) / stripes;
      path(ctx, [[ax0 + (ax1 - ax0) * u0, ay], [ax0 + (ax1 - ax0) * u1, ay], [ax0 + (ax1 - ax0) * u1 + 7, ay - 9], [ax0 + (ax1 - ax0) * u0 + 7, ay - 9]]);
      ctx.fillStyle = k % 2 ? c2 : c1; ctx.fill();
    }
    path(ctx, [[ax0, ay], [ax1, ay], [ax1 + 7, ay - 9], [ax0 + 7, ay - 9]]);
    const g = ctx.createLinearGradient(0, ay - 9, 0, ay);
    g.addColorStop(0, 'rgba(255,255,255,0.2)'); g.addColorStop(1, 'rgba(0,0,0,0.2)');
    ctx.fillStyle = g; ctx.fill();
    ctx.strokeStyle = ol(c1); ctx.lineWidth = 0.8; ctx.stroke();
    // scalloped valance
    for (let k = 0; k < stripes; k++) {
      const vx = ax0 + ((k + 0.5) / stripes) * (ax1 - ax0);
      ctx.beginPath(); ctx.arc(vx, ay, (ax1 - ax0) / stripes / 2, 0, Math.PI);
      ctx.fillStyle = k % 2 ? c2 : c1; ctx.fill();
      ctx.strokeStyle = ol(c1); ctx.lineWidth = 0.5; ctx.stroke();
    }
  });
  // crates and sacks
  for (let i = 0; i < 3; i++) {
    const cx = x - 58 + i * 7, cy = by + 6 - (i === 1 ? 6 : 0);
    box(ctx, cx, cy, 8, 7, 6, '#a07a4a', { tex: 'plank', seed: 9 + i });
  }
  for (let i = 0; i < 2; i++) {
    const sx = x + 58 + i * 8, sy = by + 6;
    ctx.beginPath(); ctx.ellipse(sx, sy - 5, 4, 5.5, 0, 0, Math.PI * 2);
    fillGrad(ctx, '#e8d8b0', '#a8946a', sx - 4, sy - 10, sx + 4, sy, ol('#c8b890'), 0.7);
  }
  barrels(ctx, x + 50, by - 6, 1);
  void rng;
}

// ----- treasury ----------------------------------------------------------------------------------------------

function treasury(ctx: Ctx, S: Style, rng: Rng, x: number, by: number): void {
  ground(ctx, x, by, 70);
  if (S.f === 'sylvan') {
    // hollow tree heart full of aether crystals
    bigTreeTrunk(ctx, S, x, by, 40, 60, rng);
    canopy(ctx, x, by - 74, 38, 22, S.foliage, rng);
    ctx.beginPath(); ctx.ellipse(x, by - 22, 9, 15, 0, 0, Math.PI * 2);
    ctx.fillStyle = '#20140c'; ctx.fill();
    for (let i = 0; i < 4; i++) crystal(ctx, x - 5 + i * 3.4, by - 10, 10 + (i % 2) * 6, 3, '#7fd8ff');
    glow(ctx, x, by - 20, 24, '#9fe8ff', 0.5);
    return;
  }
  const dom = S.f === 'dominion';
  box(ctx, x, by, 54, 36, 30, dom ? S.wall : S.wallDark, { tex: dom ? 'stone' : 'brick', seed: 13 });
  // columns
  for (let i = 0; i < 4; i++) {
    const cx = x - 21 + i * 14;
    path(ctx, [[cx - 2.6, by], [cx + 2.6, by], [cx + 2.2, by - 30], [cx - 2.2, by - 30]]);
    fillGrad(ctx, shade(S.accent, 0.1), shade(S.accent, -0.35), cx - 3, 0, cx + 3, 0, ol(S.accent), 0.7);
  }
  path(ctx, [[x - 30, by - 30], [x + 30, by - 30], [x + 30, by - 36], [x - 30, by - 36]]);
  fillGrad(ctx, S.trim, shade(S.trim, -0.25), 0, by - 36, 0, by - 30, ol(S.trim), 0.8);
  // vault door
  path(ctx, [[x - 7, by], [x + 7, by], [x + 7, by - 20], [x - 7, by - 20]]);
  fillGrad(ctx, dom ? '#c9a24a' : '#6a5a72', dom ? '#7a5a1e' : '#3a2e44', x - 7, by - 20, x + 7, by, ol('#8a6a2a'), 1);
  ctx.beginPath(); ctx.arc(x, by - 10, 4, 0, Math.PI * 2); ctx.strokeStyle = dom ? '#fff0b0' : '#b89ad8'; ctx.lineWidth = 1; ctx.stroke();
  // dome
  const t = roofOn(ctx, x + 8, by - 36, 22, 'dome', dom ? S.metal : '#6a4a8a', 22, S.wall);
  if (dom) {
    ctx.fillStyle = S.metal; ctx.fillRect(x + 7, t - 8, 2, 8);
    glow(ctx, x + 8, t - 8, 12, '#fff3a0', 0.5);
    // gold coins pile
    for (let i = 0; i < 7; i++) {
      ctx.beginPath(); ctx.ellipse(x + 30 + (i % 4) * 3.5, by - 1.5 - Math.floor(i / 4) * 2.5, 2.2, 1.2, 0, 0, Math.PI * 2);
      ctx.fillStyle = '#f0c840'; ctx.fill(); ctx.strokeStyle = '#8a6a1e'; ctx.lineWidth = 0.5; ctx.stroke();
    }
  } else {
    for (let i = 0; i < 3; i++) crystal(ctx, x + 6 + i * 4, t + 6, 10 + i * 3, 3, '#b07ae8');
    glow(ctx, x + 10, t, 20, '#c08aff', 0.45);
  }
}

function crystal(ctx: Ctx, x: number, by: number, h: number, w: number, c: string): void {
  path(ctx, [[x - w, by], [x - w * 0.8, by - h * 0.7], [x, by - h], [x + w * 0.8, by - h * 0.7], [x + w, by]]);
  fillGrad(ctx, shade(c, 0.45), shade(c, -0.35), x - w, by - h, x + w, by, ol(c), 0.6);
  ctx.beginPath(); ctx.moveTo(x, by - h); ctx.lineTo(x - w * 0.15, by);
  ctx.strokeStyle = 'rgba(255,255,255,0.6)'; ctx.lineWidth = 0.6; ctx.stroke();
}

// ----- mage guild --------------------------------------------------------------------------------------------

function guild(ctx: Ctx, S: Style, rng: Rng, x: number, by: number, lv: number): void {
  ground(ctx, x, by, 80 + lv * 10);
  if (S.f === 'sylvan') {
    // druid circle: standing stones around a glowing tree that grows with each tier
    const th = 50 + lv * 34;
    const stones = 5 + lv;
    const behind: [number, number][] = [], front: [number, number][] = [];
    for (let i = 0; i < stones; i++) {
      const a = (i / stones) * Math.PI * 2;
      (Math.sin(a) < 0 ? behind : front).push([x + Math.cos(a) * (30 + lv * 6), by - 6 + Math.sin(a) * 9]);
    }
    const stone = (sx: number, sy: number, i: number) => {
      const sh = 16 + lv * 4 + (i % 2) * 4;
      path(ctx, [[sx - 4, sy], [sx + 4, sy], [sx + 3, sy - sh], [sx, sy - sh - 3], [sx - 3.5, sy - sh]]);
      fillGrad(ctx, '#a8a8a0', '#5e5e58', sx - 4, 0, sx + 4, 0, ol('#888880'), 0.8);
      ctx.strokeStyle = S.glow; ctx.lineWidth = 0.9;
      ctx.beginPath(); ctx.moveTo(sx - 1, sy - sh * 0.7); ctx.lineTo(sx + 1, sy - sh * 0.55); ctx.lineTo(sx - 1, sy - sh * 0.4); ctx.stroke();
      glow(ctx, sx, sy - sh * 0.55, 6, S.glow, 0.35);
    };
    behind.forEach(([sx, sy], i) => stone(sx, sy, i));
    bigTreeTrunk(ctx, S, x, by - 4, 16 + lv * 5, th, rng);
    canopy(ctx, x, by - th - 12, 26 + lv * 10, 18 + lv * 6, mix(S.foliage, '#9fd860', 0.35), rng, S.glow);
    glow(ctx, x, by - th * 0.5, 30 + lv * 10, '#e8ff9a', 0.25);
    if (lv >= 3) for (let i = 0; i < 6; i++) glow(ctx, x - 30 + rng.next() * 60, by - th * (0.3 + rng.next() * 0.9), 4, '#fff8c0', 0.8);
    front.forEach(([sx, sy], i) => stone(sx, sy, i + 3));
    return;
  }
  const dom = S.f === 'dominion';
  const wall = dom ? S.wall : S.wallDark;
  // side chapel
  box(ctx, x - 26, by, 34, 28, 20, wall, { tex: dom ? 'stone' : 'brick', seed: 81 });
  gableRoof(ctx, x - 26, by - 28, 34, 20, dom ? 18 : 24, S.roof, 3);
  archWindow(ctx, x - 26, by - 14, 6, 12, S.glow, ol(S.wall));
  // tower sections, one per tier
  let base = by, r = 18;
  let top = by;
  for (let i = 0; i < lv; i++) {
    const h = i === 0 ? 62 : 46;
    tower(ctx, x + 8, base, r, h, wall, 'flat', S.roof, 0, 'stone', 90 + i);
    top = base - h;
    archWindow(ctx, x + 6, base - h * 0.55, 6, 13, dom ? S.glow : '#b07ae8', ol(S.wall));
    // ledge
    ctx.beginPath(); ctx.ellipse(x + 8, top, r + 2.5, (r + 2.5) * 0.3, 0, 0, Math.PI * 2);
    fillGrad(ctx, shade(S.trim, 0.1), shade(S.trim, -0.3), x - r, top - 3, x + r, top + 3, ol(S.trim), 0.8);
    base = top;
    r -= 3.5;
  }
  if (dom) {
    const t = roofOn(ctx, x + 8, top, r + 2, 'cone', S.roof, 26 + lv * 8, wall);
    ctx.fillStyle = S.metal; ctx.fillRect(x + 7, t - 10, 2, 10);
    emblem(ctx, S, x + 8, t - 14, 4 + lv);
    glow(ctx, x + 8, t - 14, 12 + lv * 5, '#fff3a0', 0.45);
  } else {
    const t = roofOn(ctx, x + 8, top, r + 2, 'spike', S.roof, 34 + lv * 12, wall);
    // floating hex orb
    const oy = t - 14 - lv * 2;
    glow(ctx, x + 8, oy, 14 + lv * 6, '#b07ae8', 0.55);
    ctx.beginPath(); ctx.arc(x + 8, oy, 3 + lv, 0, Math.PI * 2);
    fillGrad(ctx, '#f0d8ff', '#7a3ac8', x + 4, oy - 4, x + 12, oy + 4, '#4a2a6a', 0.7);
    if (lv >= 2) { ctx.strokeStyle = rgba(S.glow, 0.8); ctx.lineWidth = 1; ctx.beginPath(); ctx.ellipse(x + 8, oy, 8 + lv * 2, 2.5, -0.2, 0, Math.PI * 2); ctx.stroke(); }
  }
}

// ----- dwellings ---------------------------------------------------------------------------------------------

function dwelling(ctx: Ctx, S: Style, rng: Rng, x: number, by: number, tier: number): void {
  if (S.f === 'dominion') dominionDwelling(ctx, S, rng, x, by, tier);
  else if (S.f === 'sylvan') sylvanDwelling(ctx, S, rng, x, by, tier);
  else covenantDwelling(ctx, S, rng, x, by, tier);
}

function weaponRack(ctx: Ctx, x: number, by: number): void {
  ctx.strokeStyle = '#5a3e22'; ctx.lineWidth = 1.4;
  ctx.beginPath(); ctx.moveTo(x - 8, by); ctx.lineTo(x - 8, by - 12); ctx.moveTo(x + 8, by); ctx.lineTo(x + 8, by - 12); ctx.moveTo(x - 9, by - 9); ctx.lineTo(x + 9, by - 9); ctx.stroke();
  ctx.strokeStyle = '#8a6a44'; ctx.lineWidth = 1;
  for (let i = 0; i < 4; i++) {
    ctx.beginPath(); ctx.moveTo(x - 6 + i * 4, by); ctx.lineTo(x - 5 + i * 4, by - 22); ctx.stroke();
    ctx.fillStyle = '#c8ccd4';
    path(ctx, [[x - 6 + i * 4, by - 22], [x - 4 + i * 4, by - 22], [x - 5 + i * 4, by - 27]]); ctx.fill();
  }
}

function target(ctx: Ctx, x: number, by: number): void {
  ctx.strokeStyle = '#5a3e22'; ctx.lineWidth = 1.4;
  ctx.beginPath(); ctx.moveTo(x - 5, by); ctx.lineTo(x, by - 14); ctx.lineTo(x + 5, by); ctx.stroke();
  const cs = ['#f2ead8', '#c0302a', '#f2ead8', '#e8c547'];
  cs.forEach((c, i) => { ctx.beginPath(); ctx.ellipse(x, by - 16, 8 - i * 2, 9 - i * 2.2, 0, 0, Math.PI * 2); ctx.fillStyle = c; ctx.fill(); });
  ctx.strokeStyle = '#5a3a24'; ctx.lineWidth = 0.6; ctx.beginPath(); ctx.ellipse(x, by - 16, 8, 9, 0, 0, Math.PI * 2); ctx.stroke();
  ctx.strokeStyle = '#4a3020'; ctx.lineWidth = 0.8; ctx.beginPath(); ctx.moveTo(x + 1, by - 17); ctx.lineTo(x + 9, by - 21); ctx.stroke();
}

function fence(ctx: Ctx, x0: number, x1: number, by: number, c = '#8a6a44'): void {
  ctx.strokeStyle = ol(c); ctx.lineWidth = 2.6;
  ctx.beginPath(); ctx.moveTo(x0, by - 6); ctx.lineTo(x1, by - 6); ctx.moveTo(x0, by - 11); ctx.lineTo(x1, by - 11); ctx.stroke();
  ctx.strokeStyle = c; ctx.lineWidth = 1.6;
  ctx.beginPath(); ctx.moveTo(x0, by - 6); ctx.lineTo(x1, by - 6); ctx.moveTo(x0, by - 11); ctx.lineTo(x1, by - 11); ctx.stroke();
  for (let x = x0; x <= x1; x += 10) {
    path(ctx, [[x - 1.5, by], [x + 1.5, by], [x + 1.5, by - 14], [x, by - 15.5], [x - 1.5, by - 14]]);
    fillGrad(ctx, shade(c, 0.15), shade(c, -0.3), x - 1.5, 0, x + 1.5, 0, ol(c), 0.6);
  }
}

function dominionDwelling(ctx: Ctx, S: Style, _rng: Rng, x: number, by: number, tier: number): void {
  const wall = S.wall;
  switch (tier) {
    case 1: { // Militia Barracks
      ground(ctx, x, by, 90);
      box(ctx, x, by, 78, 26, 26, wall, { tex: 'stone', seed: 101 });
      gableRoof(ctx, x, by - 26, 78, 26, 18, S.roofAlt, 4);
      windowsRow(ctx, S, x - 34, x + 34, by - 15, 4, 5, 9);
      door(ctx, x + 4, by, 11, 17, S.wood, ol(wall));
      weaponRack(ctx, x - 50, by + 2);
      flag(ctx, x + 44, by, 40, S);
      break;
    }
    case 2: { // Archery Range
      ground(ctx, x, by, 90);
      box(ctx, x - 18, by, 36, 22, 20, wall, { tex: 'stone', seed: 102 });
      gableRoof(ctx, x - 18, by - 22, 36, 20, 16, S.roof, 3);
      door(ctx, x - 18, by, 9, 14, S.wood, ol(wall));
      fence(ctx, x + 6, x + 54, by + 2);
      target(ctx, x + 24, by - 1);
      target(ctx, x + 44, by + 1);
      break;
    }
    case 3: { // Warden Hall
      ground(ctx, x, by, 90);
      tower(ctx, x - 30, by, 11, 54, wall, 'crenel', S.roof, 0, 'stone', 103);
      box(ctx, x, by, 60, 38, 28, wall, { tex: 'stone', seed: 104 });
      merlons(ctx, x - 30, x + 30, by - 38, 5, wall);
      door(ctx, x, by, 14, 22, S.wood, ol(wall));
      // shields on the facade
      for (let i = 0; i < 3; i++) {
        const sx = x - 20 + i * 20, sy = by - 28;
        ctx.beginPath(); ctx.moveTo(sx - 5, sy - 5); ctx.lineTo(sx + 5, sy - 5); ctx.lineTo(sx + 5, sy + 1); ctx.quadraticCurveTo(sx, sy + 7, sx - 5, sy + 1); ctx.closePath();
        fillGrad(ctx, shade(S.banner, 0.2), shade(S.banner, -0.3), sx - 5, sy - 5, sx + 5, sy + 5, ol(S.banner), 0.8);
        emblem(ctx, S, sx, sy - 0.5, 2.2);
      }
      break;
    }
    case 4: { // Lancer Stables
      ground(ctx, x, by, 100);
      box(ctx, x, by, 84, 26, 30, '#c8a87a', { tex: 'plank', seed: 105 });
      gableRoof(ctx, x, by - 26, 84, 30, 18, S.roofAlt, 4);
      for (let i = 0; i < 4; i++) {
        const sx = x - 30 + i * 20;
        path(ctx, [[sx - 6, by - 4], [sx + 6, by - 4], [sx + 6, by - 20], [sx - 6, by - 20]]);
        ctx.fillStyle = '#2a1e18'; ctx.fill();
        // horse head looking out
        ctx.fillStyle = i % 2 ? '#e9e3d8' : '#8a6a4a';
        ctx.beginPath(); ctx.ellipse(sx + 1, by - 13, 3, 5, 0.4, 0, Math.PI * 2); ctx.fill();
        ctx.fillStyle = '#5a4030'; ctx.fillRect(sx - 6, by - 10, 12, 6);
      }
      fence(ctx, x - 60, x - 44, by + 4);
      banner(ctx, x + 32, by - 24, 8, 16, S);
      break;
    }
    case 5: { // Temple of Dawn
      ground(ctx, x, by, 100);
      // stepped base
      box(ctx, x, by, 82, 6, 34, S.trim, { tex: 'none' });
      box(ctx, x, by - 6, 70, 40, 30, S.accent, { tex: 'none' });
      for (let i = 0; i < 6; i++) {
        const cx = x - 30 + i * 12;
        path(ctx, [[cx - 3, by - 6], [cx + 3, by - 6], [cx + 2.5, by - 44], [cx - 2.5, by - 44]]);
        fillGrad(ctx, '#ffffff', '#c8bea4', cx - 3, 0, cx + 3, 0, ol(S.accent), 0.7);
      }
      path(ctx, [[x - 38, by - 44], [x + 38, by - 44], [x + 38, by - 49], [x - 38, by - 49]]);
      fillGrad(ctx, S.metal, shade(S.metal, -0.3), 0, by - 49, 0, by - 44, ol(S.metal), 0.8);
      const t = roofOn(ctx, x + 8, by - 49, 30, 'dome', S.metal, 30, S.accent);
      emblem(ctx, S, x + 8, t - 8, 6);
      glow(ctx, x + 8, t - 8, 30, '#fff3a0', 0.45);
      break;
    }
    case 6: { // Aerie Tower
      ground(ctx, x, by, 70);
      const t = tower(ctx, x, by, 15, 120, wall, 'flat', S.roof, 0, 'stone', 106);
      // landing platform with a nest
      path(ctx, [[x - 26, t + 4], [x + 22, t + 4], [x + 30, t - 2], [x - 18, t - 2]]);
      fillGrad(ctx, '#a07a4a', '#6a4a2a', x, t - 2, x, t + 4, ol('#8a6a44'), 0.8);
      ctx.beginPath(); ctx.ellipse(x + 2, t - 3, 14, 4.5, 0, 0, Math.PI * 2);
      fillGrad(ctx, '#b08a50', '#6a4a24', x - 14, t - 7, x + 14, t + 1, ol('#8a6a3a'), 0.8);
      ctx.strokeStyle = '#5a3a20'; ctx.lineWidth = 0.6;
      for (let i = 0; i < 8; i++) { ctx.beginPath(); ctx.moveTo(x - 12 + i * 3, t - 6); ctx.lineTo(x - 9 + i * 3, t); ctx.stroke(); }
      // a perched hawk silhouette
      ctx.fillStyle = '#6b4a2a';
      ctx.beginPath(); ctx.ellipse(x + 4, t - 10, 4, 6, 0.2, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#f6f0e2'; ctx.beginPath(); ctx.arc(x + 6, t - 16, 2.6, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#e8b830'; path(ctx, [[x + 8, t - 17], [x + 11, t - 16], [x + 8, t - 15]]); ctx.fill();
      windowsRow(ctx, S, x - 6, x + 6, by - 40, 1, 5, 11);
      windowsRow(ctx, S, x - 6, x + 6, by - 80, 1, 5, 11);
      flag(ctx, x - 20, t, 22, S, true);
      break;
    }
    default: { // Sunforge
      ground(ctx, x, by, 120);
      box(ctx, x, by, 90, 44, 34, shade(wall, -0.1), { tex: 'stone', seed: 107 });
      gableRoof(ctx, x, by - 44, 90, 34, 20, '#5a5a62', 4);
      // great furnace chimneys
      for (const s of [-1, 1]) {
        box(ctx, x + s * 26, by - 50, 12, 34, 10, '#8a5a40', { tex: 'brick', seed: 108 });
        glow(ctx, x + s * 26 + 3, by - 88, 16, '#ffb040', 0.55);
        chimneySmoke(ctx, x + s * 26 + 3, by - 92);
      }
      // glowing forge mouth
      ctx.beginPath(); ctx.moveTo(x - 16, by); ctx.lineTo(x - 16, by - 18); ctx.arc(x, by - 18, 16, Math.PI, 0); ctx.lineTo(x + 16, by); ctx.closePath();
      const fg = ctx.createRadialGradient(x, by - 10, 2, x, by - 12, 22);
      fg.addColorStop(0, '#fff6c8'); fg.addColorStop(0.4, '#ffc040'); fg.addColorStop(1, '#c04a10');
      ctx.fillStyle = fg; ctx.fill();
      ctx.strokeStyle = ol(wall); ctx.lineWidth = 1.4; ctx.stroke();
      glow(ctx, x, by - 14, 40, '#ffb040', 0.5);
      emblem(ctx, S, x, by - 54 - 8, 7);
      // anvil
      ctx.fillStyle = '#3a3a42';
      path(ctx, [[x + 30, by], [x + 38, by], [x + 38, by - 5], [x + 44, by - 8], [x + 26, by - 8], [x + 30, by - 5]]); ctx.fill();
      break;
    }
  }
}

function sylvanDwelling(ctx: Ctx, S: Style, rng: Rng, x: number, by: number, tier: number): void {
  switch (tier) {
    case 1: { // Bramble Patch
      ground(ctx, x, by, 80);
      for (let i = 0; i < 6; i++) foliage(ctx, x - 30 + i * 12, by - 12 - (i % 2) * 6, 14, shade('#4f6a2a', rng.range(-0.1, 0.05)), rng, 5);
      ctx.strokeStyle = '#5a3a24'; ctx.lineWidth = 1.4;
      for (let i = 0; i < 14; i++) {
        const sx = x - 34 + rng.next() * 68, sy = by - 4 - rng.next() * 24;
        ctx.beginPath(); ctx.moveTo(sx, sy); ctx.quadraticCurveTo(sx + 6, sy - 8, sx + 12 * (rng.next() - 0.5), sy - 14); ctx.stroke();
      }
      for (let i = 0; i < 9; i++) {
        const fx = x - 30 + rng.next() * 60, fy = by - 8 - rng.next() * 24;
        ctx.fillStyle = '#e05a8a';
        for (let k = 0; k < 5; k++) { const a = (k / 5) * Math.PI * 2; ctx.beginPath(); ctx.arc(fx + Math.cos(a) * 1.8, fy + Math.sin(a) * 1.8, 1.4, 0, Math.PI * 2); ctx.fill(); }
        ctx.fillStyle = '#ffd84d'; ctx.beginPath(); ctx.arc(fx, fy, 0.9, 0, Math.PI * 2); ctx.fill();
      }
      break;
    }
    case 2: { // Archer's Glade
      ground(ctx, x, by, 90);
      tree(ctx, x - 20, by, 90, '#6b4f2e', S.foliage, rng);
      treehouse(ctx, S, rng, x - 20, by - 46, 26, 14);
      target(ctx, x + 18, by);
      target(ctx, x + 38, by + 2);
      break;
    }
    case 3: { // Hound Kennels
      ground(ctx, x, by, 90);
      box(ctx, x, by, 66, 24, 24, '#8a6a44', { tex: 'log', seed: 203 });
      leafRoof(ctx, S, x, by - 24, 66, 24, 18, rng);
      for (let i = 0; i < 3; i++) {
        const dx = x - 20 + i * 20;
        ctx.beginPath(); ctx.moveTo(dx - 6, by); ctx.lineTo(dx - 6, by - 8); ctx.arc(dx, by - 8, 6, Math.PI, 0); ctx.lineTo(dx + 6, by); ctx.closePath();
        ctx.fillStyle = '#20140c'; ctx.fill();
        // glowing eyes
        ctx.fillStyle = '#ffd166';
        ctx.beginPath(); ctx.arc(dx - 1.6, by - 7, 0.9, 0, Math.PI * 2); ctx.arc(dx + 1.6, by - 7, 0.9, 0, Math.PI * 2); ctx.fill();
      }
      fence(ctx, x + 38, x + 58, by + 3);
      break;
    }
    case 4: { // Elk Pasture
      ground(ctx, x, by, 100);
      box(ctx, x - 22, by, 40, 22, 22, '#8a6a44', { tex: 'log', seed: 204 });
      leafRoof(ctx, S, x - 22, by - 22, 40, 22, 16, rng);
      fence(ctx, x - 48, x + 52, by + 4);
      // antler gate arch
      ctx.strokeStyle = '#d8c8a0'; ctx.lineWidth = 2.2;
      for (const s of [-1, 1]) {
        ctx.beginPath(); ctx.moveTo(x + 22 + s * 8, by + 2); ctx.lineTo(x + 22 + s * 8, by - 24);
        ctx.moveTo(x + 22 + s * 8, by - 24); ctx.quadraticCurveTo(x + 22 + s * 14, by - 32, x + 22 + s * 12, by - 40);
        ctx.moveTo(x + 22 + s * 10, by - 30); ctx.lineTo(x + 22 + s * 17, by - 33); ctx.stroke();
      }
      // grazing elk silhouette
      ctx.fillStyle = '#7a5838';
      ctx.beginPath(); ctx.ellipse(x + 30, by - 9, 9, 5, 0, 0, Math.PI * 2); ctx.fill();
      ctx.fillRect(x + 23, by - 6, 2, 7); ctx.fillRect(x + 35, by - 6, 2, 7);
      ctx.beginPath(); ctx.ellipse(x + 40, by - 6, 3, 2.4, 0.6, 0, Math.PI * 2); ctx.fill();
      break;
    }
    case 5: { // Wisp Pool
      ground(ctx, x, by, 80, 0.15);
      ctx.beginPath(); ctx.ellipse(x, by - 4, 40, 11, 0, 0, Math.PI * 2);
      fillGrad(ctx, '#7fd8c8', '#1e5a58', x, by - 15, x, by + 7, ol('#3f8a80'), 1.2);
      ctx.strokeStyle = 'rgba(255,255,255,0.5)'; ctx.lineWidth = 0.8;
      ctx.beginPath(); ctx.ellipse(x - 8, by - 6, 18, 3.5, 0, Math.PI * 1.1, Math.PI * 1.9); ctx.stroke();
      for (let i = 0; i < 8; i++) { const a = (i / 8) * Math.PI * 2; const sx = x + Math.cos(a) * 42, sy = by - 4 + Math.sin(a) * 12; ctx.beginPath(); ctx.ellipse(sx, sy, 5, 3, 0, 0, Math.PI * 2); fillGrad(ctx, '#a8a8a0', '#6a6a64', sx, sy - 3, sx, sy + 3, ol('#888880'), 0.6); }
      for (let i = 0; i < 5; i++) {
        const wx = x - 24 + i * 12, wy = by - 20 - (i % 2) * 14 - rng.next() * 8;
        glow(ctx, wx, wy, 12, '#9ef0d0', 0.7);
        ctx.fillStyle = '#ffffff'; ctx.beginPath(); ctx.arc(wx, wy, 2.2, 0, Math.PI * 2); ctx.fill();
      }
      shrubs(ctx, x - 46, x - 30, by + 2, 10, S.foliage, rng);
      break;
    }
    case 6: { // Heartwood Grove
      ground(ctx, x, by, 110);
      for (const [dx, h] of [[-26, 100], [24, 112], [0, 124]] as const) {
        bigTreeTrunk(ctx, S, x + dx, by - (dx === 0 ? 0 : 4), 22, h * 0.55, rng);
        canopy(ctx, x + dx, by - h * 0.62, 32, 24, shade(S.foliage, dx === 0 ? 0.05 : -0.06), rng);
      }
      // a sleepy face in the middle trunk
      ctx.fillStyle = '#20140c';
      ctx.beginPath(); ctx.ellipse(x - 4, by - 40, 2.4, 1.4, 0, 0, Math.PI * 2); ctx.ellipse(x + 5, by - 40, 2.4, 1.4, 0, 0, Math.PI * 2); ctx.fill();
      glow(ctx, x - 4, by - 40, 5, '#d9f27a', 0.6); glow(ctx, x + 5, by - 40, 5, '#d9f27a', 0.6);
      ctx.strokeStyle = '#3a2a18'; ctx.lineWidth = 1; ctx.beginPath(); ctx.arc(x, by - 32, 4, 0.2, Math.PI - 0.2); ctx.stroke();
      break;
    }
    default: { // Wyrm Hollow
      ground(ctx, x, by, 130);
      // mossy hill with a cave
      ctx.beginPath(); ctx.moveTo(x - 66, by); ctx.quadraticCurveTo(x - 50, by - 64, x, by - 70); ctx.quadraticCurveTo(x + 52, by - 66, x + 68, by); ctx.closePath();
      fillGrad(ctx, '#7a9a4a', '#3f5a2a', x - 40, by - 70, x + 50, by, ol('#5a7a3a'), 1.2);
      for (let i = 0; i < 6; i++) foliage(ctx, x - 50 + i * 20, by - 40 - Math.sin((i / 5) * Math.PI) * 26, 12, shade(S.foliage, rng.range(-0.1, 0.1)), rng, 4);
      ctx.beginPath(); ctx.moveTo(x - 24, by); ctx.quadraticCurveTo(x - 22, by - 40, x + 2, by - 40); ctx.quadraticCurveTo(x + 24, by - 38, x + 26, by); ctx.closePath();
      ctx.fillStyle = '#140c08'; ctx.fill();
      ctx.strokeStyle = '#4a3a24'; ctx.lineWidth = 1.4; ctx.stroke();
      // glowing eyes in the dark
      ctx.fillStyle = '#ffd84d';
      ctx.beginPath(); ctx.ellipse(x - 5, by - 20, 2.6, 1.4, 0.2, 0, Math.PI * 2); ctx.ellipse(x + 8, by - 20, 2.6, 1.4, -0.2, 0, Math.PI * 2); ctx.fill();
      glow(ctx, x - 5, by - 20, 8, '#ffd84d', 0.6); glow(ctx, x + 8, by - 20, 8, '#ffd84d', 0.6);
      // hanging vines
      ctx.strokeStyle = '#4f7a2a'; ctx.lineWidth = 1.2;
      for (let i = 0; i < 6; i++) { const vx = x - 20 + i * 8; ctx.beginPath(); ctx.moveTo(vx, by - 40 + Math.abs(i - 2.5) * 1.5); ctx.quadraticCurveTo(vx + 2, by - 30, vx, by - 22 - (i % 2) * 6); ctx.stroke(); }
      break;
    }
  }
}

function covenantDwelling(ctx: Ctx, S: Style, _rng: Rng, x: number, by: number, tier: number): void {
  const wall = S.wallDark;
  switch (tier) {
    case 1: { // Thrall Pits
      ground(ctx, x, by, 90);
      ctx.beginPath(); ctx.ellipse(x, by - 3, 38, 10, 0, 0, Math.PI * 2);
      fillGrad(ctx, '#2a2024', '#0e0a0c', x, by - 13, x, by + 7, ol('#3a3036'), 1.2);
      // bone fence
      for (let i = 0; i < 11; i++) {
        const a = Math.PI + (i / 10) * Math.PI;
        const fx = x + Math.cos(a) * 40, fy = by - 3 + Math.sin(a) * 11;
        ctx.strokeStyle = ol(S.trim); ctx.lineWidth = 3; ctx.beginPath(); ctx.moveTo(fx, fy); ctx.lineTo(fx, fy - 14); ctx.stroke();
        ctx.strokeStyle = S.trim; ctx.lineWidth = 1.8; ctx.beginPath(); ctx.moveTo(fx, fy); ctx.lineTo(fx, fy - 14); ctx.stroke();
      }
      skull(ctx, x - 40, by - 20, 3.5, S.trim);
      skull(ctx, x + 40, by - 20, 3.5, S.trim);
      flame(ctx, x - 28, by - 18, 9, S.glow);
      flame(ctx, x + 28, by - 18, 9, S.glow);
      glow(ctx, x, by - 4, 30, '#ff7a2e', 0.18);
      break;
    }
    case 2: { // Hex Circle
      ground(ctx, x, by, 80, 0.2);
      ctx.beginPath(); ctx.ellipse(x, by - 2, 36, 10, 0, 0, Math.PI * 2);
      ctx.strokeStyle = '#b07ae8'; ctx.lineWidth = 1.4; ctx.stroke();
      ctx.beginPath(); ctx.ellipse(x, by - 2, 26, 7, 0, 0, Math.PI * 2); ctx.stroke();
      glow(ctx, x, by - 6, 34, '#9a5ae8', 0.35);
      for (let i = 0; i < 6; i++) {
        const a = (i / 6) * Math.PI * 2;
        const sx = x + Math.cos(a) * 36, sy = by - 2 + Math.sin(a) * 10;
        path(ctx, [[sx - 3.5, sy], [sx + 3.5, sy], [sx + 2, sy - 22], [sx, sy - 26], [sx - 2, sy - 22]]);
        fillGrad(ctx, '#5a4e60', '#241c28', sx - 3.5, 0, sx + 3.5, 0, ol('#3a3040'), 0.8);
        glow(ctx, sx, sy - 16, 5, '#c08aff', 0.6);
      }
      ctx.fillStyle = '#c08aff';
      ctx.beginPath(); ctx.arc(x, by - 26, 3.4, 0, Math.PI * 2); ctx.fill();
      glow(ctx, x, by - 26, 16, '#c08aff', 0.7);
      break;
    }
    case 3: { // Bone Kennels
      ground(ctx, x, by, 90);
      box(ctx, x, by, 64, 22, 24, wall, { tex: 'brick', seed: 303 });
      // rib-bone roof arches
      for (let i = 0; i < 7; i++) {
        const rx = x - 30 + i * 10;
        ctx.beginPath(); ctx.moveTo(rx, by - 22); ctx.quadraticCurveTo(rx + 8, by - 42, rx + 16, by - 26);
        ctx.strokeStyle = ol(S.trim); ctx.lineWidth = 4; ctx.stroke();
        ctx.strokeStyle = S.trim; ctx.lineWidth = 2.6; ctx.stroke();
      }
      for (let i = 0; i < 3; i++) {
        const dx = x - 20 + i * 20;
        ctx.beginPath(); ctx.moveTo(dx - 6, by); ctx.lineTo(dx - 6, by - 8); ctx.arc(dx, by - 8, 6, Math.PI, 0); ctx.lineTo(dx + 6, by); ctx.closePath();
        ctx.fillStyle = '#0e0a0c'; ctx.fill();
        ctx.fillStyle = S.glow;
        ctx.beginPath(); ctx.arc(dx - 1.6, by - 7, 0.9, 0, Math.PI * 2); ctx.arc(dx + 1.6, by - 7, 0.9, 0, Math.PI * 2); ctx.fill();
      }
      skull(ctx, x + 36, by - 26, 4, S.trim);
      break;
    }
    case 4: { // Ember Crypt
      ground(ctx, x, by, 90);
      box(ctx, x, by, 54, 34, 30, wall, { tex: 'stone', seed: 304 });
      gableRoof(ctx, x, by - 34, 54, 30, 26, S.roof, 3);
      ctx.beginPath(); ctx.moveTo(x - 10, by); ctx.lineTo(x - 10, by - 18); ctx.arc(x, by - 18, 10, Math.PI, 0); ctx.lineTo(x + 10, by); ctx.closePath();
      const fg = ctx.createRadialGradient(x, by - 8, 1, x, by - 10, 16);
      fg.addColorStop(0, '#ffd27a'); fg.addColorStop(0.5, '#ff7a2e'); fg.addColorStop(1, '#5a1a10');
      ctx.fillStyle = fg; ctx.fill();
      ctx.strokeStyle = ol(wall); ctx.lineWidth = 1.2; ctx.stroke();
      glow(ctx, x, by - 10, 30, S.glow, 0.45);
      skull(ctx, x, by - 31, 4.5, S.trim);
      for (const s of [-1, 1]) {
        path(ctx, [[x + s * 32 - 3, by], [x + s * 32 + 3, by], [x + s * 32 + 2, by - 20], [x + s * 32 - 2, by - 20]]);
        fillGrad(ctx, '#5a4e60', '#241c28', x + s * 32 - 3, 0, x + s * 32 + 3, 0, ol('#3a3040'), 0.7);
        flame(ctx, x + s * 32, by - 21, 8, S.glow);
      }
      break;
    }
    case 5: { // Reaver Barrows
      ground(ctx, x, by, 110);
      for (const [dx, w, h] of [[-26, 34, 24], [22, 40, 30]] as const) {
        ctx.beginPath(); ctx.moveTo(x + dx - w, by); ctx.quadraticCurveTo(x + dx, by - h * 2, x + dx + w, by); ctx.closePath();
        fillGrad(ctx, '#5e5646', '#2e2a24', x + dx - w, by - h, x + dx + w, by, ol('#4a4436'), 1);
        // stone door
        path(ctx, [[x + dx - 6, by], [x + dx + 6, by], [x + dx + 5, by - 14], [x + dx - 5, by - 14]]);
        fillGrad(ctx, '#6a6070', '#3a3040', x + dx - 6, 0, x + dx + 6, 0, ol('#4a4050'), 0.8);
        glow(ctx, x + dx, by - 6, 8, S.glow, 0.35);
      }
      // standing grave stones
      for (let i = 0; i < 4; i++) {
        const gx = x - 44 + i * 30, gy = by + 4;
        path(ctx, [[gx - 3, gy], [gx + 3, gy], [gx + 3, gy - 10], [gx, gy - 13], [gx - 3, gy - 10]]);
        fillGrad(ctx, '#8a8490', '#4a4450', gx - 3, 0, gx + 3, 0, ol('#6a6470'), 0.7);
      }
      break;
    }
    case 6: { // Pyre Stables
      ground(ctx, x, by, 100);
      box(ctx, x, by, 80, 28, 30, wall, { tex: 'brick', seed: 306 });
      gableRoof(ctx, x, by - 28, 80, 30, 20, S.roof, 4);
      for (let i = 0; i < 4; i++) {
        const sx = x - 28 + i * 19;
        path(ctx, [[sx - 6, by - 2], [sx + 6, by - 2], [sx + 6, by - 20], [sx - 6, by - 20]]);
        const g = ctx.createLinearGradient(0, by - 20, 0, by);
        g.addColorStop(0, '#5a1a10'); g.addColorStop(1, '#ff7a2e');
        ctx.fillStyle = g; ctx.fill();
        ctx.fillStyle = '#1a1214';
        ctx.beginPath(); ctx.ellipse(sx + 1, by - 13, 3, 5, 0.4, 0, Math.PI * 2); ctx.fill();
        ctx.fillStyle = '#ffb030'; ctx.beginPath(); ctx.arc(sx + 2.4, by - 15, 0.8, 0, Math.PI * 2); ctx.fill();
      }
      glow(ctx, x, by - 10, 46, S.glow, 0.25);
      flame(ctx, x - 44, by - 10, 10, S.glow);
      flame(ctx, x + 50, by - 14, 10, S.glow);
      break;
    }
    default: { // Ashen Spire
      ground(ctx, x, by, 90);
      ctx.beginPath();
      ctx.moveTo(x - 26, by);
      ctx.lineTo(x - 16, by - 60); ctx.lineTo(x - 22, by - 70); ctx.lineTo(x - 8, by - 110); ctx.lineTo(x - 12, by - 120); ctx.lineTo(x, by - 170);
      ctx.lineTo(x + 10, by - 118); ctx.lineTo(x + 6, by - 108); ctx.lineTo(x + 18, by - 66); ctx.lineTo(x + 14, by - 58); ctx.lineTo(x + 26, by);
      ctx.closePath();
      fillGrad(ctx, '#4a404e', '#141016', x - 26, 0, x + 26, 0, '#0a080c', 1.2);
      // ember veins
      ctx.strokeStyle = 'rgba(255,122,46,0.85)'; ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.moveTo(x - 4, by - 10); ctx.lineTo(x + 2, by - 50); ctx.lineTo(x - 3, by - 90); ctx.lineTo(x + 1, by - 140); ctx.stroke();
      glow(ctx, x, by - 60, 30, S.glow, 0.3);
      archWindow(ctx, x - 2, by - 40, 6, 12, S.glow, '#0a080c');
      archWindow(ctx, x, by - 96, 5, 10, S.glow, '#0a080c');
      flame(ctx, x, by - 168, 16, S.glow);
      glow(ctx, x, by - 176, 30, S.glow, 0.6);
      chimneySmoke(ctx, x + 2, by - 190, true);
      break;
    }
  }
}

export { pine };
