// Town screen art: a wide painted panorama of the town in its faction's style with every built
// building in a fixed layout slot, plus square building icons in the same style.
// Agent: battle-art. Painters live in client/render/town/.
import type { BuildingId, FactionId, TownObj } from '../../shared/types';
import { hashSeed } from '../../shared/rng';
import { ValueNoise, hexToRgb, makeCanvas } from './paint';
import { drawBuilding, gatehouse, wallLine, wallTowers } from './town/buildings';
import { foliage, glow, mix, pine, rgba, Rng, shade, STYLES, tree, type Ctx, type Style } from './town/kit';

/** Virtual scene size; buildings are authored in these units. */
const VW = 1000, VH = 460, HZ = 262;

interface Slot { x: number; by: number; }
const SLOTS: Record<BuildingId, Slot> = {
  hall1: { x: 486, by: 352 }, hall2: { x: 486, by: 352 }, hall3: { x: 486, by: 352 }, hall4: { x: 486, by: 352 },
  fort1: { x: 112, by: 318 }, fort2: { x: 112, by: 318 }, fort3: { x: 112, by: 318 },
  guild1: { x: 872, by: 326 }, guild2: { x: 872, by: 326 }, guild3: { x: 872, by: 326 },
  tavern: { x: 214, by: 402 },
  market: { x: 748, by: 408 },
  treasury: { x: 318, by: 360 },
  dwell1: { x: 84, by: 446 },
  dwell2: { x: 352, by: 452 },
  dwell3: { x: 584, by: 448 },
  dwell4: { x: 912, by: 444 },
  dwell5: { x: 652, by: 364 },
  dwell6: { x: 968, by: 372 },
  dwell7: { x: 726, by: 330 },
};

const WALL_BY = 304, GATE_X = 232;

const panoCache = new Map<string, HTMLCanvasElement>();

/** Town screen panorama showing every built building in the faction's style. */
export function townPanorama(town: TownObj, width: number, height: number): HTMLCanvasElement {
  const w = Math.max(1, Math.round(width)), h = Math.max(1, Math.round(height));
  const faction: FactionId = town.faction in STYLES ? town.faction : 'dominion';
  const built = new Set<BuildingId>(town.buildings);
  const key = `${faction}|${[...built].sort().join(',')}|${w}|${h}|${town.id ?? ''}`;
  const hit = panoCache.get(key);
  if (hit) return hit;
  const [c, ctx] = makeCanvas(w, h);
  paintPanorama(ctx, STYLES[faction], built, w, h, hashSeed('town', String(town.id ?? town.name ?? 'x')));
  panoCache.set(key, c);
  while (panoCache.size > 6) panoCache.delete(panoCache.keys().next().value as string);
  return c;
}

function level(built: Set<BuildingId>, prefix: 'hall' | 'fort' | 'guild', max: number): number {
  let lv = 0;
  for (let i = 1; i <= max; i++) if (built.has(`${prefix}${i}` as BuildingId)) lv = i;
  return lv;
}

function paintPanorama(ctx: Ctx, S: Style, built: Set<BuildingId>, w: number, h: number, seed: number): void {
  const k = Math.min(w / VW, h / VH);
  const ox = (w - VW * k) / 2, oy = h - VH * k;
  const rng = new Rng(seed);
  // sky + ground fill the whole canvas (device space)
  const hzPx = oy + HZ * k;
  sky(ctx, S, w, hzPx + 30 * k, rng, k);
  ctx.save();
  ctx.setTransform(k, 0, 0, k, ox, oy);
  const vx0 = -ox / k, vx1 = (w - ox) / k;
  const vy0 = -oy / k;
  farLand(ctx, S, vx0, vx1, vy0, rng);
  groundPlane(ctx, S, vx0, vx1, seed);
  townPath(ctx, S, built);
  backTrees(ctx, S, vx0, vx1, rng);
  const fort = level(built, 'fort', 3);
  if (fort >= 1) {
    wallLine(ctx, S, vx0 - 10, vx1 + 10, WALL_BY, fort, new Rng(seed + 1));
    if (fort >= 2) wallTowers(ctx, S, [40, 400, 610, 960].filter((x) => x > vx0 - 20 && x < vx1 + 20), WALL_BY, fort, new Rng(seed + 2));
    gatehouse(ctx, S, GATE_X, WALL_BY + 2, fort, new Rng(seed + 3));
  }
  // buildings back to front
  const list: { id: BuildingId; slot: Slot }[] = [];
  const hall = level(built, 'hall', 4), guild = level(built, 'guild', 3);
  if (hall) list.push({ id: `hall${hall}` as BuildingId, slot: SLOTS.hall1 });
  if (fort >= 2) list.push({ id: `fort${fort}` as BuildingId, slot: SLOTS.fort1 });
  if (guild) list.push({ id: `guild${guild}` as BuildingId, slot: SLOTS.guild1 });
  for (const id of ['tavern', 'market', 'treasury', 'dwell1', 'dwell2', 'dwell3', 'dwell4', 'dwell5', 'dwell6', 'dwell7'] as BuildingId[]) {
    if (built.has(id)) list.push({ id, slot: SLOTS[id] });
  }
  list.sort((a, b) => a.slot.by - b.slot.by);
  for (const { id, slot } of list) drawBuilding(ctx, S, id, slot.x, slot.by, hashSeed(id, seed));
  foreground(ctx, S, vx0, vx1, rng);
  ctx.restore();
  // light from the top-left and a soft vignette
  const lg = ctx.createLinearGradient(0, 0, w, h);
  lg.addColorStop(0, S.f === 'covenant' ? 'rgba(255,140,80,0.10)' : 'rgba(255,246,220,0.14)');
  lg.addColorStop(0.5, 'rgba(255,255,255,0)');
  lg.addColorStop(1, 'rgba(20,14,40,0.18)');
  ctx.fillStyle = lg;
  ctx.fillRect(0, 0, w, h);
  const vg = ctx.createRadialGradient(w / 2, h * 0.55, Math.min(w, h) * 0.4, w / 2, h * 0.55, Math.hypot(w, h) * 0.6);
  vg.addColorStop(0, 'rgba(0,0,0,0)');
  vg.addColorStop(1, 'rgba(16,10,6,0.35)');
  ctx.fillStyle = vg;
  ctx.fillRect(0, 0, w, h);
}

// ----- scenery ------------------------------------------------------------------------------------------------

function sky(ctx: Ctx, S: Style, w: number, bottom: number, rng: Rng, k: number): void {
  const g = ctx.createLinearGradient(0, 0, 0, bottom);
  g.addColorStop(0, S.skyTop);
  g.addColorStop(0.55, S.skyMid);
  g.addColorStop(1, S.skyLow);
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, w, bottom + 2);
  // sun / moon glow top-left
  const sx = w * 0.18, sy = bottom * 0.28;
  const sg = ctx.createRadialGradient(sx, sy, 0, sx, sy, bottom * 0.9);
  sg.addColorStop(0, S.f === 'covenant' ? 'rgba(255,120,60,0.45)' : 'rgba(255,248,220,0.7)');
  sg.addColorStop(1, 'rgba(255,248,220,0)');
  ctx.fillStyle = sg;
  ctx.fillRect(0, 0, w, bottom);
  ctx.fillStyle = S.f === 'covenant' ? 'rgba(255,190,140,0.85)' : 'rgba(255,252,236,0.95)';
  ctx.beginPath(); ctx.arc(sx, sy, 16 * k, 0, Math.PI * 2); ctx.fill();
  // clouds
  const n = 4 + Math.round(w / 300);
  for (let i = 0; i < n; i++) {
    const cx = rng.range(-0.05, 1.05) * w, cy = rng.range(0.1, 0.55) * bottom;
    const cw = rng.range(70, 160) * k, ch = cw * 0.28;
    const col = S.f === 'covenant' ? '#6a4a56' : '#ffffff';
    for (let p = 0; p < 6; p++) {
      const px = cx + (p / 5 - 0.5) * cw, py = cy - Math.sin((p / 5) * Math.PI) * ch * 0.5;
      const r = ch * (0.6 + Math.sin((p / 5) * Math.PI) * 0.5);
      const cg = ctx.createRadialGradient(px - r * 0.3, py - r * 0.35, r * 0.1, px, py, r);
      cg.addColorStop(0, rgba(col, S.f === 'covenant' ? 0.55 : 0.8));
      cg.addColorStop(1, rgba(col, 0));
      ctx.fillStyle = cg;
      ctx.beginPath(); ctx.arc(px, py, r, 0, Math.PI * 2); ctx.fill();
    }
  }
}

function ridge(ctx: Ctx, x0: number, x1: number, base: number, amp: number, bottom: number, color: string, noise: ValueNoise, freq: number, sharp: number, off: number): void {
  ctx.beginPath();
  ctx.moveTo(x0, bottom);
  for (let x = x0; x <= x1 + 4; x += 4) {
    let n = noise.fbm(x * freq + off, off * 0.3, 4);
    if (sharp > 0) n = Math.pow(1 - Math.abs(n * 2 - 1), 1 + sharp) * 0.9 + n * 0.1;
    ctx.lineTo(x, base - n * amp);
  }
  ctx.lineTo(x1, bottom);
  ctx.closePath();
  const g = ctx.createLinearGradient(0, base - amp, 0, bottom);
  g.addColorStop(0, shade(color, 0.12));
  g.addColorStop(1, shade(color, -0.1));
  ctx.fillStyle = g;
  ctx.fill();
}

function farLand(ctx: Ctx, S: Style, x0: number, x1: number, y0: number, rng: Rng): void {
  const noise = new ValueNoise(rng.int(1, 1e9));
  void y0;
  if (S.f === 'dominion') {
    ridge(ctx, x0, x1, HZ - 30, 110, HZ + 10, S.far1, noise, 0.006, 1.6, 3);
    // snow caps (clipped to the ridge path that is still current)
    ctx.save();
    ctx.clip();
    const sg = ctx.createLinearGradient(0, HZ - 140, 0, HZ - 70);
    sg.addColorStop(0, 'rgba(255,255,255,0.95)');
    sg.addColorStop(1, 'rgba(255,255,255,0)');
    ctx.fillStyle = sg;
    ctx.fillRect(x0, HZ - 150, x1 - x0, 80);
    ctx.restore();
    ridge(ctx, x0, x1, HZ + 4, 40, HZ + 30, S.far2, noise, 0.01, 0, 40);
    for (let x = x0; x < x1; x += 22 + rng.next() * 30) tree(ctx, x, HZ + 14 + rng.next() * 6, 18 + rng.next() * 8, '#4a3a2a', shade(S.far3, rng.range(-0.1, 0.05)), rng);
  } else if (S.f === 'sylvan') {
    for (let layer = 0; layer < 3; layer++) {
      const c = mix(S.far1, S.far3, layer / 2);
      const by = HZ - 40 + layer * 26;
      for (let x = x0 - 20; x < x1 + 20; x += 16 + rng.next() * 14) {
        const r = 22 + rng.next() * 16 - layer * 3;
        foliage(ctx, x, by - rng.next() * 20, r, shade(c, rng.range(-0.06, 0.06)), rng, 4);
      }
      ctx.fillStyle = c;
      ctx.fillRect(x0 - 20, by, x1 - x0 + 40, 30);
      // mist between layers
      const mg = ctx.createLinearGradient(0, by - 10, 0, by + 30);
      mg.addColorStop(0, rgba(S.skyLow, 0));
      mg.addColorStop(0.6, rgba(S.skyLow, 0.35));
      mg.addColorStop(1, rgba(S.skyLow, 0));
      ctx.fillStyle = mg;
      ctx.fillRect(x0 - 20, by - 10, x1 - x0 + 40, 40);
    }
    // light shafts
    ctx.save();
    ctx.globalCompositeOperation = 'lighter';
    for (let i = 0; i < 4; i++) {
      const sx = x0 + (x1 - x0) * (0.1 + i * 0.22);
      const lg = ctx.createLinearGradient(sx, 0, sx + 60, HZ);
      lg.addColorStop(0, 'rgba(255,250,200,0.12)');
      lg.addColorStop(1, 'rgba(255,250,200,0)');
      ctx.fillStyle = lg;
      ctx.beginPath(); ctx.moveTo(sx, -40); ctx.lineTo(sx + 30, -40); ctx.lineTo(sx + 110, HZ); ctx.lineTo(sx + 50, HZ); ctx.closePath(); ctx.fill();
    }
    ctx.restore();
  } else {
    ridge(ctx, x0, x1, HZ - 24, 130, HZ + 10, S.far1, noise, 0.008, 2.2, 7);
    // volcano glow far right
    const vx = x0 + (x1 - x0) * 0.78;
    glow(ctx, vx, HZ - 120, 90, '#ff6a2a', 0.35);
    ridge(ctx, x0, x1, HZ + 4, 50, HZ + 30, S.far2, noise, 0.012, 1.2, 33);
    // dead tree silhouettes
    ctx.strokeStyle = S.far3; ctx.lineCap = 'round';
    for (let i = 0; i < 14; i++) {
      const x = x0 + rng.next() * (x1 - x0), y = HZ + 16, s = 16 + rng.next() * 18;
      ctx.lineWidth = s * 0.1;
      ctx.beginPath(); ctx.moveTo(x, y); ctx.lineTo(x + s * 0.05, y - s); ctx.stroke();
      ctx.lineWidth = s * 0.05;
      ctx.beginPath(); ctx.moveTo(x, y - s * 0.6); ctx.lineTo(x - s * 0.3, y - s * 0.85); ctx.moveTo(x + s * 0.03, y - s * 0.75); ctx.lineTo(x + s * 0.3, y - s * 1.0); ctx.stroke();
    }
    // smoke drifting
    for (let i = 0; i < 5; i++) {
      const sx = vx + i * 14, sy = HZ - 140 - i * 22, r = 24 + i * 10;
      const g = ctx.createRadialGradient(sx, sy, 0, sx, sy, r);
      g.addColorStop(0, 'rgba(50,34,44,0.45)');
      g.addColorStop(1, 'rgba(50,34,44,0)');
      ctx.fillStyle = g;
      ctx.beginPath(); ctx.arc(sx, sy, r, 0, Math.PI * 2); ctx.fill();
    }
  }
}

const groundCache = new Map<string, HTMLCanvasElement>();
function groundPlane(ctx: Ctx, S: Style, x0: number, x1: number, seed: number): void {
  const top = HZ + 14;
  const gw = 260, gh = 60;
  const key = `${S.f}|${seed % 7}`;
  let tex = groundCache.get(key);
  if (!tex) {
    const [c, g] = makeCanvas(gw, gh);
    const img = g.createImageData(gw, gh);
    const noise = new ValueNoise(hashSeed('town-ground', S.f, seed % 7));
    const a = hexToRgb(S.ground), b = hexToRgb(S.ground2), p = hexToRgb(S.path);
    for (let y = 0; y < gh; y++) {
      const depth = y / gh;
      for (let x = 0; x < gw; x++) {
        const n = noise.fbm(x / (12 + 30 * depth), y / (4 + 10 * depth), 4);
        const m = noise.fbm(x / 40 + 30, y / 14 + 8, 3);
        const t = Math.min(1, Math.max(0, (n - 0.3) / 0.45));
        let r = a[0] + (b[0] - a[0]) * t, gg = a[1] + (b[1] - a[1]) * t, bb = a[2] + (b[2] - a[2]) * t;
        const pk = Math.max(0, (m - 0.62) * 2.5) * 0.4;
        r += (p[0] - r) * pk; gg += (p[1] - gg) * pk; bb += (p[2] - bb) * pk;
        const haze = Math.pow(1 - depth, 3) * 0.3;
        const sk = hexToRgb(S.skyLow);
        r += (sk[0] - r) * haze; gg += (sk[1] - gg) * haze; bb += (sk[2] - bb) * haze;
        const i = (y * gw + x) * 4;
        img.data[i] = r; img.data[i + 1] = gg; img.data[i + 2] = bb; img.data[i + 3] = 255;
      }
    }
    g.putImageData(img, 0, 0);
    tex = c;
    groundCache.set(key, tex);
  }
  ctx.save();
  ctx.imageSmoothingEnabled = true;
  ctx.drawImage(tex, x0 - 10, top, x1 - x0 + 20, VH - top + 40);
  ctx.restore();
  // soft seam into the far land
  const sg = ctx.createLinearGradient(0, top - 6, 0, top + 14);
  sg.addColorStop(0, rgba(S.ground, 0));
  sg.addColorStop(0.5, rgba(shade(S.ground, 0.1), 0.8));
  sg.addColorStop(1, rgba(S.ground, 0));
  ctx.fillStyle = sg;
  ctx.fillRect(x0 - 10, top - 6, x1 - x0 + 20, 20);
}

function townPath(ctx: Ctx, S: Style, built: Set<BuildingId>): void {
  // a winding road from the bottom edge up to the hall (and on to the gate when walls exist)
  const pts: [number, number][] = [[520, VH + 20], [500, 420], [486, 372], built.has('fort1') ? [300, 330] : [486, 352], built.has('fort1') ? [GATE_X, WALL_BY + 2] : [486, 352]];
  const widthAt = (y: number) => 10 + ((y - 300) / 160) * 40;
  ctx.save();
  for (const pass of [0, 1]) {
    ctx.beginPath();
    ctx.moveTo(pts[0][0], pts[0][1]);
    for (let i = 1; i < pts.length - 1; i++) {
      const [cx, cy] = pts[i], [nx, ny] = pts[i + 1];
      ctx.quadraticCurveTo(cx, cy, (cx + nx) / 2, (cy + ny) / 2);
    }
    ctx.lineTo(pts[pts.length - 1][0], pts[pts.length - 1][1]);
    ctx.lineCap = 'round';
    ctx.lineJoin = 'round';
    ctx.strokeStyle = pass ? S.path : shade(S.path, -0.25);
    ctx.lineWidth = pass ? widthAt(400) * 0.8 : widthAt(400);
    ctx.stroke();
  }
  ctx.restore();
  // cobbles / ruts
  ctx.fillStyle = rgba(shade(S.path, -0.3), 0.35);
  const rng = new Rng(5);
  for (let i = 0; i < 60; i++) {
    const t = rng.next();
    const y = 360 + t * 100, x = 486 + (y - 360) * 0.25 + rng.range(-12, 12) * (0.4 + t);
    ctx.beginPath(); ctx.ellipse(x, y, 2 + t * 2, 1 + t, 0, 0, Math.PI * 2); ctx.fill();
  }
}

function backTrees(ctx: Ctx, S: Style, x0: number, x1: number, rng: Rng): void {
  const by = HZ + 30;
  for (let x = x0 - 10; x < x1 + 10; x += 30 + rng.next() * 40) {
    const h = 34 + rng.next() * 26;
    if (S.f === 'covenant') deadTree(ctx, x, by + rng.next() * 8, h, '#2e2630');
    else if (S.f === 'sylvan') tree(ctx, x, by + rng.next() * 8, h * 1.3, '#5a4028', shade(S.foliage, rng.range(-0.12, 0.05)), rng);
    else if (rng.next() < 0.5) tree(ctx, x, by + rng.next() * 8, h, '#5a4028', shade(S.foliage, rng.range(-0.1, 0.05)), rng);
    else pine(ctx, x, by + rng.next() * 8, h, '#3f6a42');
  }
}

function deadTree(ctx: Ctx, x: number, by: number, h: number, c: string): void {
  ctx.strokeStyle = c; ctx.lineCap = 'round';
  ctx.lineWidth = h * 0.08;
  ctx.beginPath(); ctx.moveTo(x, by); ctx.quadraticCurveTo(x + h * 0.06, by - h * 0.5, x - h * 0.02, by - h); ctx.stroke();
  ctx.lineWidth = h * 0.04;
  ctx.beginPath();
  ctx.moveTo(x + h * 0.02, by - h * 0.55); ctx.quadraticCurveTo(x - h * 0.2, by - h * 0.7, x - h * 0.3, by - h * 0.9);
  ctx.moveTo(x + h * 0.03, by - h * 0.7); ctx.quadraticCurveTo(x + h * 0.2, by - h * 0.8, x + h * 0.32, by - h * 1.02);
  ctx.stroke();
}

function foreground(ctx: Ctx, S: Style, x0: number, x1: number, rng: Rng): void {
  // framing trees at the far left/right edges and bushes along the bottom
  const leaf = S.f === 'covenant' ? '#4a4a30' : S.foliage;
  if (S.f === 'covenant') {
    deadTree(ctx, x0 + 4, VH + 4, 120, '#1e1820');
    deadTree(ctx, x1 - 6, VH + 6, 100, '#1e1820');
  } else {
    tree(ctx, x0 - 8, VH + 10, 120, '#4a3420', shade(leaf, -0.12), rng);
    tree(ctx, x1 + 8, VH + 12, 112, '#4a3420', shade(leaf, -0.15), rng);
  }
  for (let x = x0 - 10; x < x1 + 10; x += 22 + rng.next() * 30) {
    if (x > 420 && x < 600) continue; // keep the road clear
    foliage(ctx, x, VH + 2 - rng.next() * 4, 12 + rng.next() * 8, shade(leaf, rng.range(-0.2, -0.02)), rng, 4);
    if (S.f !== 'covenant' && rng.next() < 0.5) {
      ctx.fillStyle = rng.next() < 0.5 ? '#f4ecd8' : S.f === 'sylvan' ? '#e05a8a' : '#f2d04a';
      for (let i = 0; i < 3; i++) { ctx.beginPath(); ctx.arc(x - 6 + rng.next() * 12, VH - 6 - rng.next() * 8, 1.6, 0, Math.PI * 2); ctx.fill(); }
    }
  }
}

// ----- icons ----------------------------------------------------------------------------------------------------

const iconCache = new Map<string, HTMLCanvasElement>();

/** Square icon for a building (used in the build menu). */
export function buildingIcon(faction: FactionId, building: BuildingId, size: number): HTMLCanvasElement {
  const s = Math.max(8, Math.round(size));
  const f: FactionId = faction in STYLES ? faction : 'dominion';
  const key = `${f}|${building}|${s}`;
  const hit = iconCache.get(key);
  if (hit) return hit;
  const S = STYLES[f];
  // 1) render the building alone and find its bounds
  const RW = 520, RH = 420, bx = RW / 2, bby = RH - 40;
  const [rc, rctx] = makeCanvas(RW, RH);
  const rng = new Rng(hashSeed('icon', building));
  if (building === 'fort1' || building === 'fort2') {
    const lv = building === 'fort1' ? 1 : 2;
    wallLine(rctx, S, bx - 110, bx + 110, bby - 6, lv, rng);
    if (lv === 2) wallTowers(rctx, S, [bx - 96, bx + 96], bby - 6, lv, rng);
    gatehouse(rctx, S, bx, bby, lv, rng);
  } else {
    drawBuilding(rctx, S, building, bx, bby, hashSeed(building, 1));
  }
  const bb = alphaBounds(rctx, RW, RH);
  // 2) compose the icon: little sky + ground scene, building fitted, vignette
  const [c, ctx] = makeCanvas(s, s);
  const g = ctx.createLinearGradient(0, 0, 0, s);
  g.addColorStop(0, S.skyTop);
  g.addColorStop(0.5, S.skyLow);
  g.addColorStop(0.62, mix(S.skyLow, S.ground2, 0.6));
  g.addColorStop(0.68, S.ground2);
  g.addColorStop(1, shade(S.ground, -0.2));
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, s, s);
  glow(ctx, s * 0.2, s * 0.18, s * 0.5, S.f === 'covenant' ? '#ff8a50' : '#fff6d0', 0.35);
  if (bb) {
    const margin = s * 0.07;
    const bw = bb.x1 - bb.x0, bh = bby + 6 - bb.y0;
    const fit = Math.min((s - margin * 2) / bw, (s * 0.86 - margin) / bh);
    const dx = s / 2 - ((bb.x0 + bb.x1) / 2) * fit, dy = s * 0.88 - bby * fit;
    // ground contact shadow
    ctx.fillStyle = 'rgba(10,8,20,0.25)';
    ctx.beginPath(); ctx.ellipse(s / 2 + s * 0.04, s * 0.885, bw * fit * 0.55, s * 0.04, 0, 0, Math.PI * 2); ctx.fill();
    ctx.imageSmoothingEnabled = true;
    ctx.imageSmoothingQuality = 'high';
    ctx.drawImage(rc, dx, dy, RW * fit, RH * fit);
  }
  const vg = ctx.createRadialGradient(s / 2, s / 2, s * 0.3, s / 2, s / 2, s * 0.75);
  vg.addColorStop(0, 'rgba(0,0,0,0)');
  vg.addColorStop(1, 'rgba(12,8,4,0.45)');
  ctx.fillStyle = vg;
  ctx.fillRect(0, 0, s, s);
  iconCache.set(key, c);
  if (iconCache.size > 200) iconCache.delete(iconCache.keys().next().value as string);
  return c;
}

function alphaBounds(ctx: Ctx, w: number, h: number): { x0: number; y0: number; x1: number; y1: number } | null {
  const d = ctx.getImageData(0, 0, w, h).data;
  let x0 = w, y0 = h, x1 = -1, y1 = -1;
  for (let y = 0; y < h; y += 2) {
    for (let x = 0; x < w; x += 2) {
      if (d[(y * w + x) * 4 + 3] > 24) {
        if (x < x0) x0 = x;
        if (x > x1) x1 = x;
        if (y < y0) y0 = y;
        if (y > y1) y1 = y;
      }
    }
  }
  return x1 < 0 ? null : { x0, y0, x1: x1 + 2, y1: y1 + 2 };
}
