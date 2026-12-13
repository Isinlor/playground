// Continuous roads through road tiles (agent: map-art).
// Each road tile connects to its road neighbours (8 directions; a diagonal link is used only when neither
// orthogonal tile it passes is a road). A tile with exactly two links becomes a smooth quadratic curve
// through its centre; other tiles draw straight spokes. Geometry depends only on world coordinates and is
// stroked in world space (translated by the chunk offset), so two neighbouring chunks produce identical
// pixels where they overlap.
import type { DecodedMap } from '../../../shared/types';
import { makeCanvas, type Ctx } from '../paint';
import { Prng } from './noise';

const WATER_ID = 7; // TERRAIN_IDS index of water

const DIRS: [number, number][] = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];

const patternCache = new Map<string, HTMLCanvasElement>();

function cobbleTile(T: number): HTMLCanvasElement {
  const key = `cobble|${Math.round(T)}`;
  let c = patternCache.get(key);
  if (c) return c;
  const k = T / 48;
  const S = Math.round(64 * k);
  const [canvas, ctx] = makeCanvas(S, S);
  const r = new Prng(4242);
  const cells = 10;
  const cs = S / cells;
  ctx.lineJoin = 'round';
  for (let j = 0; j < cells; j++) {
    for (let i = 0; i < cells; i++) {
      if (r.chance(0.12)) continue; // worn gaps where the packed earth shows
      const x = (i + 0.5 + (j % 2) * 0.5) * cs + r.range(-0.18, 0.18) * cs;
      const y = (j + 0.5) * cs + r.range(-0.18, 0.18) * cs;
      const rad = cs * r.range(0.4, 0.56);
      const n = 6;
      const rot = r.range(0, Math.PI);
      const pts: [number, number][] = [];
      for (let q = 0; q < n; q++) {
        const a = rot + (q / n) * Math.PI * 2;
        const rr = rad * r.range(0.72, 1.05);
        pts.push([Math.cos(a) * rr, Math.sin(a) * rr * 0.82]);
      }
      // stones vary from warm sandstone to cool grey
      const warm = r.next();
      const tone = r.range(-14, 14);
      const base = [
        Math.round(168 + warm * 22 + tone), Math.round(156 + warm * 8 + tone), Math.round(136 - warm * 16 + tone),
      ];
      for (const [ox, oy] of [[0, 0], [S, 0], [-S, 0], [0, S], [0, -S], [S, S], [-S, -S], [S, -S], [-S, S]]) {
        const cx = x + ox, cy = y + oy;
        if (cx < -cs || cx > S + cs || cy < -cs || cy > S + cs) continue;
        const path = new Path2D();
        path.moveTo(cx + pts[0][0], cy + pts[0][1]);
        for (let q = 1; q < n; q++) path.lineTo(cx + pts[q][0], cy + pts[q][1]);
        path.closePath();
        ctx.save();
        ctx.translate(0.8 * k, 0.9 * k);
        ctx.fillStyle = 'rgba(52,36,20,0.6)';
        ctx.fill(path);
        ctx.restore();
        const g = ctx.createLinearGradient(cx - rad, cy - rad, cx + rad, cy + rad);
        g.addColorStop(0, `rgb(${base[0] + 34},${base[1] + 32},${base[2] + 26})`);
        g.addColorStop(0.55, `rgb(${base[0]},${base[1]},${base[2]})`);
        g.addColorStop(1, `rgb(${base[0] - 40},${base[1] - 40},${base[2] - 36})`);
        ctx.fillStyle = g;
        ctx.fill(path);
        ctx.strokeStyle = 'rgba(70,52,32,0.55)';
        ctx.lineWidth = 0.6 * k;
        ctx.stroke(path);
      }
    }
  }
  patternCache.set(key, canvas);
  c = canvas;
  return c;
}

/**
 * Draw all roads of tiles [tx0, tx1) x [ty0, ty1) into ctx. (ox, oy) maps world px to canvas px
 * (canvas = world + offset). The caller clips to the area it owns.
 */
export function drawRoads(ctx: Ctx, map: DecodedMap, tx0: number, ty0: number, tx1: number, ty1: number, T: number, ox: number, oy: number): void {
  const { width: w, height: h, roads, terrain } = map;
  const isRoad = (x: number, y: number) => x >= 0 && y >= 0 && x < w && y < h && roads[y * w + x] !== 0;
  const path = new Path2D();
  const bridge = new Path2D();
  let any = false, anyBridge = false;
  for (let ty = Math.max(0, ty0); ty < Math.min(h, ty1); ty++) {
    for (let tx = Math.max(0, tx0); tx < Math.min(w, tx1); tx++) {
      if (!roads[ty * w + tx]) continue;
      any = true;
      const links: [number, number][] = [];
      for (const [dx, dy] of DIRS) {
        if (!isRoad(tx + dx, ty + dy)) continue;
        if (dx !== 0 && dy !== 0 && (isRoad(tx + dx, ty) || isRoad(tx, ty + dy))) continue;
        links.push([dx, dy]);
      }
      const cx = (tx + 0.5) * T, cy = (ty + 0.5) * T; // world px: the canvas transform adds (ox, oy)
      if (terrain[ty * w + tx] === WATER_ID) {
        // wooden bridge: straight spokes, reaching a little onto the banks
        anyBridge = true;
        for (const [dx, dy] of links) {
          const ext = isRoad(tx + dx, ty + dy) && terrain[(ty + dy) * w + tx + dx] !== WATER_ID ? 0.72 : 0.5;
          bridge.moveTo(cx, cy);
          bridge.lineTo(cx + dx * T * ext, cy + dy * T * ext);
        }
        continue;
      }
      if (links.length === 0) {
        path.moveTo(cx - T * 0.12, cy);
        path.lineTo(cx + T * 0.12, cy);
      } else if (links.length === 2) {
        const [a, b] = links;
        path.moveTo(cx + a[0] * T * 0.5, cy + a[1] * T * 0.5);
        path.quadraticCurveTo(cx, cy, cx + b[0] * T * 0.5, cy + b[1] * T * 0.5);
      } else {
        for (const [dx, dy] of links) {
          path.moveTo(cx, cy);
          path.lineTo(cx + dx * T * 0.5, cy + dy * T * 0.5);
        }
      }
    }
  }
  if (!any) return;
  ctx.save();
  // The path is built (and stroked) in world coordinates and only translated by the integer offset, so
  // two chunks rasterise a shared road with exactly the same sub-pixel geometry (identical pixels where
  // their canvases overlap); stroking pre-offset coordinates gave slightly different anti-aliasing.
  ctx.translate(ox, oy);
  ctx.lineCap = 'round';
  ctx.lineJoin = 'round';
  // worn verge, dark edge, packed earth, cobbles, soft centre highlight
  ctx.strokeStyle = 'rgba(58,40,18,0.2)';
  ctx.lineWidth = T * 0.64;
  ctx.stroke(path);
  ctx.strokeStyle = '#664c2e';
  ctx.lineWidth = T * 0.48;
  ctx.stroke(path);
  ctx.strokeStyle = '#a4875a';
  ctx.lineWidth = T * 0.42;
  ctx.stroke(path);
  const pat = ctx.createPattern(cobbleTile(T), 'repeat');
  if (pat) {
    // patterns live in the current (world) coordinate space: cobbles stay world-aligned
    ctx.strokeStyle = pat;
    ctx.lineWidth = T * 0.36;
    ctx.stroke(path);
  }
  ctx.strokeStyle = 'rgba(255,240,200,0.1)';
  ctx.lineWidth = T * 0.14;
  ctx.stroke(path);
  if (anyBridge) drawBridge(ctx, bridge, T);
  ctx.restore();
}

function drawBridge(ctx: Ctx, bridge: Path2D, T: number): void {
  const k = T / 48;
  ctx.lineCap = 'butt';
  // shadow on the water
  ctx.save();
  ctx.translate(2.5 * k, 3.5 * k);
  ctx.strokeStyle = 'rgba(0,24,48,0.35)';
  ctx.lineWidth = T * 0.54;
  ctx.stroke(bridge);
  ctx.restore();
  // railing posts
  ctx.setLineDash([2.2 * k, 7.5 * k]);
  ctx.strokeStyle = '#3a2412';
  ctx.lineWidth = T * 0.6;
  ctx.stroke(bridge);
  ctx.setLineDash([]);
  ctx.strokeStyle = '#4a2e16';
  ctx.lineWidth = T * 0.5;
  ctx.stroke(bridge);
  ctx.strokeStyle = '#a77a48';
  ctx.lineWidth = T * 0.42;
  ctx.stroke(bridge);
  // plank seams across the deck
  ctx.setLineDash([0.9 * k, 3.4 * k]);
  ctx.strokeStyle = 'rgba(64,38,16,0.75)';
  ctx.lineWidth = T * 0.42;
  ctx.stroke(bridge);
  ctx.setLineDash([]);
  ctx.strokeStyle = 'rgba(255,232,186,0.2)';
  ctx.lineWidth = T * 0.18;
  ctx.stroke(bridge);
  ctx.lineCap = 'round';
}
