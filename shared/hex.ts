// Battle hex grid math (CONTRACT FILE).
// Grid: 15 columns x 11 rows, POINTY-TOP hexes, "odd-r" offset layout (odd rows shifted right by half a hex).
// Hex index = r * 15 + c. Side 0 (attacker) deploys in column 0, side 1 (defender) in column 14.
import { BATTLE_COLS, BATTLE_ROWS, type Hex } from './types';

export const HEX_COUNT = BATTLE_COLS * BATTLE_ROWS;

export function hexIndex(c: number, r: number): number {
  return r * BATTLE_COLS + c;
}

export function hexFromIndex(i: number): Hex {
  return { c: i % BATTLE_COLS, r: Math.floor(i / BATTLE_COLS) };
}

export function inBattleBounds(c: number, r: number): boolean {
  return c >= 0 && c < BATTLE_COLS && r >= 0 && r < BATTLE_ROWS;
}

export function sameHex(a: Hex, b: Hex): boolean {
  return a.c === b.c && a.r === b.r;
}

// Neighbor offsets for odd-r layout, in direction order:
// 0 = E, 1 = NE, 2 = NW, 3 = W, 4 = SW, 5 = SE
const EVEN_ROW_DIRS: readonly [number, number][] = [[1, 0], [0, -1], [-1, -1], [-1, 0], [-1, 1], [0, 1]];
const ODD_ROW_DIRS: readonly [number, number][] = [[1, 0], [1, -1], [0, -1], [-1, 0], [0, 1], [1, 1]];

/** Neighbor in direction d (0..5), may be out of bounds. */
export function hexNeighbor(h: Hex, d: number): Hex {
  const dirs = h.r & 1 ? ODD_ROW_DIRS : EVEN_ROW_DIRS;
  const [dc, dr] = dirs[((d % 6) + 6) % 6];
  return { c: h.c + dc, r: h.r + dr };
}

/** In-bounds neighbors. */
export function hexNeighbors(h: Hex): Hex[] {
  const out: Hex[] = [];
  for (let d = 0; d < 6; d++) {
    const n = hexNeighbor(h, d);
    if (inBattleBounds(n.c, n.r)) out.push(n);
  }
  return out;
}

export interface Cube { x: number; y: number; z: number; }

export function offsetToCube(h: Hex): Cube {
  const x = h.c - (h.r - (h.r & 1)) / 2;
  const z = h.r;
  return { x, y: -x - z, z };
}

export function cubeToOffset(cube: Cube): Hex {
  const r = cube.z;
  const c = cube.x + (r - (r & 1)) / 2;
  return { c, r };
}

export function hexDistance(a: Hex, b: Hex): number {
  const ca = offsetToCube(a);
  const cb = offsetToCube(b);
  return Math.max(Math.abs(ca.x - cb.x), Math.abs(ca.y - cb.y), Math.abs(ca.z - cb.z));
}

export function areAdjacent(a: Hex, b: Hex): boolean {
  return hexDistance(a, b) === 1;
}

/** Direction index (0..5) from a to adjacent b, or -1 if not adjacent. */
export function hexDirectionTo(a: Hex, b: Hex): number {
  for (let d = 0; d < 6; d++) {
    const n = hexNeighbor(a, d);
    if (n.c === b.c && n.r === b.r) return d;
  }
  return -1;
}

/** The hex directly behind `target` as seen from adjacent `attacker` (null if not adjacent or out of bounds). */
export function hexBehind(attacker: Hex, target: Hex): Hex | null {
  const d = hexDirectionTo(attacker, target);
  if (d < 0) return null;
  const b = hexNeighbor(target, d);
  return inBattleBounds(b.c, b.r) ? b : null;
}

/** All in-bounds hexes within `radius` of center (including center). */
export function hexesInRadius(center: Hex, radius: number): Hex[] {
  const out: Hex[] = [];
  for (let r = 0; r < BATTLE_ROWS; r++) {
    for (let c = 0; c < BATTLE_COLS; c++) {
      if (hexDistance(center, { c, r }) <= radius) out.push({ c, r });
    }
  }
  return out;
}

// ----- Pixel layout (pointy-top) ---------------------------------------------------
// size = hex radius (center to corner). Hex width = sqrt(3)*size, row spacing = 1.5*size.
// Hex (0,0) center is at (width/2, size) relative to the grid origin.

export const SQRT3 = Math.sqrt(3);

export function hexWidth(size: number): number {
  return SQRT3 * size;
}

/** Pixel size of the whole grid for a given hex size. */
export function gridPixelSize(size: number): { width: number; height: number } {
  return { width: hexWidth(size) * (BATTLE_COLS + 0.5), height: size * 2 + (BATTLE_ROWS - 1) * 1.5 * size };
}

/** Center of hex (c,r) in pixels relative to the grid origin. */
export function hexToPixel(c: number, r: number, size: number): { x: number; y: number } {
  const w = hexWidth(size);
  return { x: w * (c + 0.5 * (r & 1)) + w / 2, y: size + r * 1.5 * size };
}

/** Hex under pixel (x,y) relative to the grid origin, or null if outside the grid. */
export function pixelToHex(x: number, y: number, size: number): Hex | null {
  const w = hexWidth(size);
  const px = x - w / 2;
  const py = y - size;
  const qf = ((SQRT3 / 3) * px - (1 / 3) * py) / size;
  const rf = ((2 / 3) * py) / size;
  // cube round
  const xf = qf;
  const zf = rf;
  const yf = -xf - zf;
  let rx = Math.round(xf);
  let ry = Math.round(yf);
  let rz = Math.round(zf);
  const dx = Math.abs(rx - xf);
  const dy = Math.abs(ry - yf);
  const dz = Math.abs(rz - zf);
  if (dx > dy && dx > dz) rx = -ry - rz;
  else if (dy > dz) ry = -rx - rz;
  else rz = -rx - ry;
  const h = cubeToOffset({ x: rx, y: ry, z: rz });
  return inBattleBounds(h.c, h.r) ? h : null;
}

/** The 6 corner points of a pointy-top hex centered at (cx, cy). */
export function hexCorners(cx: number, cy: number, size: number): { x: number; y: number }[] {
  const pts: { x: number; y: number }[] = [];
  for (let i = 0; i < 6; i++) {
    const angle = (Math.PI / 180) * (60 * i - 30);
    pts.push({ x: cx + size * Math.cos(angle), y: cy + size * Math.sin(angle) });
  }
  return pts;
}
