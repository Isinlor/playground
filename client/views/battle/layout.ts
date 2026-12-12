// Battle view layout (agent: client-battle). Pure math, no DOM: fits the 15x11 pointy-top hex grid
// into the viewport, converts between hexes and screen pixels, and maps a mouse position inside a hex
// to the neighbor direction of the hovered hex side ("sector"), which picks the melee strike hex.
import { BATTLE_COLS, BATTLE_ROWS, type Hex } from '../../../shared/types';
import { gridPixelSize, hexToPixel, pixelToHex } from '../../../shared/hex';

export interface LayoutInsets {
  top: number;
  bottom: number;
  left: number;
  right: number;
}

export interface BattleLayout {
  /** Canvas size in CSS pixels. */
  width: number;
  height: number;
  /** Hex radius (center to corner) in CSS pixels. */
  size: number;
  /** Top-left corner of the grid's bounding box. */
  ox: number;
  oy: number;
  gridW: number;
  gridH: number;
}

export const MIN_HEX_SIZE = 12;
export const MAX_HEX_SIZE = 72;

/** Fits the grid into the viewport minus the insets (centered in the remaining band). */
export function computeLayout(width: number, height: number, insets: LayoutInsets): BattleLayout {
  const availW = Math.max(1, width - insets.left - insets.right);
  const availH = Math.max(1, height - insets.top - insets.bottom);
  const unit = gridPixelSize(1);
  const fit = Math.min(availW / unit.width, availH / unit.height);
  const size = Math.max(MIN_HEX_SIZE, Math.min(MAX_HEX_SIZE, Math.floor(fit * 4) / 4));
  const g = gridPixelSize(size);
  return {
    width,
    height,
    size,
    ox: Math.round(insets.left + (availW - g.width) / 2),
    oy: Math.round(insets.top + (availH - g.height) / 2),
    gridW: g.width,
    gridH: g.height,
  };
}

/** Insets used by the battle view: the sky band on top, the console at the bottom. */
export function defaultInsets(width: number, height: number, consoleHeight: number): LayoutInsets {
  const side = width < 900 ? 6 : 14;
  return {
    // the painted background's horizon sits at ~18% of the height: keep the grid on the ground
    top: Math.round(Math.max(56, height * 0.185)),
    bottom: Math.round(consoleHeight + Math.max(6, height * 0.012)),
    left: side,
    right: side,
  };
}

/** Center of hex (c, r) in grid units (hex size 1, relative to the grid origin). */
export function hexUnit(c: number, r: number): { x: number; y: number } {
  return hexToPixel(c, r, 1);
}

/** Screen position (CSS px) of a point given in grid units. */
export function toScreen(l: BattleLayout, gx: number, gy: number): { x: number; y: number } {
  return { x: l.ox + gx * l.size, y: l.oy + gy * l.size };
}

/** Center of hex (c, r) in screen pixels. */
export function hexCenter(l: BattleLayout, c: number, r: number): { x: number; y: number } {
  const p = hexToPixel(c, r, l.size);
  return { x: l.ox + p.x, y: l.oy + p.y };
}

/** Hex under a screen point, or null outside the grid. */
export function hexAtPoint(l: BattleLayout, x: number, y: number): Hex | null {
  return pixelToHex(x - l.ox, y - l.oy, l.size);
}

/**
 * Direction index (0..5 in shared/hex.ts order: E, NE, NW, W, SW, SE) of the hex side nearest to a point
 * at offset (dx, dy) from a hex center (screen coordinates, y pointing down).
 */
export function sectorDirection(dx: number, dy: number): number {
  if (dx === 0 && dy === 0) return 3;
  const k = (((Math.round(Math.atan2(dy, dx) / (Math.PI / 3)) % 6) + 6) % 6); // 0:E 1:SE 2:SW 3:W 4:NW 5:NE
  return (6 - k) % 6;
}

/** Screen angle (radians, y down) pointing from a hex toward its neighbor in direction d. */
export function directionAngle(d: number): number {
  return (-(((d % 6) + 6) % 6) * Math.PI) / 3;
}

/** Smallest absolute difference between two angles (radians), in 0..PI. */
export function angleDiff(a: number, b: number): number {
  let d = (a - b) % (Math.PI * 2);
  if (d < -Math.PI) d += Math.PI * 2;
  if (d > Math.PI) d -= Math.PI * 2;
  return Math.abs(d);
}

/** True when the point lies inside the grid's bounding box (used to tell board clicks from margin clicks). */
export function inGridBox(l: BattleLayout, x: number, y: number): boolean {
  return x >= l.ox && y >= l.oy && x <= l.ox + l.gridW && y <= l.oy + l.gridH;
}

export const GRID_COLS = BATTLE_COLS;
export const GRID_ROWS = BATTLE_ROWS;
