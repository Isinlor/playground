// =============================================================================
// Banners of Aethra — vision and fog of war (agent: world-rules). SPEC 2.4.
//
// A tile (tx,ty) is within radius r of a source at (x,y) when dx*dx + dy*dy <= (r + 0.5)^2.
// A player's vision is the union of the sources of the player and all alliance members.
// Explored tiles are stored as a bitset (bit i = tile i, see shared/grid.ts).
// =============================================================================
import type { Hero, WorldObject } from './types';
import { VISION_DWELLING, VISION_MINE, VISION_TOWN } from './constants';
import { bitGet, bitSet, footprintTiles } from './grid';
import { heroVision } from './rules';

export interface VisionSource {
  x: number;
  y: number;
  r: number;
}

/**
 * Vision sources of a group of players (a player plus its allies): their heroes (heroVision), owned
 * towns (VISION_TOWN), mines (VISION_MINE) and dwellings (VISION_DWELLING), centered on visit tiles.
 */
export function visionSources(
  playerIds: Set<string>,
  objects: Iterable<WorldObject>,
  heroes: Iterable<Pick<Hero, 'owner' | 'x' | 'y' | 'skills' | 'artifacts'>>,
): VisionSource[] {
  const out: VisionSource[] = [];
  for (const h of heroes) {
    if (playerIds.has(h.owner)) out.push({ x: h.x, y: h.y, r: heroVision(h) });
  }
  for (const o of objects) {
    let r = 0;
    if (o.kind === 'town') r = o.owner !== null && playerIds.has(o.owner) ? VISION_TOWN : 0;
    else if (o.kind === 'mine') r = o.owner !== null && playerIds.has(o.owner) ? VISION_MINE : 0;
    else if (o.kind === 'dwelling') r = o.owner !== null && playerIds.has(o.owner) ? VISION_DWELLING : 0;
    if (r > 0) out.push({ x: o.x, y: o.y, r });
  }
  return out;
}

/** Source centers farther than this from the origin (in tiles) are corrupt and ignored. */
const MAX_SOURCE_COORD = 1 << 20;

/**
 * Calls fn(index) for every in-bounds tile of the disc of radius r around the integer tile (x,y), row by
 * row. NaN / negative radii and non-finite or absurd centers yield nothing.
 */
function forEachDiscTile(width: number, height: number, x: number, y: number, r: number, fn: (i: number) => void): void {
  if (!(r >= 0) || !(Math.abs(x) <= MAX_SOURCE_COORD) || !(Math.abs(y) <= MAX_SOURCE_COORD)) return;
  // Any radius beyond the farthest map tile (Manhattan distance bounds the Euclidean one) changes nothing.
  // Capping it keeps every square below 2^53, so the exact integer comparisons below cannot stall: with an
  // unbounded radius (Infinity, 1e300) `s + 1 === s` and the span loop used to spin forever.
  const reach = Math.max(x, width - 1 - x) + Math.max(y, height - 1 - y) + 1;
  const radius = Math.min(r, Math.max(0, reach));
  const limit = (radius + 0.5) * (radius + 0.5);
  const R = Math.floor(radius + 0.5);
  const y0 = Math.max(0, y - R);
  const y1 = Math.min(height - 1, y + R);
  for (let ty = y0; ty <= y1; ty++) {
    const dy = ty - y;
    const span = Math.floor(Math.sqrt(Math.max(0, limit - dy * dy)));
    // Guard against sqrt rounding: shrink/grow the span until it satisfies the exact inequality.
    let s = span;
    while (s > 0 && s * s + dy * dy > limit) s--;
    while ((s + 1) * (s + 1) + dy * dy <= limit) s++;
    const x0 = Math.max(0, x - s);
    const x1 = Math.min(width - 1, x + s);
    const row = ty * width;
    for (let tx = x0; tx <= x1; tx++) fn(row + tx);
  }
}

/** Currently visible tiles (1 byte per tile, 1 = visible) for a set of sources. */
export function computeVisible(width: number, height: number, sources: VisionSource[]): Uint8Array {
  const vis = new Uint8Array(width * height);
  for (const s of sources) {
    forEachDiscTile(width, height, s.x, s.y, s.r, (i) => {
      vis[i] = 1;
    });
  }
  return vis;
}

/** Sets the bits of a disc in an explored bitset. Returns the newly set tile indices (ascending). */
export function revealDisc(bits: Uint8Array, width: number, height: number, x: number, y: number, r: number): number[] {
  const out: number[] = [];
  forEachDiscTile(width, height, x, y, r, (i) => {
    if (!bitGet(bits, i)) {
      bitSet(bits, i);
      out.push(i);
    }
  });
  return out;
}

/** Marks every visible tile (from computeVisible) as explored. Returns the newly set indices (ascending). */
export function markExplored(bits: Uint8Array, visible: Uint8Array): number[] {
  const out: number[] = [];
  for (let i = 0; i < visible.length; i++) {
    if (visible[i] === 1 && !bitGet(bits, i)) {
      bitSet(bits, i);
      out.push(i);
    }
  }
  return out;
}

/** True if any tile of the object (visit tile or footprint) is set in the explored bitset. */
export function isObjectExplored(obj: Pick<WorldObject, 'kind' | 'x' | 'y'>, bits: Uint8Array, width: number, height: number): boolean {
  const tiles: [number, number][] = [[obj.x, obj.y], ...footprintTiles(obj)];
  for (const [x, y] of tiles) {
    if (x >= 0 && y >= 0 && x < width && y < height && bitGet(bits, y * width + x)) return true;
  }
  return false;
}

/** True if (x,y) is visible in a computeVisible() result. */
export function isTileVisible(visible: Uint8Array, width: number, height: number, x: number, y: number): boolean {
  return x >= 0 && y >= 0 && x < width && y < height && visible[y * width + x] === 1;
}
