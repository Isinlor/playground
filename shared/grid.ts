// Adventure-map tile helpers (CONTRACT FILE).
// Tiles are square, row-major: index = y * width + x. Movement is 8-directional.
import type { DecodedMap, MapStatic, ObjKind, WorldObject } from './types';

export function decodeMap(m: MapStatic): DecodedMap {
  const n = m.width * m.height;
  const terrain = new Uint8Array(n);
  const obstacles = new Uint8Array(n);
  const roads = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    terrain[i] = m.terrain.charCodeAt(i) - 48;
    obstacles[i] = m.obstacles.charCodeAt(i) - 48;
    roads[i] = m.roads.charCodeAt(i) - 48;
  }
  return { width: m.width, height: m.height, terrain, obstacles, roads };
}

/** Encode a layer of small integers (0..9) as a digit string. */
export function encodeLayer(arr: ArrayLike<number>): string {
  let s = '';
  const CHUNK = 4096;
  for (let i = 0; i < arr.length; i += CHUNK) {
    const part: number[] = [];
    for (let j = i; j < Math.min(arr.length, i + CHUNK); j++) part.push(48 + arr[j]);
    s += String.fromCharCode(...part);
  }
  return s;
}

export function encodeMap(d: DecodedMap, name: string, seed: number): MapStatic {
  return {
    name, seed, width: d.width, height: d.height,
    terrain: encodeLayer(d.terrain), obstacles: encodeLayer(d.obstacles), roads: encodeLayer(d.roads),
  };
}

export function tileIndex(width: number, x: number, y: number): number {
  return y * width + x;
}

export function inMapBounds(m: { width: number; height: number }, x: number, y: number): boolean {
  return x >= 0 && y >= 0 && x < m.width && y < m.height;
}

/** 8 directions; first 4 are orthogonal. */
export const DIRS8: readonly [number, number][] = [
  [1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1],
];

export function chebyshev(ax: number, ay: number, bx: number, by: number): number {
  return Math.max(Math.abs(ax - bx), Math.abs(ay - by));
}

/** Blocked footprint tiles of each object kind, as offsets from the visit tile (visit tile excluded).
 *  town: 3 wide x 2 tall with the gate (visit tile) at bottom-center.
 *  mine/dwelling: 2x2 with the entrance at bottom-right. Others occupy only their visit tile. */
export const OBJECT_FOOTPRINTS: Record<ObjKind, readonly [number, number][]> = {
  town: [[-1, -1], [0, -1], [1, -1], [-1, 0], [1, 0]],
  mine: [[-1, 0], [-1, -1], [0, -1]],
  dwelling: [[-1, 0], [-1, -1], [0, -1]],
  resource: [], chest: [], artifact: [], monster: [], shrine: [], statue: [], well: [], portal: [],
};

/** Blocked footprint tiles for an object (absolute coordinates, may be out of bounds). */
export function footprintTiles(obj: Pick<WorldObject, 'kind' | 'x' | 'y'>): [number, number][] {
  return OBJECT_FOOTPRINTS[obj.kind].map(([dx, dy]) => [obj.x + dx, obj.y + dy] as [number, number]);
}

// ----- Bitsets (explored tiles) -----

export function newBitset(nbits: number): Uint8Array {
  return new Uint8Array(Math.ceil(nbits / 8));
}

export function bitGet(bits: Uint8Array, i: number): boolean {
  return (bits[i >> 3] & (1 << (i & 7))) !== 0;
}

export function bitSet(bits: Uint8Array, i: number): void {
  bits[i >> 3] |= 1 << (i & 7);
}

export function bitsetToBase64(bits: Uint8Array): string {
  let bin = '';
  const CHUNK = 4096;
  for (let i = 0; i < bits.length; i += CHUNK) {
    bin += String.fromCharCode(...bits.subarray(i, Math.min(bits.length, i + CHUNK)));
  }
  return btoa(bin);
}

export function base64ToBitset(b64: string, nbits: number): Uint8Array {
  const out = newBitset(nbits);
  const bin = atob(b64);
  for (let i = 0; i < Math.min(bin.length, out.length); i++) out[i] = bin.charCodeAt(i);
  return out;
}
