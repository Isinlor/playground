// Flat terrain colours for the minimap and for the low-resolution placeholder that stands in for terrain
// chunks that are not baked yet (agent: client-adventure). Pure data, no DOM. The base colours match the
// average colours of the procedural terrain textures in client/render/map/textures.ts.
import type { DecodedMap } from '../../../shared/types';

export type RGB = [number, number, number];

/** Average colour per terrain (TERRAIN_IDS order). */
export const TERRAIN_RGB: readonly RGB[] = [
  [71, 141, 46], // grass
  [133, 101, 65], // dirt
  [217, 188, 126], // sand
  [228, 236, 246], // snow
  [62, 71, 43], // swamp
  [144, 124, 88], // rough
  [86, 44, 30], // lava
  [44, 98, 156], // water
];

const FOREST: RGB = [26, 66, 26];
const MOUNTAIN: RGB = [118, 104, 88];
const ROCKS: RGB = [128, 120, 108];
const ROAD: RGB = [205, 176, 122];

function mixRGB(a: RGB, b: RGB, t: number): RGB {
  return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
}

/** Small deterministic per-tile hash in [0, 1). */
export function tileHash(x: number, y: number): number {
  let h = Math.imul(x | 0, 374761393) ^ Math.imul(y | 0, 668265263);
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
}

/** Colour of one map tile: terrain, darker obstacles, lighter roads, a little per-tile variation. */
export function tileColor(map: DecodedMap, x: number, y: number, jitter = 0.06): RGB {
  const i = y * map.width + x;
  const base = TERRAIN_RGB[map.terrain[i]] ?? TERRAIN_RGB[0];
  let c: RGB;
  switch (map.obstacles[i]) {
    case 1:
      c = mixRGB(base, FOREST, 0.72);
      break;
    case 2:
      c = mixRGB(base, MOUNTAIN, 0.7);
      break;
    case 3:
      c = mixRGB(base, ROCKS, 0.5);
      break;
    default:
      c = map.roads[i] === 1 ? mixRGB(base, ROAD, 0.62) : [base[0], base[1], base[2]];
  }
  const k = 1 + (tileHash(x, y) - 0.5) * 2 * jitter;
  return [Math.min(255, c[0] * k), Math.min(255, c[1] * k), Math.min(255, c[2] * k)];
}

/** RGBA pixels (1 per tile) of the whole map. */
export function mapPixels(map: DecodedMap, jitter = 0.06): Uint8ClampedArray {
  const out = new Uint8ClampedArray(map.width * map.height * 4);
  for (let y = 0; y < map.height; y++) {
    for (let x = 0; x < map.width; x++) {
      const c = tileColor(map, x, y, jitter);
      const o = (y * map.width + x) * 4;
      out[o] = c[0];
      out[o + 1] = c[1];
      out[o + 2] = c[2];
      out[o + 3] = 255;
    }
  }
  return out;
}
