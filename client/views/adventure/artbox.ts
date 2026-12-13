// Painted extent of map sprites (agent: client-integration).
// Towns, mines and dwellings are drawn well above their visit tile (the gate / entrance at the bottom of
// the footprint), and big creatures and mounted heroes reach into the row above theirs. Markers that must
// not cover a sprite (the path's target badge, monster word plaques) ask for its painted box: measured
// once per art variant from the real renderer and cached, so it follows the art module without
// hard-coded sizes.
import type { HeroPublic, WorldObject } from '../../../shared/types';
import { OBJECT_FOOTPRINTS } from '../../../shared/grid';
import { playerColor } from '../../../shared/constants';
import { drawMapObject } from '../../render/objects';
import { drawHeroOnMap } from '../../render/heroes';

/** Painted box in tile units relative to the visit tile's top-left corner (top < 0 = above it). */
export interface ArtBox {
  top: number;
  bottom: number;
  left: number;
  right: number;
  /** Horizontal centre of the painted art. */
  cx: number;
}

const cache = new Map<string, ArtBox>();
let scratch: CanvasRenderingContext2D | null = null;

function fortLevel(buildings: readonly string[]): number {
  return buildings.includes('fort3') ? 3 : buildings.includes('fort2') ? 2 : buildings.includes('fort1') ? 1 : 0;
}

function objectKey(obj: WorldObject): string {
  switch (obj.kind) {
    case 'town': return `town|${obj.faction}|${fortLevel(obj.buildings)}`;
    case 'mine': return `mine|${obj.resource}`;
    case 'dwelling': return `dwelling|${obj.creature}`;
    case 'monster': return `monster|${obj.creature}`;
    case 'resource': return `resource|${obj.resource}`;
    case 'statue': return `statue|${obj.stat}`;
    default: return obj.kind;
  }
}

/** Bounds from the footprint alone: the fallback when the art cannot be measured. */
function footprintBox(obj: WorldObject): ArtBox {
  let left = 0, right = 1, top = 0;
  for (const [dx, dy] of OBJECT_FOOTPRINTS[obj.kind]) {
    left = Math.min(left, dx);
    right = Math.max(right, dx + 1);
    top = Math.min(top, dy);
  }
  return { top: top - 0.3, bottom: 1, left, right, cx: (left + right) / 2 };
}

/** Draws one sprite into a scratch canvas (visit tile at a known spot) and scans its alpha. */
function measure(T: number, draw: (ctx: CanvasRenderingContext2D, vx: number, vy: number) => void): ArtBox | null {
  const W = Math.ceil(7 * T), H = Math.ceil(6 * T);
  const vx = Math.round(3 * T), vy = Math.round(4 * T);
  if (!scratch) scratch = document.createElement('canvas').getContext('2d', { willReadFrequently: true });
  const ctx = scratch;
  if (!ctx) return null;
  if (ctx.canvas.width < W || ctx.canvas.height < H) {
    ctx.canvas.width = Math.max(ctx.canvas.width, W);
    ctx.canvas.height = Math.max(ctx.canvas.height, H);
  }
  ctx.setTransform(1, 0, 0, 1, 0, 0);
  ctx.globalAlpha = 1;
  ctx.clearRect(0, 0, W, H);
  draw(ctx, vx, vy);
  const d = ctx.getImageData(0, 0, W, H).data;
  let top = -1, bottom = -1, left = W, right = -1;
  for (let y = 0; y < H; y++) {
    const row = y * W * 4;
    let any = false;
    for (let x = 0; x < W; x++) {
      if (d[row + x * 4 + 3] > 60) {
        any = true;
        if (x < left) left = x;
        if (x > right) right = x;
      }
    }
    if (any) {
      if (top < 0) top = y;
      bottom = y;
    }
  }
  if (top < 0) return null;
  const box: ArtBox = {
    top: (top - vy) / T,
    bottom: (bottom + 1 - vy) / T,
    left: (left - vx) / T,
    right: (right + 1 - vx) / T,
    cx: 0,
  };
  box.cx = (box.left + box.right) / 2;
  return box;
}

function cachedBox(key: string, compute: () => ArtBox | null, fallback: () => ArtBox): ArtBox {
  let box = cache.get(key);
  if (!box) {
    try {
      box = compute() ?? fallback();
    } catch {
      box = fallback();
    }
    cache.set(key, box);
  }
  return box;
}

/** True for objects whose art covers more than their visit tile (towns, mines, dwellings). */
export function isBuilding(obj: WorldObject): boolean {
  return OBJECT_FOOTPRINTS[obj.kind].length > 0;
}

/**
 * Painted box of a map object (cached per art variant). `T` is the tile size to measure at: pass the
 * view's current one so the renderer's sprite caches are reused.
 */
export function objectArtBox(obj: WorldObject, T: number): ArtBox {
  return cachedBox(
    objectKey(obj),
    () => measure(T, (ctx, vx, vy) => drawMapObject(ctx, obj, vx, vy, T, 0, null)),
    () => footprintBox(obj),
  );
}

/** Painted box of a hero on the map (cached per hero class). */
export function heroArtBox(hero: HeroPublic, T: number): ArtBox {
  return cachedBox(
    `hero|${hero.heroClass}`,
    () => measure(T, (ctx, vx, vy) => drawHeroOnMap(ctx, hero, vx, vy, T, playerColor(0), 0, false)),
    () => ({ top: -0.3, bottom: 1, left: 0, right: 1, cx: 0.5 }),
  );
}
