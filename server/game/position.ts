// =============================================================================
// Hero placement helpers (agent: server-core): moving a hero to a tile (with explored-tile updates),
// finding a free spot near a town gate, and finding a random safe tile for respawns.
// =============================================================================
import type { Hero } from '../../shared/types';
import { nearestFreeTile, type Point } from '../../shared/pathfinding';
import { heroVision } from '../../shared/rules';
import type { CoreContext } from '../context';
import { heroAt, navFor } from './queries';

/** Explores the hero's vision disc for its owner and all alliance members. */
export function revealAround(ctx: CoreContext, hero: Hero): void {
  ctx.core.explored.revealForGroup(hero.owner, hero.x, hero.y, heroVision(hero));
}

/** Moves a hero to (x,y) (no checks, facing unchanged) and explores around it. */
export function placeHero(ctx: CoreContext, hero: Hero, x: number, y: number): void {
  hero.x = x;
  hero.y = y;
  revealAround(ctx, hero);
  ctx.markDirty();
}

/**
 * The tile (x,y) itself when it is walkable and no other hero stands there (object visit tiles such as
 * a town gate are fine), else the nearest free passable tile within `radius` (no object, no hero, not
 * guarded by monsters). `self` is the hero being placed (never an obstacle for itself).
 */
export function freeSpotNear(ctx: CoreContext, self: Hero | null, x: number, y: number, radius: number): Point | null {
  const nav = navFor(ctx, self);
  if (x < 0 || y < 0 || x >= nav.width || y >= nav.height) return null;
  if (nav.blocked[y * nav.width + x] === 0 && !heroAt(ctx.world, x, y, self ? self.id : null)) return { x, y };
  return nearestFreeTile(nav, x, y, radius);
}

/** Chebyshev distance a respawned hero keeps from every monster. */
const SAFE_MONSTER_DISTANCE = 3;

/**
 * A random free passable tile with no monster within SAFE_MONSTER_DISTANCE tiles (and no object or
 * hero on it), or null if the map has none.
 */
export function randomSafeTile(ctx: CoreContext, self: Hero | null): Point | null {
  const nav = navFor(ctx, self);
  const w = nav.width;
  const h = nav.height;
  const nearMonster = new Uint8Array(w * h);
  for (const o of Object.values(ctx.world.objects)) {
    if (o.kind !== 'monster') continue;
    for (let y = Math.max(0, o.y - SAFE_MONSTER_DISTANCE); y <= Math.min(h - 1, o.y + SAFE_MONSTER_DISTANCE); y++) {
      for (let x = Math.max(0, o.x - SAFE_MONSTER_DISTANCE); x <= Math.min(w - 1, o.x + SAFE_MONSTER_DISTANCE); x++) {
        nearMonster[y * w + x] = 1;
      }
    }
  }
  const candidates: number[] = [];
  for (let i = 0; i < w * h; i++) {
    if (nav.blocked[i] || nav.occupied[i] || nav.guarded[i] || nearMonster[i]) continue;
    candidates.push(i);
  }
  if (candidates.length === 0) return null;
  const i = ctx.rng.pick(candidates);
  return { x: i % w, y: Math.floor(i / w) };
}
