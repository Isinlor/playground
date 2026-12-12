// STUB (art agent replaces the implementation; keep the exported API).
import type { PlayerColor } from '../../shared/constants';
import type { FactionId, HeroPublic } from '../../shared/types';

/** Draw a mounted hero with a banner in the player's color. (px,py) = top-left of the hero's tile. */
export function drawHeroOnMap(ctx: CanvasRenderingContext2D, hero: HeroPublic, px: number, py: number, tile: number, color: PlayerColor, t: number, moving: boolean): void {
  void t; void moving;
  ctx.fillStyle = color.main;
  ctx.beginPath();
  ctx.arc(px + tile / 2, py + tile / 2, tile * 0.35, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = '#fff';
  ctx.fillRect(px + tile / 2 + hero.facing * 6, py + tile * 0.3, 4, 4);
}

const cache = new Map<string, HTMLCanvasElement>();

/** Cached procedural hero portrait (square canvas of `size` px). */
export function heroPortrait(hero: { portrait: number; faction: FactionId; heroClass: string }, size: number): HTMLCanvasElement {
  const key = `${hero.portrait}|${hero.faction}|${hero.heroClass}|${size}`;
  let c = cache.get(key);
  if (!c) {
    c = document.createElement('canvas');
    c.width = c.height = size;
    const ctx = c.getContext('2d')!;
    ctx.fillStyle = '#3d2a1a';
    ctx.fillRect(0, 0, size, size);
    ctx.fillStyle = '#e0b48a';
    ctx.beginPath();
    ctx.arc(size / 2, size * 0.45, size * 0.25, 0, Math.PI * 2);
    ctx.fill();
    cache.set(key, c);
  }
  return c;
}
