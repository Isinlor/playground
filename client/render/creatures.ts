// STUB (art agent replaces the implementation; keep the exported API).
import type { CreatureId } from '../../shared/types';
import { getCreature } from '../../shared/data/creatures';

export type CreaturePose = 'idle' | 'move' | 'attack' | 'shoot' | 'cast' | 'hit' | 'dead';

export interface CreatureDrawOptions {
  facing?: 1 | -1;   // 1 = facing right
  pose?: CreaturePose;
  t?: number;         // time in seconds (idle animation)
  poseT?: number;     // 0..1 progress through the pose animation
  tint?: string | null; // flash overlay color (e.g. '#ff0000' when hit, '#ffffff' when selected)
  alpha?: number;
}

/** Draw a creature with its feet at (x, y). size = nominal height in px for scale 1.0 (art.scale multiplies it). */
export function drawCreature(ctx: CanvasRenderingContext2D, id: CreatureId, x: number, y: number, size: number, opts: CreatureDrawOptions = {}): void {
  const def = getCreature(id);
  const h = size * def.art.scale;
  ctx.save();
  ctx.globalAlpha = opts.alpha ?? 1;
  ctx.fillStyle = def.art.primary;
  ctx.fillRect(x - h * 0.25, y - h, h * 0.5, h);
  ctx.fillStyle = def.art.accent;
  ctx.fillRect(x + (opts.facing ?? 1) * h * 0.1 - 2, y - h * 0.85, 4, 4);
  ctx.restore();
}

const cache = new Map<string, HTMLCanvasElement>();

/** Cached static idle sprite (for UI cards and map monsters). Canvas is square (size*1.6), feet at bottom-center. */
export function creatureSprite(id: CreatureId, size: number, facing: 1 | -1 = 1): HTMLCanvasElement {
  const key = `${id}|${size}|${facing}`;
  let c = cache.get(key);
  if (!c) {
    c = document.createElement('canvas');
    c.width = c.height = Math.ceil(size * 1.6);
    drawCreature(c.getContext('2d')!, id, c.width / 2, c.height - 2, size, { facing });
    cache.set(key, c);
  }
  return c;
}
