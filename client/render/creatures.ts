// Procedural creature art (agent: battle-art).
// A parametric painter turns each creature's CreatureArt hints (body plan, mount, weapon, traits,
// colors, scale) into a layered, shaded, animated figure. Frames are painted once into offscreen
// canvases (per creature / pixel size / facing / pose frame), lit with a top-left rim light, and
// cached, so drawing a unit each frame costs one drawImage plus a cached shadow sprite.
import type { CreatureId } from '../../shared/types';
import { getCreature } from '../../shared/data/creatures';
import { desyncFor, drawShadow, frameSpec, getFrame, getTinted } from './creature/render';

export type CreaturePose = 'idle' | 'move' | 'attack' | 'shoot' | 'cast' | 'hit' | 'dead';

export interface CreatureDrawOptions {
  facing?: 1 | -1;   // 1 = facing right
  pose?: CreaturePose;
  /** Time in seconds. Drives the idle loop and (together with poseT) the move/gait cycle. */
  t?: number;
  /** 0..1 progress through the pose animation. For 'move' it offsets the gait cycle phase.
   *  For 'dead' it defaults to 1 (fully collapsed corpse). */
  poseT?: number;
  tint?: string | null; // flash overlay color (e.g. '#ff0000' when hit, '#ffffff' when selected); '#rrggbb' uses 62% strength, rgba() strings use their own alpha
  alpha?: number;
  /** Draw the soft ground shadow (default true). */
  shadow?: boolean;
}

function deviceScale(ctx: CanvasRenderingContext2D): number {
  const m = ctx.getTransform();
  const s = Math.hypot(m.a, m.b);
  // quantize so tiny transform jitters do not create new cache entries
  return Math.max(0.25, Math.min(4, Math.round(s * 4) / 4 || 1));
}

/** Draw a creature with its feet at (x, y). size = nominal height in px for scale 1.0 (art.scale multiplies it). */
export function drawCreature(ctx: CanvasRenderingContext2D, id: CreatureId, x: number, y: number, size: number, opts: CreatureDrawOptions = {}): void {
  const def = getCreature(id);
  const facing = opts.facing ?? 1;
  const pose = opts.pose ?? 'idle';
  const t = opts.t ?? 0;
  const poseT = opts.poseT ?? (pose === 'dead' ? 1 : 0);
  const s = deviceScale(ctx);
  const sizePx = Math.max(6, Math.round(size * s));
  const spec = frameSpec(def, pose, t, poseT, pose === 'idle' ? desyncFor(x, y) : 0);
  const frame = opts.tint ? getTinted(def, sizePx, facing, spec, opts.tint) : getFrame(def, sizePx, facing, spec);
  const alpha = opts.alpha ?? 1;
  if (alpha <= 0) return;
  const prevAlpha = ctx.globalAlpha;
  if (alpha !== 1) ctx.globalAlpha = prevAlpha * alpha;
  if (opts.shadow !== false) drawShadow(ctx, def, pose, poseT, x, y, size, facing, t);
  const k = sizePx / size; // device pixels per caller unit (== s up to rounding)
  ctx.drawImage(frame.c, x - frame.ox / k, y - frame.oy / k, frame.c.width / k, frame.c.height / k);
  ctx.globalAlpha = prevAlpha;
}

const spriteCache = new Map<string, HTMLCanvasElement>();

/** Cached static idle sprite (for UI cards and map monsters). Canvas is square (size*1.6), feet at bottom-center.
 *  Creatures too large for the square (dragons, riders with lances) are scaled down to fit. */
export function creatureSprite(id: CreatureId, size: number, facing: 1 | -1 = 1): HTMLCanvasElement {
  const key = `${id}|${size}|${facing}`;
  let c = spriteCache.get(key);
  if (!c) {
    const def = getCreature(id);
    c = document.createElement('canvas');
    const side = Math.ceil(size * 1.6);
    c.width = c.height = side;
    const ctx = c.getContext('2d')!;
    const spec = frameSpec(def, 'idle', 0, 0, 0);
    const sizePx = Math.max(6, Math.round(size));
    const frame = getFrame(def, sizePx, facing, spec);
    // fit the frame inside the square, keeping the feet at the bottom center
    const margin = Math.max(1, Math.round(side * 0.02));
    const left = frame.ox, right = frame.c.width - frame.ox, up = frame.oy;
    const below = Math.max(0, frame.c.height - frame.oy);
    const fit = Math.min(1, (side / 2 - margin) / Math.max(left, right, 1), (side - margin * 2) / Math.max(up + below, 1));
    const fx = side / 2, fy = side - margin - below * fit;
    ctx.save();
    ctx.globalAlpha = 1;
    drawShadow(ctx, def, 'idle', 0, fx, fy, size * fit, facing, 0);
    ctx.drawImage(frame.c, fx - frame.ox * fit, fy - frame.oy * fit, frame.c.width * fit, frame.c.height * fit);
    ctx.restore();
    spriteCache.set(key, c);
  }
  return c;
}
