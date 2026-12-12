// STUB (art agent replaces the implementation; keep the exported API).
import type { TerrainId } from '../../shared/types';

/** Painted battlefield background (sky/horizon + ground) for a terrain. */
export function battleBackground(terrain: TerrainId, width: number, height: number, seed: number): HTMLCanvasElement {
  void seed;
  const c = document.createElement('canvas');
  c.width = width;
  c.height = height;
  const ctx = c.getContext('2d')!;
  ctx.fillStyle = terrain === 'snow' ? '#dfe8f0' : terrain === 'sand' ? '#d8c27a' : '#4f7a3a';
  ctx.fillRect(0, 0, width, height);
  return c;
}

/** Draw a battlefield obstacle (rock, tree, crystal, bones...) centered on a hex at (cx, cy). size = hex radius. */
export function drawBattleObstacle(ctx: CanvasRenderingContext2D, terrain: TerrainId, cx: number, cy: number, size: number, seed: number): void {
  void terrain; void seed;
  ctx.fillStyle = '#5a5048';
  ctx.beginPath();
  ctx.ellipse(cx, cy, size * 0.7, size * 0.5, 0, 0, Math.PI * 2);
  ctx.fill();
}
