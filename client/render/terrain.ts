// STUB (art agent replaces the implementation; keep the exported API).
import type { DecodedMap } from '../../shared/types';

export const CHUNK_TILES = 16;

export interface TerrainChunk {
  canvas: HTMLCanvasElement;
  /** Pixel offset of the canvas origin relative to the chunk's top-left tile corner (<= 0 when the canvas has margins). */
  ox: number;
  oy: number;
}

/** Bakes terrain, roads and obstacles (forests, mountains, rocks) into cached chunk canvases. */
export class TerrainRenderer {
  readonly tile: number;
  private cache = new Map<number, TerrainChunk>();
  constructor(readonly map: DecodedMap, readonly seed: number, tile = 48) {
    this.tile = tile;
  }
  /** Chunk (cx, cy) covers tiles [cx*CHUNK_TILES, (cx+1)*CHUNK_TILES) x [cy*CHUNK_TILES, ...). Draw chunks top-to-bottom. */
  getChunk(cx: number, cy: number): TerrainChunk {
    const key = cy * 10000 + cx;
    let ch = this.cache.get(key);
    if (!ch) {
      const canvas = document.createElement('canvas');
      canvas.width = CHUNK_TILES * this.tile;
      canvas.height = CHUNK_TILES * this.tile;
      const ctx = canvas.getContext('2d')!;
      const colors = ['#4f8a3a', '#8a6f4d', '#d8c27a', '#e8eef5', '#4a5a3a', '#7a6a55', '#5a2a1a', '#2a5a9a'];
      for (let y = 0; y < CHUNK_TILES; y++) for (let x = 0; x < CHUNK_TILES; x++) {
        const tx = cx * CHUNK_TILES + x, ty = cy * CHUNK_TILES + y;
        if (tx >= this.map.width || ty >= this.map.height) continue;
        const i = ty * this.map.width + tx;
        ctx.fillStyle = colors[this.map.terrain[i]] ?? '#000';
        ctx.fillRect(x * this.tile, y * this.tile, this.tile, this.tile);
        if (this.map.obstacles[i]) { ctx.fillStyle = 'rgba(0,0,0,0.4)'; ctx.fillRect(x * this.tile + 8, y * this.tile + 8, this.tile - 16, this.tile - 16); }
      }
      ch = { canvas, ox: 0, oy: 0 };
      this.cache.set(key, ch);
    }
    return ch;
  }
  /** Optional animated overlay (e.g. water shimmer) for the visible tile rect; called every frame after chunks. */
  drawAnimated(_ctx: CanvasRenderingContext2D, _x0: number, _y0: number, _x1: number, _y1: number, _t: number): void {}
  invalidate(): void {
    this.cache.clear();
  }
}
