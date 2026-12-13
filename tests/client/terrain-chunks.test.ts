// Chunk geometry of the adventure-map terrain renderer (client/render/terrain.ts), tested in Node with a
// minimal fake canvas: createImageData / getImageData / putImageData / clearRect keep real pixels, every
// other canvas call is a no-op. Only the per-pixel ground therefore reaches a chunk canvas, which is what
// these tests compare.
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import type { DecodedMap } from '../../shared/types';
import { CHUNK_TILES, TerrainRenderer } from '../../client/render/terrain';

/** Callable, constructible no-op whose every property is itself (stands in for gradients, patterns, Path2D). */
const NOOP: unknown = new Proxy(function () {}, {
  get: (_t, p) => (p === Symbol.toPrimitive ? () => 0 : NOOP),
  apply: () => NOOP,
  construct: () => NOOP as object,
});

interface Img { width: number; height: number; data: Uint8ClampedArray }

class FakeCanvas {
  private w = 300;
  private h = 150;
  private px: Uint8ClampedArray | null = null;
  private ctx: unknown = null;
  get width(): number { return this.w; }
  set width(v: number) { this.w = Math.max(0, Math.floor(v)); this.px = null; }
  get height(): number { return this.h; }
  set height(v: number) { this.h = Math.max(0, Math.floor(v)); this.px = null; }
  /** RGBA pixels, row-major; a resized canvas starts transparent. */
  pixels(): Uint8ClampedArray { return (this.px ??= new Uint8ClampedArray(this.w * this.h * 4)); }
  getContext(): unknown { return (this.ctx ??= fakeContext(this)); }
}

/** Copies the overlap of a w x h block between two RGBA buffers (positions may lie partly outside). */
function blit(src: Uint8ClampedArray, sw: number, sh: number, sx: number, sy: number,
  dst: Uint8ClampedArray, dw: number, dh: number, dx: number, dy: number, w: number, h: number): void {
  const x0 = Math.max(0, -sx, -dx), x1 = Math.min(w, sw - sx, dw - dx);
  if (x1 <= x0) return;
  for (let r = 0; r < h; r++) {
    const ys = sy + r, yd = dy + r;
    if (ys < 0 || yd < 0 || ys >= sh || yd >= dh) continue;
    const s = (ys * sw + sx + x0) * 4;
    dst.set(src.subarray(s, s + (x1 - x0) * 4), (yd * dw + dx + x0) * 4);
  }
}

function fakeContext(cv: FakeCanvas): unknown {
  const own: Record<PropertyKey, unknown> = {
    canvas: cv,
    globalAlpha: 1,
    createImageData: (w: number, h: number): Img => ({ width: w, height: h, data: new Uint8ClampedArray(w * h * 4) }),
    getImageData: (x: number, y: number, w: number, h: number): Img => {
      const img = { width: w, height: h, data: new Uint8ClampedArray(w * h * 4) };
      blit(cv.pixels(), cv.width, cv.height, x, y, img.data, w, h, 0, 0, w, h);
      return img;
    },
    putImageData: (img: Img, x: number, y: number): void => {
      blit(img.data, img.width, img.height, 0, 0, cv.pixels(), cv.width, cv.height, x, y, img.width, img.height);
    },
    clearRect: (x: number, y: number, w: number, h: number): void => {
      blit(new Uint8ClampedArray(w * h * 4), w, h, 0, 0, cv.pixels(), cv.width, cv.height, x, y, w, h);
    },
  };
  return new Proxy(own, { get: (t, p) => (p in t ? t[p] : NOOP) });
}

const g = globalThis as Record<string, unknown>;
const saved = { document: g.document, Path2D: g.Path2D };

beforeAll(() => {
  g.document = { createElement: () => new FakeCanvas() };
  g.Path2D = NOOP;
});

afterAll(() => {
  g.document = saved.document;
  g.Path2D = saved.Path2D;
});

function hash(x: number, y: number): number {
  let h = Math.imul(x, 374761393) ^ Math.imul(y, 668265263);
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  return (h ^ (h >>> 16)) >>> 0;
}

/**
 * Terrain in 3 x 3 tile blocks (pure tiles inside a block take the fast path, block borders the full path),
 * all 8 terrains including water and lava, forests / mountains / rocks on some land tiles, and two roads
 * that cross every chunk join.
 */
function testMap(w: number, h: number): DecodedMap {
  const n = w * h;
  const m: DecodedMap = { width: w, height: h, terrain: new Uint8Array(n), obstacles: new Uint8Array(n), roads: new Uint8Array(n) };
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      const i = y * w + x;
      const t = hash(Math.floor(x / 3), Math.floor(y / 3)) % 8;
      m.terrain[i] = t;
      const o = hash(x + 101, y + 7) % 9;
      if (t !== 7 && o < 3) m.obstacles[i] = o + 1;
    }
  }
  for (let y = 0; y < h; y++) m.roads[y * w + 9] = 1;
  for (let k = 0; k < Math.min(w, h); k++) m.roads[k * w + k] = 1;
  for (let i = 0; i < n; i++) if (m.roads[i]) m.obstacles[i] = 0;
  return m;
}

describe('terrain chunk bottom margin', () => {
  const CT = CHUNK_TILES;
  // chunk rows of 16, 16 and 4 tiles; chunk columns of 16, 16 and 8 tiles
  const map = testMap(40, 36);
  const ncx = Math.ceil(map.width / CT), ncy = Math.ceil(map.height / CT);

  for (const T of [48, 72]) {
    it(`holds the first ground rows of the chunk row below, opaque (tile ${T} px)`, () => {
      const tr = new TerrainRenderer(map, 7, T);
      for (let cy = 0; cy + 1 < ncy; cy++) {
        for (let cx = 0; cx < ncx; cx++) {
          const ch = tr.getChunk(cx, cy);
          const side = -ch.ox, top = -ch.oy;
          const W = CT * T + 2 * side;
          const a = ch.canvas as unknown as FakeCanvas;
          expect(a.width).toBe(W);
          expect(a.height, `chunk ${cx},${cy}`).toBe(top + CT * T + side);
          const b = tr.getChunk(cx, cy + 1).canvas as unknown as FakeCanvas;
          const pa = a.pixels(), pb = b.pixels();
          // painted columns: the chunk's own plus the side margins that lie inside the map
          const tx0 = cx * CT;
          const vw = Math.min(CT, map.width - tx0) * T;
          const xa = tx0 > 0 ? 0 : side, xb = side + vw + (tx0 + CT < map.width ? side : 0);
          let differ = 0, wrongAlpha = 0;
          const colours = new Set<number>();
          for (let r = 0; r < side; r++) {
            const ra = (top + CT * T + r) * W * 4, rb = (top + r) * W * 4;
            for (let x = 0; x < W; x++) {
              const i = ra + x * 4, j = rb + x * 4;
              if (pa[i] !== pb[j] || pa[i + 1] !== pb[j + 1] || pa[i + 2] !== pb[j + 2] || pa[i + 3] !== pb[j + 3]) differ++;
              if (pa[i + 3] !== (x >= xa && x < xb ? 255 : 0)) wrongAlpha++;
              colours.add(pa[i] | (pa[i + 1] << 8) | (pa[i + 2] << 16));
            }
          }
          expect({ chunk: `${cx},${cy}`, differ, wrongAlpha }).toEqual({ chunk: `${cx},${cy}`, differ: 0, wrongAlpha: 0 });
          // the margin carries real ground (varied colours), so the comparison above is not vacuous
          expect(colours.size).toBeGreaterThan(50);
        }
      }
    });
  }

  it('is left out on the last chunk row, whose canvas keeps its height', () => {
    const T = 48;
    const tr = new TerrainRenderer(map, 7, T);
    for (let cx = 0; cx < ncx; cx++) {
      const ch = tr.getChunk(cx, ncy - 1);
      expect(ch.canvas.height).toBe(-ch.oy + CT * T);
      expect(ch.canvas.width).toBe(CT * T - 2 * ch.ox);
    }
  });
});
