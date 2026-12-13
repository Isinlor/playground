// Cached sprite canvases with an anchor point (agent: map-art).
import { makeCanvas, type Ctx } from '../paint';

export interface Sprite {
  c: HTMLCanvasElement;
  /** Anchor (base point) inside the canvas, in px. */
  ax: number;
  ay: number;
}

/**
 * Create a sprite canvas; `draw` receives a context translated so (0,0) is the anchor. The result is
 * trimmed to its opaque bounding box (anchor adjusted) so blitting it touches as few pixels as possible.
 */
export function makeSprite(w: number, h: number, ax: number, ay: number, draw: (ctx: Ctx) => void): Sprite {
  const [c, ctx] = makeCanvas(w, h);
  ctx.save();
  ctx.translate(ax, ay);
  draw(ctx);
  ctx.restore();
  return trimSprite({ c, ax, ay });
}

function trimSprite(s: Sprite): Sprite {
  const { c } = s;
  const w = c.width, h = c.height;
  if (w === 0 || h === 0) return s;
  const ctx = c.getContext('2d');
  if (!ctx) return s;
  const a = new Uint32Array(ctx.getImageData(0, 0, w, h).data.buffer);
  let x0 = w, y0 = h, x1 = -1, y1 = -1;
  for (let y = 0; y < h; y++) {
    const row = y * w;
    for (let x = 0; x < w; x++) {
      if (a[row + x] >>> 24 > 2) {
        if (x < x0) x0 = x;
        if (x > x1) x1 = x;
        if (y < y0) y0 = y;
        y1 = y;
      }
    }
  }
  if (x1 < 0) return s;
  if (x0 === 0 && y0 === 0 && x1 === w - 1 && y1 === h - 1) {
    pixelCache.set(c, a); // already read back: keep it, a second readback would cost (and warn)
    return s;
  }
  const [t, tctx] = makeCanvas(x1 - x0 + 1, y1 - y0 + 1);
  tctx.drawImage(c, -x0, -y0);
  return { c: t, ax: s.ax - x0, ay: s.ay - y0 };
}

const pixelCache = new WeakMap<HTMLCanvasElement, Uint32Array>();

/** RGBA pixels of a sprite canvas (packed ABGR, not premultiplied); read back at most once per canvas. */
export function spritePixels(s: Sprite): Uint32Array {
  let p = pixelCache.get(s.c);
  if (!p) {
    const w = s.c.width, h = s.c.height;
    const ctx = w > 0 && h > 0 ? s.c.getContext('2d') : null;
    p = ctx ? new Uint32Array(ctx.getImageData(0, 0, w, h).data.buffer) : new Uint32Array(w * h);
    pixelCache.set(s.c, p);
  }
  return p;
}

const spriteCache = new Map<string, Sprite>();

/** Memoised sprite by key. */
export function cachedSprite(key: string, make: () => Sprite): Sprite {
  let s = spriteCache.get(key);
  if (!s) {
    s = make();
    spriteCache.set(key, s);
  }
  return s;
}

/** Soft elliptical shadow centred at (x, y). */
export function softShadow(ctx: Ctx, x: number, y: number, rx: number, ry: number, alpha: number): void {
  const g = ctx.createRadialGradient(x, y, 0, x, y, rx);
  g.addColorStop(0, `rgba(12,18,6,${alpha})`);
  g.addColorStop(0.55, `rgba(12,18,6,${alpha * 0.55})`);
  g.addColorStop(1, 'rgba(12,18,6,0)');
  ctx.save();
  ctx.translate(x, y);
  ctx.scale(1, ry / rx);
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(0, 0, rx, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
}
