// Fog of war for the adventure view (agent: client-adventure).
// One cached low-resolution alpha mask per terrain chunk (CHUNK_TILES² tiles, R mask pixels per tile)
// combines three layers, all with soft, noise-ragged edges:
//   - unexplored tiles: opaque black,
//   - explored but not currently visible tiles: darkened by DIM_ALPHA,
//   - a vignette that fades the outermost map tiles into the void beyond the map edge.
// Fields are evaluated per mask pixel by bilinear interpolation of a [1 2 1]-blurred tile grid (rounded
// corners), perturbed by a world-anchored tileable noise texture, and the mask is drawn upscaled with
// smoothing. A chunk is rebuilt lazily, only after a tile within 2 tiles of it changed.
import { CHUNK_TILES } from '../../render/terrain';

const CT = CHUNK_TILES;
/** Darkening of explored-but-not-visible tiles. */
export const DIM_ALPHA = 0.45;
const FOG_R = 5, FOG_G = 3, FOG_B = 2;
const SOLID_STYLE = `rgb(${FOG_R},${FOG_G},${FOG_B})`;
const DIM_STYLE = `rgba(${FOG_R},${FOG_G},${FOG_B},${DIM_ALPHA})`;
const NOISE_N = 256;

const DIRTY = 0, SOLID = 1, CLEAR = 2, DIM = 3, MASK = 4;

interface FogChunk {
  state: number;
  canvas: HTMLCanvasElement | null;
  ctx: CanvasRenderingContext2D | null;
  img: ImageData | null;
}

function smooth(a: number, b: number, x: number): number {
  const t = (x - a) / (b - a);
  if (t <= 0) return 0;
  if (t >= 1) return 1;
  return t * t * (3 - 2 * t);
}

function hash2(x: number, y: number, seed: number): number {
  let h = Math.imul(x, 374761393) ^ Math.imul(y, 668265263) ^ Math.imul(seed, 1442695041);
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
}

/** Tileable fractal value noise (NOISE_N² samples, values in [-0.5, 0.5)). */
function makeNoise(seed: number): Float32Array {
  const out = new Float32Array(NOISE_N * NOISE_N);
  const layers: [number, number][] = [[16, 0.5], [8, 0.3], [4, 0.2]];
  for (const [L, amp] of layers) {
    const cells = NOISE_N / L;
    const lat = new Float32Array(cells * cells);
    for (let j = 0; j < cells; j++) for (let i = 0; i < cells; i++) lat[j * cells + i] = hash2(i, j, seed + L);
    for (let y = 0; y < NOISE_N; y++) {
      const gy = y / L, iy = Math.floor(gy);
      let fy = gy - iy;
      fy = fy * fy * (3 - 2 * fy);
      const y0 = iy % cells, y1 = (iy + 1) % cells;
      for (let x = 0; x < NOISE_N; x++) {
        const gx = x / L, ix = Math.floor(gx);
        let fx = gx - ix;
        fx = fx * fx * (3 - 2 * fx);
        const x0 = ix % cells, x1 = (ix + 1) % cells;
        const a = lat[y0 * cells + x0], b = lat[y0 * cells + x1];
        const c = lat[y1 * cells + x0], d = lat[y1 * cells + x1];
        out[y * NOISE_N + x] += amp * (a + (b - a) * fx + (c - a) * fy + (a - b - c + d) * fx * fy);
      }
    }
  }
  for (let i = 0; i < out.length; i++) out[i] -= 0.5;
  return out;
}

export class FogLayer {
  readonly ncx: number;
  readonly ncy: number;
  private chunks: FogChunk[];
  private noise: Float32Array;
  private shown: Uint8Array = new Uint8Array(0);
  private visible: Uint8Array | null = null;
  // scratch grids: raw (CT+4)² and blurred (CT+2)²
  private eRaw = new Float32Array((CT + 4) * (CT + 4));
  private vRaw = new Float32Array((CT + 4) * (CT + 4));
  private eBlur = new Float32Array((CT + 2) * (CT + 2));
  private vBlur = new Float32Array((CT + 2) * (CT + 2));
  /** Milliseconds spent building masks during the last draw (diagnostics). */
  lastBuildMs = 0;

  constructor(readonly width: number, readonly height: number, readonly R = 8, seed = 7) {
    this.ncx = Math.ceil(width / CT);
    this.ncy = Math.ceil(height / CT);
    this.chunks = [];
    for (let i = 0; i < this.ncx * this.ncy; i++) this.chunks.push({ state: DIRTY, canvas: null, ctx: null, img: null });
    this.noise = makeNoise(seed);
  }

  /** Displayed explored bitset and currently visible tiles (null = everything explored counts as visible). */
  setSources(shown: Uint8Array, visible: Uint8Array | null): void {
    this.shown = shown;
    this.visible = visible;
  }

  markAll(): void {
    for (const c of this.chunks) c.state = DIRTY;
  }

  /** A tile's explored/visible state changed: rebuild every chunk whose mask it influences. */
  markTile(i: number): void {
    const tx = i % this.width, ty = (i - tx) / this.width;
    const cx0 = Math.max(0, Math.floor((tx - 2) / CT)), cx1 = Math.min(this.ncx - 1, Math.floor((tx + 2) / CT));
    const cy0 = Math.max(0, Math.floor((ty - 2) / CT)), cy1 = Math.min(this.ncy - 1, Math.floor((ty + 2) / CT));
    for (let cy = cy0; cy <= cy1; cy++) for (let cx = cx0; cx <= cx1; cx++) this.chunks[cy * this.ncx + cx].state = DIRTY;
  }

  /** Mark chunks around tiles whose visibility differs between two visibility arrays. */
  markVisibleDiff(a: Uint8Array | null, b: Uint8Array | null): void {
    if (!a || !b || a.length !== b.length) {
      this.markAll();
      return;
    }
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) this.markTile(i);
  }

  private isShown(x: number, y: number): number {
    if (x < 0 || y < 0 || x >= this.width || y >= this.height) return 0;
    const i = y * this.width + x;
    return (this.shown[i >> 3] >> (i & 7)) & 1;
  }

  private isVisible(x: number, y: number): number {
    if (x < 0 || y < 0 || x >= this.width || y >= this.height) return 0;
    const i = y * this.width + x;
    if (!this.visible) return (this.shown[i >> 3] >> (i & 7)) & 1;
    return this.visible[i];
  }

  private build(cx: number, cy: number, ch: FogChunk): void {
    const G = CT + 4, B = CT + 2;
    const tx0 = cx * CT, ty0 = cy * CT;
    let eSum = 0, vSum = 0;
    for (let j = 0; j < G; j++) {
      for (let i = 0; i < G; i++) {
        const e = this.isShown(tx0 - 2 + i, ty0 - 2 + j);
        const v = e ? this.isVisible(tx0 - 2 + i, ty0 - 2 + j) : 0;
        this.eRaw[j * G + i] = e;
        this.vRaw[j * G + i] = v;
        eSum += e;
        vSum += v;
      }
    }
    const touchesEdge = tx0 - 2 < 0 || ty0 - 2 < 0 || tx0 + CT + 2 > this.width || ty0 + CT + 2 > this.height;
    if (eSum === 0) {
      ch.state = SOLID;
      return;
    }
    if (!touchesEdge && eSum === G * G) {
      if (vSum === G * G) {
        ch.state = CLEAR;
        return;
      }
      if (vSum === 0) {
        ch.state = DIM;
        return;
      }
    }
    // [1 2 1] x [1 2 1] blur onto the tile grid tx0-1 .. tx0+CT
    for (let j = 0; j < B; j++) {
      for (let i = 0; i < B; i++) {
        let es = 0, vs = 0;
        for (let dj = 0; dj < 3; dj++) {
          const wj = dj === 1 ? 2 : 1;
          const row = (j + dj) * G + i;
          es += wj * (this.eRaw[row] + 2 * this.eRaw[row + 1] + this.eRaw[row + 2]);
          vs += wj * (this.vRaw[row] + 2 * this.vRaw[row + 1] + this.vRaw[row + 2]);
        }
        this.eBlur[j * B + i] = es / 16;
        this.vBlur[j * B + i] = vs / 16;
      }
    }
    const R = this.R;
    const M = CT * R + 2;
    if (!ch.canvas) {
      ch.canvas = document.createElement('canvas');
      ch.canvas.width = M;
      ch.canvas.height = M;
      ch.ctx = ch.canvas.getContext('2d');
      ch.img = ch.ctx ? ch.ctx.createImageData(M, M) : null;
    }
    const img = ch.img;
    if (!img || !ch.ctx) {
      ch.state = SOLID;
      return;
    }
    const data = img.data;
    const noise = this.noise;
    const W = this.width, H = this.height;
    const invR = 1 / R;
    for (let j = 0; j < M; j++) {
      const v = ty0 + (j - 0.5) * invR; // world y (tiles) of this mask row's centre
      let fy = v - (ty0 - 1) - 0.5;
      let y0 = Math.floor(fy);
      if (y0 < 0) y0 = 0;
      else if (y0 > B - 2) y0 = B - 2;
      fy -= y0;
      if (fy < 0) fy = 0;
      else if (fy > 1) fy = 1;
      const ny = ((ty0 * R + j - 1) & (NOISE_N - 1)) * NOISE_N;
      const edgeY = Math.min(v, H - v);
      const r0 = y0 * B, r1 = r0 + B;
      for (let i = 0; i < M; i++) {
        const u = tx0 + (i - 0.5) * invR;
        let fx = u - (tx0 - 1) - 0.5;
        let x0 = Math.floor(fx);
        if (x0 < 0) x0 = 0;
        else if (x0 > B - 2) x0 = B - 2;
        fx -= x0;
        if (fx < 0) fx = 0;
        else if (fx > 1) fx = 1;
        const eb = this.eBlur, vb = this.vBlur;
        const ea = eb[r0 + x0] + (eb[r0 + x0 + 1] - eb[r0 + x0]) * fx;
        const ec = eb[r1 + x0] + (eb[r1 + x0 + 1] - eb[r1 + x0]) * fx;
        const e = ea + (ec - ea) * fy;
        const va = vb[r0 + x0] + (vb[r0 + x0 + 1] - vb[r0 + x0]) * fx;
        const vc = vb[r1 + x0] + (vb[r1 + x0 + 1] - vb[r1 + x0]) * fx;
        const vis = va + (vc - va) * fy;
        const n = noise[ny + ((tx0 * R + i - 1) & (NOISE_N - 1))];
        let black = 1 - smooth(0.3, 0.7, e + n * 0.36);
        const edge = 1 - smooth(0.05, 0.95, Math.min(u, W - u, edgeY) + n * 0.4);
        if (edge > black) black = edge;
        const dim = DIM_ALPHA * (1 - smooth(0.32, 0.68, vis + n * 0.22));
        const a = 1 - (1 - black) * (1 - dim);
        const o = (j * M + i) * 4;
        data[o] = FOG_R;
        data[o + 1] = FOG_G;
        data[o + 2] = FOG_B;
        data[o + 3] = a * 255;
      }
    }
    ch.ctx.putImageData(img, 0, 0);
    ch.state = MASK;
  }

  /** Draw the fog for chunks [cx0..cx1] x [cy0..cy1]; ctx in world device pixels, T = device px per tile. */
  draw(ctx: CanvasRenderingContext2D, cx0: number, cy0: number, cx1: number, cy1: number, T: number): void {
    const t0 = performance.now();
    const CP = CT * T;
    const prevSmooth = ctx.imageSmoothingEnabled;
    ctx.imageSmoothingEnabled = true;
    for (let cy = Math.max(0, cy0); cy <= Math.min(this.ncy - 1, cy1); cy++) {
      for (let cx = Math.max(0, cx0); cx <= Math.min(this.ncx - 1, cx1); cx++) {
        const ch = this.chunks[cy * this.ncx + cx];
        if (ch.state === DIRTY) this.build(cx, cy, ch);
        const x = cx * CP, y = cy * CP;
        switch (ch.state) {
          case SOLID:
            ctx.fillStyle = SOLID_STYLE;
            ctx.fillRect(x, y, CP, CP);
            break;
          case DIM:
            ctx.fillStyle = DIM_STYLE;
            ctx.fillRect(x, y, CP, CP);
            break;
          case MASK:
            if (ch.canvas) ctx.drawImage(ch.canvas, 1, 1, CT * this.R, CT * this.R, x, y, CP, CP);
            break;
          default:
            break;
        }
      }
    }
    ctx.imageSmoothingEnabled = prevSmooth;
    this.lastBuildMs = performance.now() - t0;
  }
}
