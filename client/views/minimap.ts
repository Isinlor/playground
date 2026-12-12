// =============================================================================
// Minimap (agent: client-adventure).
// A ~240x240 canvas in #minimap-wrap, painted at device resolution with one colour per tile (nearest
// sampling, so every pixel stays crisp): terrain (darker obstacles, lighter roads), fog (unexplored black,
// explored-but-not-visible dimmed), towns / mines / dwellings in their owners' colours, heroes as dots in
// player colours (animated positions while walking), and the adventure view's viewport rectangle.
// Click or drag to move the camera. Reads the shared adventure view state (./adventure/shared).
// Hooks: #minimap-wrap > .minimap-frame > canvas#minimap-canvas
// =============================================================================
import type { UIBridge } from '../bridge';
import type { Store } from '../store';
import type { WorldObject } from '../../shared/types';
import { playerColor } from '../../shared/constants';
import { footprintTiles } from '../../shared/grid';
import { tileColor } from './adventure/palette';
import { viewState } from './adventure/shared';

const MAX_SIZE = 240;
const UNEXPLORED: [number, number, number] = [9, 7, 5];
const DIM = 0.62; // brightness of explored but not currently visible tiles

let styleInstalled = false;
function installStyle(): void {
  if (styleInstalled) return;
  styleInstalled = true;
  const css = `
.minimap-frame { position: relative; margin: 0 auto; padding: 3px; border-radius: 5px; line-height: 0;
  background: linear-gradient(155deg, #f6e4a6 0%, #c9a24a 30%, #7c5c22 62%, #caa556 100%);
  box-shadow: 0 0 0 1px #140c05, 0 3px 8px rgba(0,0,0,0.65); }
.minimap-frame::after { content: ''; position: absolute; inset: 3px; border-radius: 2px; pointer-events: none;
  box-shadow: inset 0 0 0 1px rgba(20,12,5,0.9), inset 0 0 10px rgba(0,0,0,0.55); }
.minimap-frame canvas { display: block; border-radius: 2px; background: #050302; cursor: crosshair;
  image-rendering: pixelated; touch-action: none; }
`;
  const el = document.createElement('style');
  el.dataset.owner = 'client-adventure';
  el.textContent = css;
  document.head.appendChild(el);
}

class Minimap {
  private frame: HTMLDivElement;
  private canvas: HTMLCanvasElement;
  private ctx: CanvasRenderingContext2D;
  private layer: HTMLCanvasElement;
  private layerCtx: CanvasRenderingContext2D;
  private layerImg: ImageData | null = null;
  /** Terrain colour per device pixel (RGB triplets) and tile index per device pixel. */
  private base: Uint8ClampedArray = new Uint8ClampedArray(0);
  private pixTile: Int32Array = new Int32Array(0);
  private cssSize = 0;
  private S = 0; // device px
  private dpr = 1;
  private scale = 1; // device px per tile
  private offX = 0;
  private offY = 0;
  private mapKey = '';
  private layerDirty = true;
  private drawn = { cam: -1, anim: -1, shown: -1, visible: -1, sel: '' as string | null, blink: -1 };
  private dragging: number | null = null;
  private raf = 0;
  private battleRoot: HTMLElement | null = null;

  constructor(readonly container: HTMLElement, readonly store: Store, readonly bridge: UIBridge) {
    installStyle();
    this.frame = document.createElement('div');
    this.frame.className = 'minimap-frame';
    this.canvas = document.createElement('canvas');
    this.canvas.id = 'minimap-canvas';
    this.canvas.setAttribute('aria-label', 'Minimap');
    this.frame.appendChild(this.canvas);
    container.appendChild(this.frame);
    this.ctx = this.canvas.getContext('2d')!;
    this.layer = document.createElement('canvas');
    this.layerCtx = this.layer.getContext('2d', { willReadFrequently: false })!;

    store.on('init', () => {
      this.mapKey = '';
      this.layerDirty = true;
    });
    store.on('sync', () => (this.layerDirty = true));
    store.on('you', () => (this.layerDirty = true));
    store.on('alliances', () => (this.layerDirty = true));

    this.canvas.addEventListener('pointerdown', this.onDown);
    this.canvas.addEventListener('pointermove', this.onMove);
    this.canvas.addEventListener('pointerup', this.onUp);
    this.canvas.addEventListener('pointercancel', this.onUp);
    this.canvas.addEventListener('contextmenu', (e) => e.preventDefault());
    if (typeof ResizeObserver === 'function') new ResizeObserver(() => this.resize()).observe(container);
    this.resize();
    this.raf = requestAnimationFrame(this.tick);
  }

  private resize(): void {
    const avail = Math.floor(this.container.clientWidth - 18);
    const size = Math.max(120, Math.min(MAX_SIZE, avail > 0 ? avail : MAX_SIZE));
    const dpr = Math.min(3, Math.max(1, window.devicePixelRatio || 1));
    if (size === this.cssSize && dpr === this.dpr) return;
    this.cssSize = size;
    this.dpr = dpr;
    this.canvas.style.width = `${size}px`;
    this.canvas.style.height = `${size}px`;
    this.frame.style.width = `${size + 6}px`;
    this.S = Math.round(size * dpr);
    this.canvas.width = this.S;
    this.canvas.height = this.S;
    this.layer.width = this.S;
    this.layer.height = this.S;
    this.layerImg = null;
    this.mapKey = '';
    this.layerDirty = true;
  }

  /** Terrain colours sampled at device resolution (recomputed when the map or the size changes). */
  private ensureBase(): boolean {
    const map = this.store.map;
    if (!map || this.S <= 0) return false;
    const key = `${this.store.mapStatic?.seed ?? 0}|${map.width}x${map.height}|${this.S}`;
    if (key === this.mapKey) return true;
    this.mapKey = key;
    const S = this.S;
    const w = map.width, h = map.height;
    const f = S / Math.max(w, h);
    this.scale = f;
    this.offX = Math.floor((S - w * f) / 2);
    this.offY = Math.floor((S - h * f) / 2);
    const tileRGB = new Uint8ClampedArray(w * h * 3);
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const c = tileColor(map, x, y, 0.07);
        const o = (y * w + x) * 3;
        tileRGB[o] = c[0];
        tileRGB[o + 1] = c[1];
        tileRGB[o + 2] = c[2];
      }
    }
    this.base = new Uint8ClampedArray(S * S * 3);
    this.pixTile = new Int32Array(S * S).fill(-1);
    for (let py = 0; py < S; py++) {
      const ty = Math.floor((py + 0.5 - this.offY) / f);
      if (ty < 0 || ty >= h) continue;
      for (let px = 0; px < S; px++) {
        const tx = Math.floor((px + 0.5 - this.offX) / f);
        if (tx < 0 || tx >= w) continue;
        const ti = ty * w + tx;
        const p = py * S + px;
        this.pixTile[p] = ti;
        this.base[p * 3] = tileRGB[ti * 3];
        this.base[p * 3 + 1] = tileRGB[ti * 3 + 1];
        this.base[p * 3 + 2] = tileRGB[ti * 3 + 2];
      }
    }
    this.layerDirty = true;
    return true;
  }

  /** Terrain + fog + owned sites, cached in an offscreen canvas. */
  private rebuildLayer(): void {
    const map = this.store.map;
    if (!map) return;
    const S = this.S;
    if (!this.layerImg) this.layerImg = this.layerCtx.createImageData(S, S);
    const data = this.layerImg.data;
    const shown = viewState.active && viewState.shown ? viewState.shown : this.store.explored;
    const vis = viewState.active ? viewState.visible : null;
    const base = this.base, pt = this.pixTile;
    for (let p = 0, n = S * S; p < n; p++) {
      const o = p * 4;
      const ti = pt[p];
      if (ti < 0 || !shown || ((shown[ti >> 3] >> (ti & 7)) & 1) === 0) {
        data[o] = UNEXPLORED[0];
        data[o + 1] = UNEXPLORED[1];
        data[o + 2] = UNEXPLORED[2];
        data[o + 3] = 255;
        continue;
      }
      const k = vis && vis[ti] === 0 ? DIM : 1;
      data[o] = base[p * 3] * k;
      data[o + 1] = base[p * 3 + 1] * k;
      data[o + 2] = base[p * 3 + 2] * k;
      data[o + 3] = 255;
    }
    const lc = this.layerCtx;
    lc.putImageData(this.layerImg, 0, 0);
    // owned / ownable sites in banner colours
    for (const o of this.store.objects.values()) {
      if (o.kind !== 'town' && o.kind !== 'mine' && o.kind !== 'dwelling') continue;
      if (!this.objectExplored(o, shown)) continue;
      this.drawSite(lc, o);
    }
    this.layerDirty = false;
  }

  private objectExplored(o: WorldObject, shown: Uint8Array | null): boolean {
    const map = this.store.map;
    if (!map || !shown) return false;
    const tiles: [number, number][] = [[o.x, o.y], ...footprintTiles(o)];
    for (const [x, y] of tiles) {
      if (x < 0 || y < 0 || x >= map.width || y >= map.height) continue;
      const i = y * map.width + x;
      if ((shown[i >> 3] >> (i & 7)) & 1) return true;
    }
    return false;
  }

  private tileRect(x0: number, y0: number, x1: number, y1: number): [number, number, number, number] {
    const f = this.scale;
    const ax = Math.floor(this.offX + x0 * f), ay = Math.floor(this.offY + y0 * f);
    const bx = Math.floor(this.offX + (x1 + 1) * f), by = Math.floor(this.offY + (y1 + 1) * f);
    return [ax, ay, Math.max(1, bx - ax), Math.max(1, by - ay)];
  }

  private drawSite(lc: CanvasRenderingContext2D, o: WorldObject): void {
    const owner = 'owner' in o ? o.owner : null;
    const col = owner ? playerColor(this.store.colorOf(owner)) : null;
    let x0 = o.x, y0 = o.y;
    for (const [fx, fy] of footprintTiles(o)) {
      x0 = Math.min(x0, fx);
      y0 = Math.min(y0, fy);
    }
    const [x, y, w, h] = this.tileRect(x0, y0, o.x + (o.kind === 'town' ? 1 : 0), o.y);
    const dk = Math.max(1, Math.round(this.dpr));
    if (o.kind === 'town') {
      lc.fillStyle = '#120a04';
      lc.fillRect(x - dk, y - dk, w + 2 * dk, h + 2 * dk);
      lc.fillStyle = col ? col.main : '#d8d0bc';
      lc.fillRect(x, y, w, h);
      lc.fillStyle = col ? col.light : '#fffaf0';
      lc.fillRect(x, y, w, dk);
    } else {
      lc.fillStyle = '#120a04';
      lc.fillRect(x - dk, y - dk, w + 2 * dk, h + 2 * dk);
      lc.fillStyle = col ? col.main : '#8f877a';
      lc.fillRect(x, y, w, h);
    }
  }

  /** The full-screen battle overlay is up (also while its result dialog shows). */
  private battleShown(): boolean {
    const root = this.battleRoot ?? (this.battleRoot = document.getElementById('battle-root'));
    return !!root && !root.hidden;
  }

  private tick = (now: number): void => {
    this.raf = requestAnimationFrame(this.tick);
    // nothing to paint (or to re-sample) while the battle overlay covers the whole screen
    if (this.battleShown()) return;
    if (Math.min(3, Math.max(1, window.devicePixelRatio || 1)) !== this.dpr) this.resize();
    if (!this.ensureBase()) return;
    if (this.canvas.offsetParent === null) return; // hidden
    const vs = viewState;
    const sel = this.store.selectedHeroId;
    const blink = Math.floor(now / 140) % 8;
    if (vs.shownVersion !== this.drawn.shown || vs.visibleVersion !== this.drawn.visible) this.layerDirty = true;
    const changed = this.layerDirty || vs.cameraVersion !== this.drawn.cam || vs.animVersion !== this.drawn.anim || sel !== this.drawn.sel || blink !== this.drawn.blink;
    if (!changed) return;
    if (this.layerDirty) this.rebuildLayer();
    this.drawn.cam = vs.cameraVersion;
    this.drawn.anim = vs.animVersion;
    this.drawn.shown = vs.shownVersion;
    this.drawn.visible = vs.visibleVersion;
    this.drawn.sel = sel;
    this.drawn.blink = blink;
    this.paint(now);
  };

  private paint(now: number): void {
    const ctx = this.ctx;
    const S = this.S, f = this.scale, dpr = this.dpr;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.imageSmoothingEnabled = false;
    ctx.drawImage(this.layer, 0, 0);
    // heroes
    const sel = this.store.selectedHeroId;
    const d = Math.max(Math.round(3 * dpr), Math.round(f * 0.8));
    const b = Math.max(1, Math.round(dpr));
    for (const h of this.store.heroes.values()) {
      const pos = viewState.heroPos(h.id);
      const hx = pos ? pos.x : h.x, hy = pos ? pos.y : h.y;
      const cx = Math.round(this.offX + (hx + 0.5) * f), cy = Math.round(this.offY + (hy + 0.5) * f);
      const col = playerColor(this.store.colorOf(h.owner));
      const x = cx - (d >> 1), y = cy - (d >> 1);
      const flash = h.id === sel && Math.floor(now / 280) % 2 === 0;
      // dark outline, bright parchment ring (sets heroes apart from dark-outlined sites), banner fill
      ctx.fillStyle = '#0d0703';
      ctx.fillRect(x - 2 * b, y - 2 * b, d + 4 * b, d + 4 * b);
      ctx.fillStyle = flash ? '#ffffff' : '#f1dfa6';
      ctx.fillRect(x - b, y - b, d + 2 * b, d + 2 * b);
      ctx.fillStyle = col.main;
      ctx.fillRect(x, y, d, d);
    }
    // viewport rectangle
    if (viewState.active && viewState.viewW > 0) {
      const vx0 = this.offX + (viewState.camX - viewState.viewW / 2) * f;
      const vy0 = this.offY + (viewState.camY - viewState.viewH / 2) * f;
      const vw = viewState.viewW * f, vh = viewState.viewH * f;
      const x = Math.round(vx0) + 0.5, y = Math.round(vy0) + 0.5;
      const w = Math.round(vw), h = Math.round(vh);
      ctx.save();
      ctx.beginPath();
      ctx.rect(0, 0, S, S);
      ctx.clip();
      ctx.lineWidth = Math.max(1, Math.round(dpr)) + 2;
      ctx.strokeStyle = 'rgba(0,0,0,0.75)';
      ctx.strokeRect(x, y, w, h);
      ctx.lineWidth = Math.max(1, Math.round(dpr));
      ctx.strokeStyle = '#f6e7b4';
      ctx.strokeRect(x, y, w, h);
      ctx.restore();
    }
  }

  private toTile(e: PointerEvent): [number, number] {
    const r = this.canvas.getBoundingClientRect();
    const px = ((e.clientX - r.left) / r.width) * this.S;
    const py = ((e.clientY - r.top) / r.height) * this.S;
    return [(px - this.offX) / this.scale, (py - this.offY) / this.scale];
  }

  private moveCamera(e: PointerEvent): void {
    const map = this.store.map;
    if (!map) return;
    const [x, y] = this.toTile(e);
    const cx = Math.max(0, Math.min(map.width, x)), cy = Math.max(0, Math.min(map.height, y));
    if (viewState.jumpTo) viewState.jumpTo(cx, cy);
    else this.bridge.centerMap(Math.floor(cx), Math.floor(cy));
  }

  private onDown = (e: PointerEvent): void => {
    if (e.button !== 0) return;
    if (this.store.battle || this.battleShown() || this.bridge.isModalOpen()) return;
    this.dragging = e.pointerId;
    try {
      this.canvas.setPointerCapture(e.pointerId);
    } catch {
      /* ignore */
    }
    this.moveCamera(e);
  };

  private onMove = (e: PointerEvent): void => {
    if (this.dragging !== e.pointerId) return;
    this.moveCamera(e);
  };

  private onUp = (e: PointerEvent): void => {
    if (this.dragging !== e.pointerId) return;
    this.dragging = null;
    try {
      this.canvas.releasePointerCapture(e.pointerId);
    } catch {
      /* ignore */
    }
  };
}

export function mountMinimap(container: HTMLElement, store: Store, bridge: UIBridge): void {
  new Minimap(container, store, bridge);
}
