// =============================================================================
// Adventure map view (agent: client-adventure).
//
// Renders the persistent world map into #map-canvas and handles map input.
//   Frame: terrain chunks (rows top to bottom; unbaked chunks show a soft placeholder and are baked one per
//   frame, nearest first, then cross-faded in; neighbours are pre-baked while idle) -> animated water ->
//   path footsteps -> objects + heroes sorted by row -> monster plaques -> fog (cached per chunk) ->
//   footsteps into unexplored land + destination marker -> blocked flash -> hover highlight.
//   World space is in device pixels: tile (x, y) has its top-left corner at (x*TD, y*TD).
//   Spare frame time pre-renders lazily cached art near the camera (./adventure/warmup).
// Input: left click selects own heroes / towns, previews a path (second click on the same tile moves),
//   left-drag / middle-drag / wheel / arrows / WASD pan, right click opens the info popup, hover shows
//   #map-tooltip and an action cursor. Space / N cycles own heroes, Esc clears the path preview.
// Heroes walk along `heroPath` messages (see ./adventure/walker) while the ordered route is consumed step
// by step; the camera follows own walking heroes and the fog recedes progressively around them
// (./adventure/vision).
// Debug handle: window.__adventureView (frame statistics: .stats()).
// =============================================================================
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';
import type { Hero, HeroPublic, WorldObject } from '../../shared/types';
import { playerColor } from '../../shared/constants';
import { affordableSteps, buildNavGrid, findPath, pathCosts, type NavGrid } from '../../shared/pathfinding';
import { skillValue } from '../../shared/data/skills';
import { heroMaxMovement } from '../../shared/rules';
import { CHUNK_TILES, TerrainRenderer } from '../render/terrain';
import { drawMapObject } from '../render/objects';
import { drawHeroOnMap } from '../render/heroes';
import { Camera } from './adventure/camera';
import { HeroWalks } from './adventure/walker';
import { ExploredView, computeVision, heroVisionRadius, visionGroup, type VisionHero } from './adventure/vision';
import { FogLayer } from './adventure/fog';
import {
  arrowSprite, cursorFor, hoverSprite, markerSprite, monsterPlaque, selectionRing, targetIcon, targetRing, type CursorKind,
} from './adventure/markers';
import {
  ACTION_VERBS, classifyTarget, heroSubtitle, monsterDescriptorIndex, objectDetail, objectName, stepDays, stepDir,
  terrainLabel, type ActionWorld, type MapAction,
} from './adventure/logic';
import { mapPixels } from './adventure/palette';
import { viewState } from './adventure/shared';
import { ArtWarmer } from './adventure/warmup';
import { heroArtBox, isBuilding, objectArtBox } from './adventure/artbox';

/** CSS pixels per map tile. */
export const TILE = 48;
/** A monster's word plaque hangs this far down its tile (its top edge, in tiles). */
const PLAQUE_DROP = 0.8;
/** Gap between a sprite's painted top and a plaque or badge floating above it (tiles). */
const PLAQUE_GAP = 0.04;
const CT = CHUNK_TILES;
const MAX_DPR = 2;
/** Terrain chunks are baked at most at this device-pixel ratio (baking is expensive); scaled above it. */
const MAX_TERRAIN_DPR = 1.5;
/** Chunk cache size of TerrainRenderer (mirrored here to know which chunks are baked). */
const CHUNK_LRU = 30;
const PAN_SPEED = 15; // tiles per second (keyboard)
const DRAG_THRESHOLD = 5; // CSS px before a press becomes a drag
const TOOLTIP_DELAY = 320; // ms
const FADE_MS = 260; // cross-fade of freshly baked chunks
const VOID = '#050302';

const PAN_KEYS: Record<string, [number, number]> = {
  ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1],
  KeyA: [-1, 0], KeyD: [1, 0], KeyW: [0, -1], KeyS: [0, 1],
};

interface PathPreview {
  heroId: string;
  /** Hero tile when the path was computed. */
  sx: number;
  sy: number;
  /** Target tile. */
  tx: number;
  ty: number;
  steps: { x: number; y: number }[];
  costs: number[];
  /** Leading steps payable with today's movement. */
  affordable: number;
  action: MapAction;
  /** Arrow direction per step. */
  dirs: Uint8Array;
  days: number;
}

interface DrawHero {
  id: string;
  rec: HeroPublic;
  x: number;
  y: number;
  moving: boolean;
}

interface Drag {
  id: number;
  button: number;
  sx: number;
  sy: number;
  lx: number;
  ly: number;
  active: boolean;
}

interface TipLine {
  text: string;
  color?: string;
}

function isTypingTarget(t: EventTarget | null): boolean {
  const el = (t ?? document.activeElement) as HTMLElement | null;
  if (!el || !(el instanceof HTMLElement)) return false;
  if (el.isContentEditable) return true;
  const tag = el.tagName;
  if (tag === 'TEXTAREA' || tag === 'SELECT') return true;
  if (tag !== 'INPUT') return false;
  const type = (el as HTMLInputElement).type;
  return !['button', 'checkbox', 'radio', 'range', 'submit', 'reset', 'color', 'file', 'image'].includes(type);
}

export class AdventureView {
  private ctx: CanvasRenderingContext2D;
  private wrap: HTMLElement;
  private tooltip: HTMLElement | null;
  private camera = new Camera();
  private walks = new HeroWalks();
  private explored = new ExploredView();
  private fog: FogLayer | null = null;
  private terrain: TerrainRenderer | null = null;
  private placeholder: HTMLCanvasElement | null = null;
  /** Mirror of the terrain renderer's chunk LRU: key -> time the chunk was baked. */
  private baked = new Map<number, number>();
  private chunkTopPx = 0; // terrain chunk top margin (terrain px), learned from the first bake
  private lastBakeAt = 0;
  /** No idle pre-baking before this time (performance.now() ms): keeps the first moments after the map
   *  reappears (battle closed) free of long bake frames. */
  private prebakeQuietUntil = 0;
  private visible: Uint8Array | null = null;
  private visionDirty = true;
  private seenTileVersion = -1;

  private dpr = 1;
  private rawDpr = 1;
  private TD = TILE; // device px per tile
  private TT = TILE; // terrain px per tile
  private cssW = 0;
  private cssH = 0;
  private ox = 0; // world device px at the canvas' top-left
  private oy = 0;

  private raf = 0;
  private lastFrame = 0;
  private readonly start = performance.now();
  /** True while the battle overlay (or a dialog) hides the whole map: nothing is updated, drawn or baked. */
  private paused = false;
  private coverCheckAt = -1e9;
  private dialogCovers = false;
  private battleRoot: HTMLElement | null = null;
  /** Selected hero and its tile when the view paused (see resume()). */
  private pausedHero: { id: string; x: number; y: number } | null = null;
  private cameraReady = false;
  /** The camera was centred without an own hero or town (see initCamera). */
  private cameraFallback = false;
  private lastCamVersion = -1;
  private lastCamMove = 0;
  /** Own hero whose walk the camera follows. */
  private followId: string | null = null;
  private userPanned = false;
  /** Selected hero and its tile at the last sync, to bring it into view after a jump (Waygate, retreat home). */
  private syncedHero: { id: string; x: number; y: number } | null = null;

  // world lists (rebuilt on sync)
  private sortedObjects: WorldObject[] = [];
  private objectsDirty = true;
  private heroArr: (Hero | HeroPublic)[] = [];
  private ghostIds: string[] = []; // walking heroes the store no longer (or not yet) holds
  private drawList: DrawHero[] = [];
  private drawPool: DrawHero[] = [];
  /** Monsters whose word plaque floats above their head this frame: id -> plaque top (device px). */
  private plaqueTops = new Map<string, number>();
  private scratchHeroes = new Map<string, HeroPublic>();
  private visionHeroes: VisionHero[] = [];
  /** Pre-renders art the camera is likely to reach (see adventure/warmup.ts). */
  private warmer = new ArtWarmer();
  private warmDirty = true;

  // navigation / interaction
  private nav: NavGrid | null = null;
  private navKey = '';
  private preview: PathPreview | null = null;
  private walkTarget: { heroId: string; x: number; y: number } | null = null;
  /** The route of the last move order, consumed step by step while the hero walks it. */
  private walkTrail: { heroId: string; p: PathPreview; sentAt: number; k: number; started: boolean } | null = null;
  private flash: { x: number; y: number; until: number } | null = null;
  private armedTown: string | null = null;
  private drag: Drag | null = null;
  private keys = new Set<string>();
  private shift = false;
  private mouseX = -1;
  private mouseY = -1;
  private mouseInside = false;
  private hoverX = -9999;
  private hoverY = -9999;
  private hoverSince = 0;
  private readonly hoverTgt = { x: 0, y: 0 };
  private tipKey = '';
  private tipShown = false;
  /** The tooltip content for tipKey was empty. */
  private tipEmpty = false;
  private cursor = '';
  private readonly world: ActionWorld;

  // diagnostics
  private frameTimes = new Float32Array(240);
  private frameIntervals = new Float32Array(240);
  private frameIdx = 0;
  private frameCount = 0;

  private unsubs: (() => void)[] = [];
  private resizeObserver: ResizeObserver | null = null;

  constructor(readonly canvas: HTMLCanvasElement, readonly store: Store, readonly net: Net, readonly bridge: UIBridge) {
    const ctx = canvas.getContext('2d', { alpha: false });
    if (!ctx) throw new Error('2D canvas not available');
    this.ctx = ctx;
    this.wrap = canvas.parentElement ?? canvas;
    this.tooltip = document.getElementById('map-tooltip');
    bridge.centerMap = (x, y) => this.centerOn(x, y);

    const self = this;
    this.world = {
      get playerId() {
        return self.store.playerId;
      },
      isAlly: (p) => self.store.isAlly(p),
      heroAt: (x, y) => self.store.heroAt(x, y),
      visitObjectAt: (x, y) => self.store.visitObjectAt(x, y),
      guarded: (x, y) => {
        const nav = self.nav;
        return !!nav && x >= 0 && y >= 0 && x < nav.width && y < nav.height && nav.guarded[y * nav.width + x] === 1;
      },
    };

    this.unsubs.push(
      store.on('init', () => this.resetMap()),
      store.on('sync', () => this.onSync()),
      store.on('heroPath', (p: { heroId: string; from: [number, number]; path: [number, number][] }) => this.onHeroPath(p)),
      store.on('select', () => this.onSelect()),
      store.on('you', () => (this.visionDirty = true)),
      store.on('alliances', () => (this.visionDirty = true)),
      store.on('battle', () => this.hideTooltip()),
    );

    canvas.style.touchAction = 'none';
    canvas.addEventListener('pointerdown', this.onPointerDown);
    canvas.addEventListener('pointermove', this.onPointerMove);
    canvas.addEventListener('pointerup', this.onPointerUp);
    canvas.addEventListener('pointercancel', this.onPointerCancel);
    canvas.addEventListener('pointerleave', this.onPointerLeave);
    canvas.addEventListener('pointerenter', this.onPointerEnter);
    canvas.addEventListener('contextmenu', this.onContextMenu);
    canvas.addEventListener('wheel', this.onWheel, { passive: false });
    canvas.addEventListener('auxclick', this.onAuxClick);
    document.addEventListener('keydown', this.onKeyDown);
    document.addEventListener('keyup', this.onKeyUp);
    window.addEventListener('blur', this.onBlur);
    if (typeof ResizeObserver === 'function') {
      this.resizeObserver = new ResizeObserver(() => this.resize());
      this.resizeObserver.observe(this.wrap);
    }
    window.addEventListener('resize', this.onWindowResize);
    this.resize();
    if (store.map) this.resetMap();

    viewState.active = true;
    viewState.jumpTo = (x, y) => this.jumpTo(x, y);
    viewState.heroPos = (id) => this.walks.pose(id) ?? null;
    viewState.walkRemainingMs = (id) => this.walks.remainingMs(id, performance.now());
    (window as unknown as { __adventureView?: AdventureView }).__adventureView = this;
    this.raf = requestAnimationFrame(this.frame);
  }

  // ===== public API ===============================================================================

  /** Centre the map on a tile (smooth glide when near, jump when far). */
  centerOn(x: number, y: number): void {
    this.followId = null;
    if (!this.cameraReady) {
      this.camera.jump(x + 0.5, y + 0.5);
      this.cameraReady = true;
    } else {
      this.camera.glide(x + 0.5, y + 0.5);
    }
  }

  /** Centre the map on a tile immediately (minimap drag). */
  jumpTo(x: number, y: number): void {
    this.followId = null;
    this.userPanned = true;
    this.cameraReady = true;
    this.camera.jump(x, y);
  }

  /** Frame statistics over the last ~4 s: average / p95 / max CPU time per frame and frame interval (ms). */
  stats(): { frames: number; cpuAvg: number; cpuP95: number; cpuMax: number; intervalAvg: number; intervalMax: number; fps: number } {
    const n = Math.min(this.frameCount, this.frameTimes.length);
    if (n === 0) return { frames: 0, cpuAvg: 0, cpuP95: 0, cpuMax: 0, intervalAvg: 0, intervalMax: 0, fps: 0 };
    const cpu = Array.from(this.frameTimes.subarray(0, n)).sort((a, b) => a - b);
    const iv = Array.from(this.frameIntervals.subarray(0, n));
    const sum = (a: number[]) => a.reduce((s, v) => s + v, 0);
    const ivAvg = sum(iv) / n;
    return {
      frames: this.frameCount,
      cpuAvg: +(sum(cpu) / n).toFixed(2),
      cpuP95: +cpu[Math.min(n - 1, Math.floor(n * 0.95))].toFixed(2),
      cpuMax: +cpu[n - 1].toFixed(2),
      intervalAvg: +ivAvg.toFixed(2),
      intervalMax: +Math.max(...iv).toFixed(2),
      fps: +(1000 / Math.max(1, ivAvg)).toFixed(1),
    };
  }

  destroy(): void {
    cancelAnimationFrame(this.raf);
    for (const u of this.unsubs) u();
    this.unsubs = [];
    const c = this.canvas;
    c.removeEventListener('pointerdown', this.onPointerDown);
    c.removeEventListener('pointermove', this.onPointerMove);
    c.removeEventListener('pointerup', this.onPointerUp);
    c.removeEventListener('pointercancel', this.onPointerCancel);
    c.removeEventListener('pointerleave', this.onPointerLeave);
    c.removeEventListener('pointerenter', this.onPointerEnter);
    c.removeEventListener('contextmenu', this.onContextMenu);
    c.removeEventListener('wheel', this.onWheel);
    c.removeEventListener('auxclick', this.onAuxClick);
    document.removeEventListener('keydown', this.onKeyDown);
    document.removeEventListener('keyup', this.onKeyUp);
    window.removeEventListener('blur', this.onBlur);
    window.removeEventListener('resize', this.onWindowResize);
    this.resizeObserver?.disconnect();
    this.hideTooltip();
    viewState.active = false;
    viewState.jumpTo = null;
    viewState.heroPos = () => null;
    viewState.walkRemainingMs = () => 0;
  }

  // ===== setup ====================================================================================

  private onWindowResize = (): void => this.resize();

  private resize(): void {
    const w = this.wrap.clientWidth, h = this.wrap.clientHeight;
    this.rawDpr = window.devicePixelRatio || 1;
    const dpr = Math.min(MAX_DPR, Math.max(1, this.rawDpr));
    this.cssW = w;
    this.cssH = h;
    const bw = Math.max(1, Math.round(w * dpr)), bh = Math.max(1, Math.round(h * dpr));
    if (this.canvas.width !== bw) this.canvas.width = bw;
    if (this.canvas.height !== bh) this.canvas.height = bh;
    if (dpr !== this.dpr || !this.terrain) {
      this.dpr = dpr;
      this.TD = Math.round(TILE * dpr);
      this.TT = Math.round(TILE * Math.min(dpr, MAX_TERRAIN_DPR));
      this.warmDirty = true;
      if (this.terrain && this.store.map) this.createTerrain();
    }
    this.camera.setView(w / TILE, h / TILE);
  }

  private createTerrain(): void {
    const map = this.store.map;
    if (!map) return;
    this.terrain = new TerrainRenderer(map, this.store.mapStatic?.seed ?? 1, this.TT);
    this.baked.clear();
    this.chunkTopPx = Math.ceil(this.TT * 2.2);
  }

  private resetMap(): void {
    const map = this.store.map;
    if (!map) return;
    this.camera.setMap(map.width, map.height);
    this.createTerrain();
    this.fog = new FogLayer(map.width, map.height, 8, (this.store.mapStatic?.seed ?? 7) & 0xffff);
    this.explored.reset(map.width, map.height, this.store.explored);
    this.fog.setSources(this.explored.shown, null);
    this.placeholder = this.makePlaceholder();
    this.walks.clear();
    this.ghostIds.length = 0;
    this.preview = null;
    this.walkTarget = null;
    this.walkTrail = null;
    this.nav = null;
    this.navKey = '';
    this.objectsDirty = true;
    this.warmDirty = true;
    this.visionDirty = true;
    this.cameraReady = false;
    this.cameraFallback = false;
    this.rebuildHeroArray();
    this.initCamera();
    viewState.shown = this.explored.shown;
    viewState.shownVersion++;
  }

  private makePlaceholder(): HTMLCanvasElement | null {
    const map = this.store.map;
    if (!map) return null;
    const c = document.createElement('canvas');
    c.width = map.width;
    c.height = map.height;
    const ctx = c.getContext('2d');
    if (!ctx) return null;
    const img = ctx.createImageData(map.width, map.height);
    img.data.set(mapPixels(map, 0.03));
    ctx.putImageData(img, 0, 0);
    return c;
  }

  /**
   * First centring: the selected hero, else the first own hero, else the first own town. A player with
   * neither (a fallen or retired realm) sees the middle of what they have explored, and the camera moves to
   * their own hero or town as soon as one appears.
   */
  private initCamera(): void {
    if (!this.store.map) return;
    const s = this.store;
    const own: { x: number; y: number } | undefined = s.selectedHero() ?? s.myHeroes()[0] ?? s.myTowns()[0];
    if (this.cameraReady && !(this.cameraFallback && own)) return;
    const target = own ?? this.exploredCentre();
    this.camera.jump(target.x + 0.5, target.y + 0.5);
    this.cameraReady = true;
    this.cameraFallback = !own;
  }

  /** Centre of the tiles the player has seen, else the centre of the map. */
  private exploredCentre(): { x: number; y: number } {
    const map = this.store.map!;
    let sx = 0, sy = 0, n = 0;
    for (let y = 0; y < map.height; y++) {
      for (let x = 0; x < map.width; x++) {
        if (this.explored.isShown(y * map.width + x)) {
          sx += x;
          sy += y;
          n++;
        }
      }
    }
    return n ? { x: Math.round(sx / n), y: Math.round(sy / n) } : { x: map.width >> 1, y: map.height >> 1 };
  }

  // ===== store events =============================================================================

  private onSync(): void {
    this.objectsDirty = true;
    this.warmDirty = true;
    this.visionDirty = true;
    this.rebuildHeroArray();
    if (this.store.explored) this.explored.sync(this.store.explored, this.ownWalkActive(), performance.now());
    this.initCamera();
    this.followTeleport();
    const p = this.preview;
    if (p) {
      const h = this.store.selectedHero();
      if (!h || h.id !== p.heroId) this.preview = null;
      else if (!this.walks.isWalking(h.id)) this.preview = this.computePreview(h, p.tx, p.ty);
    }
    this.tipKey = '';
    this.refreshCursor();
  }

  /**
   * The selected hero jumped more than one tile without a walk (Waygate, sent home after a retreat): the camera
   * goes with it. A walk that ends in a portal is settled by onWalkFinished instead.
   */
  private followTeleport(): void {
    const h = this.store.selectedHero();
    const prev = this.syncedHero;
    this.syncedHero = h ? { id: h.id, x: h.x, y: h.y } : null;
    if (!h || !prev || prev.id !== h.id || !this.cameraReady || this.walks.isWalking(h.id)) return;
    if (Math.max(Math.abs(h.x - prev.x), Math.abs(h.y - prev.y)) <= 1) return;
    this.userPanned = false;
    this.centerOn(h.x, h.y);
  }

  private rebuildHeroArray(): void {
    const arr = this.heroArr;
    arr.length = 0;
    for (const h of this.store.heroes.values()) arr.push(h);
    // walking heroes that are not in the store keep being drawn from their snapshot
    const ghosts = this.ghostIds;
    ghosts.length = 0;
    for (const id of this.walks.ids()) if (!this.store.heroes.has(id) && this.walks.snapshot(id)) ghosts.push(id);
  }

  private onHeroPath(p: { heroId: string; from: [number, number]; path: [number, number][] }): void {
    if (!p || !Array.isArray(p.path) || !Array.isArray(p.from)) return;
    const rec = this.store.hero(p.heroId) ?? this.walks.snapshot(p.heroId);
    const snap = rec ? { ...rec } : null;
    this.walks.enqueue(p.heroId, p.from, p.path, performance.now(), snap);
    if (rec && rec.owner === this.store.playerId) {
      this.followId = p.heroId;
      this.userPanned = false;
      if (this.preview && this.preview.heroId === p.heroId) this.preview = null;
    }
    if (!this.store.heroes.has(p.heroId) && snap && !this.ghostIds.includes(p.heroId)) this.ghostIds.push(p.heroId);
  }

  private onSelect(): void {
    if (this.preview && this.preview.heroId !== this.store.selectedHeroId) this.preview = null;
    this.armedTown = null;
    this.tipKey = '';
    this.refreshCursor();
  }

  private onWalkFinished(id: string): void {
    if (this.followId === id) {
      this.followId = null;
      // settle on the hero's final tile instead of stopping wherever the easing left the camera
      const h = this.store.hero(id);
      if (h && !this.userPanned && !this.drag) this.camera.glide(h.x + 0.5, h.y + 0.5);
    }
    const gi = this.ghostIds.indexOf(id);
    if (gi >= 0) this.ghostIds.splice(gi, 1);
    if (this.walkTrail && this.walkTrail.heroId === id) this.walkTrail = null;
    const wt = this.walkTarget;
    if (wt && wt.heroId === id) {
      this.walkTarget = null;
      const h = this.store.selectedHero();
      if (h && h.id === id && (h.x !== wt.x || h.y !== wt.y) && !this.store.battle) {
        // out of movement on the way: keep the rest of the route visible for tomorrow
        const p = this.computePreview(h, wt.x, wt.y);
        if (p && p.affordable === 0) this.preview = p;
      }
    }
    this.refreshCursor();
  }

  private ownWalkActive(): boolean {
    if (this.walks.size === 0) return false;
    for (const id of this.walks.ids()) {
      const h = this.store.hero(id) ?? this.walks.snapshot(id);
      if (h && h.owner === this.store.playerId) return true;
    }
    return false;
  }

  // ===== frame loop ===============================================================================

  private frame = (now: number): void => {
    this.raf = requestAnimationFrame(this.frame);
    const dt = this.lastFrame ? Math.min(0.1, (now - this.lastFrame) / 1000) : 0;
    const interval = this.lastFrame ? now - this.lastFrame : 16.7;
    this.lastFrame = now;
    if ((window.devicePixelRatio || 1) !== this.rawDpr) this.resize();
    if (!this.store.map || !this.terrain || !this.fog || this.cssW < 2 || this.cssH < 2) return;
    if (this.mapHidden(now)) {
      if (!this.paused) this.pause();
      return;
    }
    if (this.paused) this.resume();
    const t0 = performance.now();
    this.update(now, dt);
    this.render(now);
    let cpu = performance.now() - t0;
    if (cpu < 9) {
      this.warmUp(cpu);
      cpu = performance.now() - t0;
    }
    const i = this.frameIdx;
    this.frameTimes[i] = cpu;
    this.frameIntervals[i] = interval;
    this.frameIdx = (i + 1) % this.frameTimes.length;
    this.frameCount++;
  };

  /** Spend spare frame time pre-rendering art near the camera. */
  private warmUp(cpu: number): void {
    const w = this.warmer;
    const cam = this.camera;
    const r = Math.max(cam.viewW, cam.viewH) * 1.25;
    if (this.warmDirty || Math.max(Math.abs(cam.x - w.cx), Math.abs(cam.y - w.cy)) > r * 0.4) {
      this.warmDirty = false;
      const s = this.store;
      w.plan(this.TD, cam.x, cam.y, r, s.objects.values(), this.heroArr, (owner) => (owner ? playerColor(s.colorOf(owner)) : null));
    }
    if (w.pending()) w.run(Math.min(4, 11 - cpu));
  }

  /** The battle overlay is up (from the moment it shows until its result dialog closes; the store's
   *  battle is already gone while the result is on screen). */
  private battleShown(): boolean {
    const root = this.battleRoot ?? (this.battleRoot = document.getElementById('battle-root'));
    return !!root && !root.hidden;
  }

  /** True when nothing of the map can be seen: the battle overlay, or a dialog covering (nearly) all of it
   *  (the rest is under the dim backdrop). Dialog geometry is re-checked at most 4 times a second. */
  private mapHidden(now: number): boolean {
    if (this.battleShown()) return true;
    if (!this.bridge.isModalOpen()) {
      this.dialogCovers = false;
      return false;
    }
    if (now - this.coverCheckAt > 250) {
      this.coverCheckAt = now;
      this.dialogCovers = this.dialogCoversMap();
    }
    return this.dialogCovers;
  }

  private dialogCoversMap(): boolean {
    const root = document.getElementById('modal-root');
    if (!root) return false;
    const m = this.wrap.getBoundingClientRect();
    const area = m.width * m.height;
    if (area <= 0) return false;
    for (const el of root.querySelectorAll<HTMLElement>('.modal')) {
      const r = el.getBoundingClientRect();
      const w = Math.max(0, Math.min(r.right, m.right) - Math.max(r.left, m.left));
      const h = Math.max(0, Math.min(r.bottom, m.bottom) - Math.max(r.top, m.top));
      if (w * h >= area * 0.97) return true;
    }
    return false;
  }

  /** The map went out of sight: drop transient input state so nothing stale shows when it comes back. */
  private pause(): void {
    this.paused = true;
    this.hideTooltip();
    this.keys.clear();
    this.shift = false;
    if (this.drag) {
      try {
        this.canvas.releasePointerCapture(this.drag.id);
      } catch {
        /* ignore */
      }
      this.drag = null;
    }
    this.mouseInside = false;
    this.setCursor('');
    const h = this.store.selectedHero();
    this.pausedHero = h ? { id: h.id, x: h.x, y: h.y } : null;
  }

  /** The map is visible again (battle closed, dialog closed). */
  private resume(): void {
    this.paused = false;
    this.tipKey = '';
    this.hoverSince = performance.now();
    this.warmDirty = true;
    this.visionDirty = true;
    this.lastCamVersion = -1; // recompute offsets + hover on the next update
    this.prebakeQuietUntil = performance.now() + 1500;
    // A hero that was moved while the map was hidden (e.g. sent home after a lost battle) is brought into
    // view instead of leaving the camera on the old battlefield.
    const p = this.pausedHero;
    this.pausedHero = null;
    const h = p ? this.store.hero(p.id) : undefined;
    if (p && h && (h.x !== p.x || h.y !== p.y) && !this.walks.isWalking(h.id) && !this.camera.contains(h.x, h.y, h.x, h.y, 1)) {
      this.followId = null;
      this.camera.jump(h.x + 0.5, h.y + 0.5);
    }
  }

  private update(now: number, dt: number): void {
    const walks = this.walks;
    walks.update(now);
    if (walks.finished.length) {
      for (const id of walks.finished) this.onWalkFinished(id);
      walks.finished.length = 0;
    }
    if (walks.tileVersion !== this.seenTileVersion) {
      this.seenTileVersion = walks.tileVersion;
      this.visionDirty = true;
      viewState.animVersion++;
      if (this.explored.pendingCount > 0) {
        for (const id of walks.ids()) {
          const h = this.store.hero(id) ?? walks.snapshot(id);
          const pose = walks.pose(id);
          if (h && pose && this.store.isAlly(h.owner)) this.explored.revealDisc(pose.tileX, pose.tileY, heroVisionRadius(h));
        }
      }
    }
    if (walks.size > 0) viewState.animVersion++;
    if (this.explored.pendingCount > 0 && (!this.ownWalkActive() || now - this.explored.pendingSince > 8000)) this.explored.flush();

    // keyboard panning
    if (this.keys.size && !this.inputBlocked()) {
      let vx = 0, vy = 0;
      for (const k of this.keys) {
        const d = PAN_KEYS[k];
        if (d) {
          vx += d[0];
          vy += d[1];
        }
      }
      if (vx || vy) {
        const len = Math.hypot(vx, vy);
        const sp = PAN_SPEED * (this.shift ? 2.2 : 1) * dt;
        this.camera.panBy((vx / len) * sp, (vy / len) * sp);
        this.userPanned = true;
        this.followId = null;
      }
    }
    // follow an own walking hero
    if (this.followId && !this.userPanned && !this.drag) {
      const pose = walks.pose(this.followId);
      if (pose) this.camera.follow(pose.x + 0.5, pose.y + 0.5, dt, 6);
    }
    this.camera.update(dt);
    if (this.camera.version !== this.lastCamVersion) {
      this.lastCamVersion = this.camera.version;
      this.lastCamMove = now;
      // offsets of the frame about to be drawn, so hover picking matches what is shown
      this.ox = Math.round(this.camera.x * this.TD - this.canvas.width / 2);
      this.oy = Math.round(this.camera.y * this.TD - this.canvas.height / 2);
      if (this.mouseInside && !this.drag) this.updateHover(this.mouseX, this.mouseY, now);
    }

    if (this.visionDirty) this.recomputeVision();
    const ch = this.explored.changed;
    if (ch.length && this.fog) {
      if (ch[0] === -1 || ch.length > 4000) this.fog.markAll();
      else for (let i = 0; i < ch.length; i++) this.fog.markTile(ch[i]);
      ch.length = 0;
      viewState.shownVersion++;
    }

    // tooltip after a short hover
    if (this.mouseInside && !this.drag && !this.tipShown && now - this.hoverSince > TOOLTIP_DELAY) this.showTooltip();

    viewState.camX = this.camera.x;
    viewState.camY = this.camera.y;
    viewState.viewW = this.camera.viewW;
    viewState.viewH = this.camera.viewH;
    viewState.cameraVersion = this.camera.version;
    viewState.shown = this.explored.shown;
  }

  private recomputeVision(): void {
    this.visionDirty = false;
    const map = this.store.map;
    if (!map || !this.fog) return;
    const s = this.store;
    const group = visionGroup(s.playerId, s.myAllianceId(), s.players.values());
    const vh = this.visionHeroes;
    let n = 0;
    for (const h of this.heroArr) {
      if (!group.has(h.owner)) continue;
      const pose = this.walks.pose(h.id);
      const e = vh[n] ?? (vh[n] = { owner: '', x: 0, y: 0, r: 0 });
      e.owner = h.owner;
      e.x = pose ? pose.tileX : h.x;
      e.y = pose ? pose.tileY : h.y;
      e.r = heroVisionRadius(h);
      n++;
    }
    vh.length = n;
    const vis = computeVision(map.width, map.height, group, s.objects.values(), vh);
    this.fog.markVisibleDiff(this.visible, vis);
    this.visible = vis;
    this.fog.setSources(this.explored.shown, vis);
    viewState.visible = vis;
    viewState.visibleVersion++;
  }

  // ===== rendering ================================================================================

  private render(now: number): void {
    const ctx = this.ctx;
    const map = this.store.map!;
    const W = this.canvas.width, H = this.canvas.height;
    const TD = this.TD;
    const t = (now - this.start) / 1000;
    const ox = Math.round(this.camera.x * TD - W / 2);
    const oy = Math.round(this.camera.y * TD - H / 2);
    this.ox = ox;
    this.oy = oy;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.globalAlpha = 1;
    ctx.fillStyle = VOID;
    ctx.fillRect(0, 0, W, H);
    const tx0 = Math.floor(ox / TD), ty0 = Math.floor(oy / TD);
    const tx1 = Math.floor((ox + W - 1) / TD), ty1 = Math.floor((oy + H - 1) / TD);

    this.drawTerrain(now, t, tx0, ty0, tx1, ty1);
    ctx.setTransform(1, 0, 0, 1, -ox, -oy);
    ctx.imageSmoothingEnabled = true;
    const trailFrom = this.trailStart(now);
    this.drawPath(t, true, false, trailFrom);
    this.drawEntities(t, tx0, ty0, tx1, ty1);
    this.drawPlaques(tx0, ty0, tx1, ty1);
    const cx0 = Math.floor(tx0 / CT), cy0 = Math.floor(ty0 / CT);
    const cx1 = Math.floor(tx1 / CT), cy1 = Math.floor(ty1 / CT);
    this.fog!.draw(ctx, cx0, cy0, cx1, cy1, TD);
    this.drawVoid(map.width * TD, map.height * TD, ox, oy, W, H);
    this.drawPath(t, false, true, trailFrom);
    this.drawFlash(now);
    this.drawHover();
  }

  private drawTerrain(now: number, t: number, tx0: number, ty0: number, tx1: number, ty1: number): void {
    const ctx = this.ctx;
    const terrain = this.terrain!;
    const map = this.store.map!;
    const TT = this.TT, s = this.TD / this.TT;
    const CPt = CT * TT;
    const ncx = Math.ceil(map.width / CT), ncy = Math.ceil(map.height / CT);
    const cxA = Math.max(0, Math.floor(tx0 / CT)), cxB = Math.min(ncx - 1, Math.floor(tx1 / CT));
    const cyA = Math.max(0, Math.floor(ty0 / CT));
    const cyB = Math.min(ncy - 1, Math.floor((ty1 + Math.ceil(this.chunkTopPx / TT)) / CT));
    ctx.setTransform(s, 0, 0, s, -this.ox, -this.oy);
    ctx.imageSmoothingEnabled = true;

    // bake at most one missing visible chunk per frame, nearest to the view centre first
    const ccx = (this.camera.x / CT) - 0.5, ccy = (this.camera.y / CT) - 0.5;
    let pick = -1, best = Infinity;
    for (let cy = cyA; cy <= cyB; cy++) {
      for (let cx = cxA; cx <= cxB; cx++) {
        if (this.baked.has(cy * 10000 + cx)) continue;
        const d = (cx - ccx) * (cx - ccx) + (cy - ccy) * (cy - ccy);
        if (d < best) {
          best = d;
          pick = cy * 10000 + cx;
        }
      }
    }
    if (pick >= 0) this.bakeChunk(pick, now);
    else this.prebake(now, cxA, cyA, cxB, cyB, ncx, ncy);

    for (let cy = cyA; cy <= cyB; cy++) {
      for (let cx = cxA; cx <= cxB; cx++) {
        const key = cy * 10000 + cx;
        const bakedAt = this.baked.get(key);
        const x = cx * CPt, y = cy * CPt;
        if (bakedAt === undefined) {
          this.drawPlaceholder(cx, cy, x, y, TT);
          continue;
        }
        const chunk = terrain.getChunk(cx, cy);
        this.touchChunk(key, bakedAt);
        const age = now - bakedAt;
        if (age < FADE_MS) {
          this.drawPlaceholder(cx, cy, x, y, TT);
          ctx.globalAlpha = age / FADE_MS;
          ctx.drawImage(chunk.canvas, x + chunk.ox, y + chunk.oy);
          ctx.globalAlpha = 1;
        } else {
          ctx.drawImage(chunk.canvas, x + chunk.ox, y + chunk.oy);
        }
      }
    }
    terrain.drawAnimated(ctx, Math.max(0, tx0), Math.max(0, ty0), Math.min(map.width - 1, tx1), Math.min(map.height - 1, ty1), t);
  }

  private drawPlaceholder(cx: number, cy: number, x: number, y: number, TT: number): void {
    const ph = this.placeholder;
    const map = this.store.map;
    if (!ph || !map) return;
    const sx = cx * CT, sy = cy * CT;
    const sw = Math.min(CT, map.width - sx), sh = Math.min(CT, map.height - sy);
    if (sw <= 0 || sh <= 0) return;
    this.ctx.drawImage(ph, sx, sy, sw, sh, x, y, sw * TT, sh * TT);
  }

  private bakeChunk(key: number, now: number): void {
    const terrain = this.terrain;
    if (!terrain) return;
    const cx = key % 10000, cy = (key - cx) / 10000;
    const chunk = terrain.getChunk(cx, cy);
    this.chunkTopPx = Math.max(this.chunkTopPx, -chunk.oy);
    this.baked.delete(key);
    this.baked.set(key, now);
    while (this.baked.size > CHUNK_LRU) {
      const oldest = this.baked.keys().next().value as number;
      this.baked.delete(oldest);
    }
    this.lastBakeAt = performance.now();
  }

  private touchChunk(key: number, bakedAt: number): void {
    this.baked.delete(key);
    this.baked.set(key, bakedAt);
  }

  /** While the camera rests, bake chunks around the view so panning stays smooth. */
  private prebake(now: number, cxA: number, cyA: number, cxB: number, cyB: number, ncx: number, ncy: number): void {
    if (this.drag || this.walks.size > 0 || now - this.lastCamMove < 400) return;
    const tNow = performance.now();
    if (tNow - this.lastBakeAt < 160 || tNow < this.prebakeQuietUntil) return;
    const whole = ncx * ncy <= CHUNK_LRU;
    const rx0 = whole ? 0 : Math.max(0, cxA - 1), rx1 = whole ? ncx - 1 : Math.min(ncx - 1, cxB + 1);
    const ry0 = whole ? 0 : Math.max(0, cyA - 1), ry1 = whole ? ncy - 1 : Math.min(ncy - 1, cyB + 1);
    if ((rx1 - rx0 + 1) * (ry1 - ry0 + 1) > CHUNK_LRU) return;
    const ccx = (this.camera.x / CT) - 0.5, ccy = (this.camera.y / CT) - 0.5;
    let pick = -1, best = Infinity;
    for (let cy = ry0; cy <= ry1; cy++) {
      for (let cx = rx0; cx <= rx1; cx++) {
        if (this.baked.has(cy * 10000 + cx)) continue;
        const d = (cx - ccx) * (cx - ccx) + (cy - ccy) * (cy - ccy);
        if (d < best) {
          best = d;
          pick = cy * 10000 + cx;
        }
      }
    }
    if (pick >= 0) this.bakeChunk(pick, now - FADE_MS);
  }

  private rebuildObjectList(): void {
    const arr = this.sortedObjects;
    arr.length = 0;
    for (const o of this.store.objects.values()) arr.push(o);
    arr.sort((a, b) => a.y - b.y || a.x - b.x);
    this.objectsDirty = false;
  }

  /** Index of the first sorted object with y >= row. */
  private firstObjectAtRow(row: number): number {
    const arr = this.sortedObjects;
    let lo = 0, hi = arr.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (arr[mid].y < row) lo = mid + 1;
      else hi = mid;
    }
    return lo;
  }

  /** Heroes to draw this frame (visible area), sorted by row then column. */
  private collectHeroes(tx0: number, ty0: number, tx1: number, ty1: number): void {
    const list = this.drawList;
    list.length = 0;
    for (const h of this.heroArr) this.addDrawHero(h.id, h, tx0, ty0, tx1, ty1);
    for (const id of this.ghostIds) {
      const snap = this.walks.snapshot(id);
      if (snap && !this.store.heroes.has(id)) this.addDrawHero(id, snap, tx0, ty0, tx1, ty1);
    }
    // insertion sort (few heroes, no allocation)
    for (let i = 1; i < list.length; i++) {
      const e = list[i];
      let j = i - 1;
      while (j >= 0 && (list[j].y > e.y || (list[j].y === e.y && list[j].x > e.x))) {
        list[j + 1] = list[j];
        j--;
      }
      list[j + 1] = e;
    }
  }

  private addDrawHero(id: string, rec: HeroPublic, tx0: number, ty0: number, tx1: number, ty1: number): void {
    const list = this.drawList;
    const pose = this.walks.pose(id);
    const x = pose ? pose.x : rec.x, y = pose ? pose.y : rec.y;
    if (x < tx0 - 2 || x > tx1 + 2 || y < ty0 - 1 || y > ty1 + 2) return;
    if (pose && !this.store.isAlly(rec.owner) && !this.tileVisible(pose.tileX, pose.tileY) && !this.tileVisible(Math.round(x), Math.round(y))) return;
    let drawRec = rec;
    if (pose) {
      let sc = this.scratchHeroes.get(id);
      if (!sc) {
        sc = { ...rec };
        this.scratchHeroes.set(id, sc);
      } else Object.assign(sc, rec);
      sc.facing = pose.facing;
      drawRec = sc;
    }
    const e = this.drawPool[list.length] ?? (this.drawPool[list.length] = { id: '', rec, x: 0, y: 0, moving: false });
    e.id = id;
    e.rec = drawRec;
    e.x = x;
    e.y = y;
    e.moving = !!pose;
    list.push(e);
  }

  private tileVisible(x: number, y: number): boolean {
    const map = this.store.map;
    if (!map || x < 0 || y < 0 || x >= map.width || y >= map.height) return false;
    return !this.visible || this.visible[y * map.width + x] === 1;
  }

  private drawEntities(t: number, tx0: number, ty0: number, tx1: number, ty1: number): void {
    if (this.objectsDirty) this.rebuildObjectList();
    this.collectHeroes(tx0, ty0, tx1, ty1);
    const ctx = this.ctx;
    const TD = this.TD;
    const objs = this.sortedObjects;
    const heroes = this.drawList;
    let hi = 0;
    // armed town (selected without a hero): ring at its gate
    if (this.armedTown) {
      const town = this.store.object(this.armedTown);
      if (town) this.drawRing(town.x, town.y, t, 1.25);
    }
    for (let i = this.firstObjectAtRow(ty0 - 1); i < objs.length; i++) {
      const o = objs[i];
      if (o.y > ty1 + 3) break;
      if (o.x < tx0 - 3 || o.x > tx1 + 3) continue;
      while (hi < heroes.length && heroes[hi].y < o.y) this.drawHero(heroes[hi++], t);
      const owner = 'owner' in o ? o.owner : null;
      drawMapObject(ctx, o, o.x * TD, o.y * TD, TD, t, owner ? playerColor(this.store.colorOf(owner)) : null);
    }
    while (hi < heroes.length) this.drawHero(heroes[hi++], t);
  }

  private drawRing(x: number, y: number, t: number, scale = 1): void {
    const TD = this.TD;
    const ring = selectionRing(TD);
    const ctx = this.ctx;
    const cx = x * TD + TD / 2, cy = y * TD + TD * 0.84;
    ctx.globalAlpha = 0.72 + 0.28 * Math.sin(t * 4.2);
    const w = ring.width * scale, h = ring.height * scale;
    ctx.drawImage(ring, cx - w / 2, cy - h / 2, w, h);
    ctx.globalAlpha = 1;
  }

  private drawHero(e: DrawHero, t: number): void {
    const TD = this.TD;
    if (e.id === this.store.selectedHeroId) this.drawRing(e.x, e.y, t);
    const color = playerColor(this.store.colorOf(e.rec.owner));
    drawHeroOnMap(this.ctx, e.rec, e.x * TD, e.y * TD, TD, color, t, e.moving);
  }

  /**
   * Word plaques ("Pack", "Horde"...) under map monsters. A plaque normally hangs just under the feet; when
   * something on the tile below reaches up into that spot it moves above the monster's head (if that space
   * is clear) so neither covers the other, and only when boxed in on both sides does it sit over the
   * monster's own feet. Drawn after all sprites so a plaque is never hidden.
   */
  private drawPlaques(tx0: number, ty0: number, tx1: number, ty1: number): void {
    const objs = this.sortedObjects;
    const TD = this.TD;
    const ctx = this.ctx;
    this.plaqueTops.clear();
    for (let i = this.firstObjectAtRow(ty0 - 1); i < objs.length; i++) {
      const o = objs[i];
      if (o.y > ty1 + 1) break;
      if (o.kind !== 'monster' || o.x < tx0 - 1 || o.x > tx1 + 1) continue;
      const p = monsterPlaque(monsterDescriptorIndex(o.count), TD);
      const ph = p.height / TD;
      const x = Math.round(o.x * TD + TD / 2 - p.width / 2);
      let y: number;
      if (this.bandClear(o.x, o.y + PLAQUE_DROP, o.y + PLAQUE_DROP + ph, o.y + 1, o.y + 1)) {
        y = (o.y + PLAQUE_DROP) * TD;
      } else {
        const top = o.y + objectArtBox(o, TD).top - PLAQUE_GAP;
        if (this.bandClear(o.x, top - ph, top, Math.floor(top - ph), o.y - 1)) {
          y = (top - ph) * TD;
          this.plaqueTops.set(o.id, Math.round(y));
        } else {
          y = (o.y + 1) * TD - p.height;
        }
      }
      ctx.drawImage(p, x, Math.round(y));
    }
  }

  /** Top of the tallest sprite standing on tile (x,y), in tiles below the tile's top edge (Infinity: none). */
  private spriteTopAt(x: number, y: number): number {
    if (!this.inMap(x, y)) return Infinity;
    const TD = this.TD;
    let top = Infinity;
    const obj = this.store.objectAt(x, y);
    if (obj) top = obj.y + objectArtBox(obj, TD).top - y;
    for (const e of this.drawList) {
      if (Math.round(e.x) === x && Math.round(e.y) === y) top = Math.min(top, e.y + heroArtBox(e.rec, TD).top - y);
    }
    return top;
  }

  /** No sprite on rows r0..r1 of column x paints into the band [b0, b1] (absolute tile rows). */
  private bandClear(x: number, b0: number, b1: number, r0: number, r1: number): boolean {
    for (let r = r0; r <= r1; r++) {
      if (r + 1 <= b0) continue;
      if (r + this.spriteTopAt(x, r) < b1) return false;
    }
    return true;
  }

  /**
   * Where the path's target badge floats: centred over the target's painted art and just above its top
   * (a building's roof, a creature's or hero's head, or a plaque floating there).
   */
  private badgeAnchor(x: number, y: number): { cx: number; top: number } {
    const TD = this.TD;
    let cx = (x + 0.5) * TD;
    let top = (y + 0.2) * TD; // low sites (piles, chests): just above the tile's middle
    const obj = this.store.visitObjectAt(x, y);
    if (obj) {
      const b = objectArtBox(obj, TD);
      if (isBuilding(obj)) cx = (x + b.cx) * TD;
      top = Math.min(top, (y + b.top) * TD);
      const pt = this.plaqueTops.get(obj.id);
      if (pt !== undefined) top = Math.min(top, pt);
    }
    for (const e of this.drawList) {
      if (Math.round(e.x) === x && Math.round(e.y) === y) top = Math.min(top, (e.y + heroArtBox(e.rec, TD).top) * TD);
    }
    return { cx, top };
  }

  private drawVoid(mw: number, mh: number, ox: number, oy: number, W: number, H: number): void {
    const ctx = this.ctx;
    ctx.fillStyle = VOID;
    if (ox < 0) ctx.fillRect(ox, oy, -ox, H);
    if (ox + W > mw) ctx.fillRect(mw, oy, ox + W - mw, H);
    if (oy < 0) ctx.fillRect(ox, oy, W, -oy);
    if (oy + H > mh) ctx.fillRect(ox, mh, W, oy + H - mh);
  }

  /** Footstep arrows; `explored` selects the steps on explored (true) or unexplored (false) tiles. */
  /** First step of the walk trail still ahead of the walking hero, or -1 when there is no trail. */
  private trailStart(now: number): number {
    const tr = this.walkTrail;
    if (!tr) return -1;
    const pose = this.walks.pose(tr.heroId);
    if (pose) {
      const steps = tr.p.steps;
      for (let j = tr.k; j < steps.length; j++) {
        if (steps[j].x === pose.tileX && steps[j].y === pose.tileY) {
          tr.k = j;
          tr.started = true;
          return j;
        }
      }
      // still finishing an earlier walk: keep the whole route on show for a while
      if (!tr.started && now - tr.sentAt < 4000) return 0;
    } else if (!tr.started && now - tr.sentAt < 1500) {
      return 0; // order sent, heroPath not here yet
    }
    this.walkTrail = null; // walk over, or the server chose another route
    return -1;
  }

  private drawPath(t: number, explored: boolean, withMarker: boolean, trailFrom: number): void {
    const tr = this.walkTrail;
    const p = this.preview;
    if (tr && trailFrom >= 0 && (!p || p.heroId !== tr.heroId)) this.drawSteps(tr.p, trailFrom, t, explored, withMarker);
    if (p) this.drawSteps(p, 0, t, explored, withMarker);
  }

  private drawSteps(p: PathPreview, from: number, t: number, explored: boolean, withMarker: boolean): void {
    const map = this.store.map;
    if (!map) return;
    const ctx = this.ctx;
    const TD = this.TD;
    const n = p.steps.length;
    for (let i = from; i < n - 1; i++) {
      const st = p.steps[i];
      if (this.explored.isShown(st.y * map.width + st.x) !== explored) continue;
      const spr = arrowSprite(p.dirs[i], i < p.affordable, TD);
      ctx.globalAlpha = 0.8 + 0.2 * Math.sin(t * 5.5 - i * 0.75);
      ctx.drawImage(spr, st.x * TD + (TD - spr.width) / 2, st.y * TD + (TD - spr.height) / 2);
    }
    ctx.globalAlpha = 1;
    if (n === 0) return;
    const last = p.steps[n - 1];
    const reach = p.affordable >= n;
    const lx = last.x * TD, ly = last.y * TD;
    if (p.action === 'move' || p.action === 'blocked') {
      if (!withMarker) return;
      const m = markerSprite(p.action, reach, TD);
      const bob = Math.sin(t * 3.2) * TD * 0.03;
      ctx.drawImage(m, lx + (TD - m.width) / 2, ly + (TD - m.height) / 2 + bob);
      return;
    }
    // object target: a ring on the ground under it (drawn before the objects when explored) and the
    // action icon floating above it, so the target itself stays visible
    const lastExplored = this.explored.isShown(last.y * map.width + last.x);
    if (lastExplored ? !withMarker && explored : withMarker) {
      const ring = targetRing(reach, TD);
      ctx.drawImage(ring, lx + (TD - ring.width) / 2, ly + (TD - ring.height) / 2);
    }
    if (withMarker) {
      // float above whatever stands there (a town's roof, a dragon's wings) so the target stays visible;
      // near the top edge it stays on screen instead
      const icon = targetIcon(p.action, reach, TD);
      const bob = Math.sin(t * 3.2) * TD * 0.04;
      const a = this.badgeAnchor(last.x, last.y);
      const cy = Math.max(a.top - TD * PLAQUE_GAP - icon.height / 2, this.oy + icon.height / 2 + TD * 0.06);
      ctx.drawImage(icon, Math.round(a.cx - icon.width / 2), Math.round(cy + bob - icon.height / 2));
    }
  }

  private drawFlash(now: number): void {
    const f = this.flash;
    if (!f) return;
    if (now > f.until) {
      this.flash = null;
      return;
    }
    const TD = this.TD;
    const m = markerSprite('blocked', false, TD);
    this.ctx.globalAlpha = Math.min(1, (f.until - now) / 300);
    this.ctx.drawImage(m, f.x * TD + (TD - m.width) / 2, f.y * TD + (TD - m.height) / 2);
    this.ctx.globalAlpha = 1;
  }

  private drawHover(): void {
    if (!this.mouseInside || this.drag?.active || this.inputBlocked()) return;
    const map = this.store.map;
    if (!map) return;
    const tgt = this.hoverTarget();
    if (!tgt) return;
    const TD = this.TD;
    this.ctx.globalAlpha = 0.9;
    this.ctx.drawImage(hoverSprite(TD), tgt.x * TD, tgt.y * TD);
    this.ctx.globalAlpha = 1;
  }

  // ===== navigation ===============================================================================

  private pathfindingPct(h: Hero): number {
    return skillValue(h.skills, 'pathfinding');
  }

  private navFor(h: Hero): NavGrid | null {
    const map = this.store.map;
    if (!map) return null;
    const pf = this.pathfindingPct(h);
    const key = `${this.store.syncVersion}|${h.id}|${pf}`;
    if (this.nav && this.navKey === key) return this.nav;
    this.nav = buildNavGrid(map, this.store.objects.values(), this.store.heroes.values(), { selfHeroId: h.id, pathfindingPct: pf });
    this.navKey = key;
    return this.nav;
  }

  private computePreview(h: Hero, tx: number, ty: number): PathPreview | null {
    const nav = this.navFor(h);
    if (!nav) return null;
    const steps = findPath(nav, { x: h.x, y: h.y }, { x: tx, y: ty });
    if (!steps || steps.length === 0) return null;
    const costs = pathCosts(nav, h, steps);
    const affordable = affordableSteps(costs, h.movement);
    const action = classifyTarget(this.world, h.id, tx, ty);
    const dirs = new Uint8Array(steps.length);
    for (let i = 0; i < steps.length; i++) {
      const cur = steps[i];
      const next = steps[i + 1];
      const prev = i === 0 ? h : steps[i - 1];
      dirs[i] = next ? stepDir(next.x - cur.x, next.y - cur.y) : stepDir(cur.x - prev.x, cur.y - prev.y);
    }
    const days = stepDays(costs, h.movement, heroMaxMovement(h));
    return { heroId: h.id, sx: h.x, sy: h.y, tx, ty, steps, costs, affordable, action, dirs, days: Math.max(0, days[days.length - 1]) };
  }

  // ===== input ====================================================================================

  private inputBlocked(): boolean {
    return !!this.store.battle || this.paused || this.battleShown() || this.bridge.isModalOpen();
  }

  private gameVisible(): boolean {
    const g = document.getElementById('game-root');
    return !g || !g.hidden;
  }

  private screenToTile(mx: number, my: number): { x: number; y: number } {
    const TD = this.TD;
    return { x: Math.floor((mx * this.dpr + this.ox) / TD), y: Math.floor((my * this.dpr + this.oy) / TD) };
  }

  private inMap(x: number, y: number): boolean {
    const m = this.store.map;
    return !!m && x >= 0 && y >= 0 && x < m.width && y < m.height;
  }

  private localPos(e: MouseEvent): [number, number] {
    const r = this.canvas.getBoundingClientRect();
    return [e.clientX - r.left, e.clientY - r.top];
  }

  /** Hero drawn on a tile (animated positions; what you see is what you click). */
  private drawnHeroAt(x: number, y: number): HeroPublic | undefined {
    for (const e of this.drawList) if (Math.round(e.x) === x && Math.round(e.y) === y) return this.store.hero(e.id) ?? e.rec;
    return undefined;
  }

  /** Tile the hovered position targets: a footprint tile maps to its object's visit tile.
   *  Returns a shared object; do not keep it. */
  private hoverTarget(): { x: number; y: number } | null {
    const x = this.hoverX, y = this.hoverY;
    if (!this.inMap(x, y)) return null;
    const obj = this.store.objectAt(x, y);
    const t = this.hoverTgt;
    if (obj && this.explored.isShown(y * this.store.map!.width + x)) {
      t.x = obj.x;
      t.y = obj.y;
    } else {
      t.x = x;
      t.y = y;
    }
    return t;
  }

  private onPointerDown = (e: PointerEvent): void => {
    if (e.button !== 0 && e.button !== 1) return;
    if (this.inputBlocked()) return;
    try {
      this.canvas.setPointerCapture(e.pointerId);
    } catch {
      /* ignore */
    }
    this.drag = { id: e.pointerId, button: e.button, sx: e.clientX, sy: e.clientY, lx: e.clientX, ly: e.clientY, active: e.button === 1 };
    if (e.button === 1) e.preventDefault();
    this.hideTooltip();
  };

  private onPointerMove = (e: PointerEvent): void => {
    const [mx, my] = this.localPos(e);
    this.mouseX = mx;
    this.mouseY = my;
    this.mouseInside = true;
    const d = this.drag;
    if (d && e.pointerId === d.id) {
      if (!d.active && Math.hypot(e.clientX - d.sx, e.clientY - d.sy) > DRAG_THRESHOLD) {
        d.active = true;
        this.hideTooltip();
      }
      if (d.active) {
        this.camera.panBy(-(e.clientX - d.lx) / TILE, -(e.clientY - d.ly) / TILE);
        this.userPanned = true;
        this.followId = null;
        d.lx = e.clientX;
        d.ly = e.clientY;
        this.setCursor('grabbing');
        return;
      }
    }
    this.updateHover(mx, my, performance.now());
  };

  private onPointerUp = (e: PointerEvent): void => {
    const d = this.drag;
    if (!d || e.pointerId !== d.id) return;
    this.drag = null;
    try {
      this.canvas.releasePointerCapture(e.pointerId);
    } catch {
      /* ignore */
    }
    const [mx, my] = this.localPos(e);
    if (!d.active && d.button === 0) this.handleClick(mx, my);
    this.cursor = '';
    this.updateHover(mx, my, performance.now(), true);
  };

  private onPointerCancel = (e: PointerEvent): void => {
    if (this.drag && this.drag.id === e.pointerId) this.drag = null;
    this.cursor = '';
    this.refreshCursor();
  };

  private onPointerLeave = (): void => {
    if (this.drag) return;
    this.mouseInside = false;
    this.hideTooltip();
  };

  private onPointerEnter = (e: PointerEvent): void => {
    // Also fires without a move when an overlay above the map goes away: take the position from the event.
    const [mx, my] = this.localPos(e);
    this.mouseX = mx;
    this.mouseY = my;
    this.mouseInside = true;
    if (!this.drag) this.updateHover(mx, my, performance.now());
  };

  private onAuxClick = (e: MouseEvent): void => {
    if (e.button === 1) e.preventDefault();
  };

  private onContextMenu = (e: MouseEvent): void => {
    e.preventDefault();
    if (this.inputBlocked()) return;
    const [mx, my] = this.localPos(e);
    const { x, y } = this.screenToTile(mx, my);
    if (!this.inMap(x, y)) return;
    this.hideTooltip();
    const hero = this.drawnHeroAt(x, y);
    if (hero) {
      this.bridge.showInfo('hero', hero.id, e.clientX, e.clientY);
      return;
    }
    const obj = this.store.objectAt(x, y);
    if (obj && this.explored.isShown(y * this.store.map!.width + x)) this.bridge.showInfo('obj', obj.id, e.clientX, e.clientY);
  };

  private onWheel = (e: WheelEvent): void => {
    e.preventDefault();
    if (this.inputBlocked() || e.ctrlKey) return;
    const k = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? this.cssH : 1;
    let dx = e.deltaX * k, dy = e.deltaY * k;
    if (e.shiftKey && dx === 0) {
      dx = dy;
      dy = 0;
    }
    this.camera.glideBy(dx / TILE, dy / TILE);
    this.userPanned = true;
    this.followId = null;
  };

  private onKeyDown = (e: KeyboardEvent): void => {
    this.shift = e.shiftKey;
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    if (isTypingTarget(e.target) || !this.gameVisible()) return;
    if (e.key === 'Escape') {
      if (!this.bridge.isModalOpen() && this.preview) {
        this.preview = null;
        this.walkTarget = null;
      }
      return;
    }
    if (this.inputBlocked()) return;
    if (PAN_KEYS[e.code]) {
      this.keys.add(e.code);
      e.preventDefault();
      return;
    }
    if (e.defaultPrevented || e.repeat) return;
    if (e.key === ' ' || e.key === 'n' || e.key === 'N') {
      e.preventDefault();
      this.nextHero();
    }
  };

  private onKeyUp = (e: KeyboardEvent): void => {
    this.shift = e.shiftKey;
    this.keys.delete(e.code);
  };

  private onBlur = (): void => {
    this.keys.clear();
    this.shift = false;
    this.drag = null;
  };

  private nextHero(): void {
    const heroes = this.store.myHeroes();
    if (!heroes.length) return;
    const i = heroes.findIndex((x) => x.id === this.store.selectedHeroId);
    const next = heroes[(i + 1) % heroes.length];
    this.bridge.selectHero(next.id);
    const pose = this.walks.pose(next.id);
    this.centerOn(pose ? pose.tileX : next.x, pose ? pose.tileY : next.y);
  }

  private handleClick(mx: number, my: number): void {
    if (this.inputBlocked()) return;
    const { x, y } = this.screenToTile(mx, my);
    if (!this.inMap(x, y)) return;
    const s = this.store;
    const sel = s.selectedHero();
    const me = s.playerId;

    // own hero: select, or open the hero screen when it is already selected
    const hero = this.drawnHeroAt(x, y);
    if (hero && hero.owner === me) {
      this.armedTown = null;
      if (sel && sel.id === hero.id) {
        if (!this.walks.isWalking(hero.id)) this.bridge.openHero(hero.id);
      } else {
        this.preview = null;
        this.bridge.selectHero(hero.id);
      }
      return;
    }

    const explored = this.explored.isShown(y * s.map!.width + x);
    const obj = explored ? s.objectAt(x, y) : undefined;
    // own town: select its visiting hero; second click (or double click) opens it
    if (obj && obj.kind === 'town' && obj.owner === me) {
      const visitor = s.heroAt(obj.x, obj.y);
      if (visitor && visitor.owner === me) {
        if (sel && sel.id === visitor.id) this.bridge.openTown(obj.id);
        else {
          this.preview = null;
          this.bridge.selectHero(visitor.id);
          this.armedTown = obj.id;
        }
        return;
      }
      if (sel && this.pathClick(sel, obj.x, obj.y, true)) {
        this.armedTown = null;
        return;
      }
      if (this.armedTown === obj.id) {
        this.armedTown = null;
        this.bridge.openTown(obj.id);
      } else {
        this.armedTown = obj.id;
      }
      return;
    }
    this.armedTown = null;
    if (!sel) return;
    const tx = obj ? obj.x : x, ty = obj ? obj.y : y;
    this.pathClick(sel, tx, ty, false);
  }

  /** First click: path preview. Second click on the same target: move. Returns false if unreachable. */
  private pathClick(h: Hero, tx: number, ty: number, quiet: boolean): boolean {
    if (h.inBattle) return false;
    const p = this.preview;
    if (p && p.heroId === h.id && p.tx === tx && p.ty === ty && p.sx === h.x && p.sy === h.y) {
      if (p.affordable === 0) {
        this.bridge.toast(`${h.name} has no movement points left today.`, 'bad');
        return true;
      }
      this.net.send({ t: 'move', heroId: h.id, x: tx, y: ty });
      this.walkTarget = { heroId: h.id, x: tx, y: ty };
      this.walkTrail = { heroId: h.id, p, sentAt: performance.now(), k: 0, started: false };
      this.preview = null;
      this.userPanned = false;
      this.tipKey = '';
      return true;
    }
    const np = this.computePreview(h, tx, ty);
    if (!np) {
      if (!quiet) {
        this.preview = null;
        this.flash = { x: tx, y: ty, until: performance.now() + 750 };
      }
      return false;
    }
    this.preview = np;
    this.tipKey = '';
    return true;
  }

  // ===== hover, cursor, tooltip ===================================================================

  private updateHover(mx: number, my: number, now: number, force = false): void {
    const { x, y } = this.screenToTile(mx, my);
    if (x !== this.hoverX || y !== this.hoverY || force) {
      this.hoverX = x;
      this.hoverY = y;
      if (!this.tipShown) this.hoverSince = now;
      this.refreshCursor();
      if (this.tipShown) this.showTooltip();
    }
    if (this.tipShown) this.placeTooltip();
  }

  private setCursor(css: string): void {
    if (css === this.cursor) return;
    this.cursor = css;
    this.canvas.style.cursor = css;
  }

  private refreshCursor(): void {
    if (this.drag?.active) return;
    this.setCursor(cursorFor(this.cursorKind()));
  }

  private cursorKind(): CursorKind | null {
    if (this.inputBlocked() || !this.mouseInside) return null;
    const x = this.hoverX, y = this.hoverY;
    if (!this.inMap(x, y)) return null;
    const s = this.store;
    const map = s.map!;
    const me = s.playerId;
    const hero = this.drawnHeroAt(x, y);
    const sel = s.selectedHero();
    if (hero && hero.owner === me) return 'select';
    const explored = this.explored.isShown(y * map.width + x);
    const obj = explored ? s.objectAt(x, y) : undefined;
    if (obj && obj.kind === 'town' && obj.owner === me) {
      const visitor = s.heroAt(obj.x, obj.y);
      if (!sel || (visitor && visitor.owner === me)) return 'select';
    }
    if (!sel) return null;
    const tx = obj ? obj.x : x, ty = obj ? obj.y : y;
    if (!obj && !hero) {
      const i = y * map.width + x;
      if (explored && (map.obstacles[i] !== 0 || map.terrain[i] === 7)) return null;
    }
    this.navFor(sel);
    return classifyTarget(this.world, sel.id, tx, ty);
  }

  private hideTooltip(): void {
    this.tipShown = false;
    this.tipKey = '';
    if (this.tooltip && !this.tooltip.hidden) this.tooltip.hidden = true;
  }

  private showTooltip(): void {
    const tip = this.tooltip;
    if (!tip || this.inputBlocked() || !this.mouseInside || this.drag?.active) return;
    const x = this.hoverX, y = this.hoverY;
    const key = `${x},${y}|${this.store.syncVersion}|${this.explored.version}|${this.preview ? `${this.preview.tx},${this.preview.ty},${this.preview.affordable}` : ''}`;
    if (key !== this.tipKey) {
      this.tipKey = key;
      const content = this.tooltipContent(x, y);
      this.tipEmpty = !content;
      if (!content) {
        tip.hidden = true;
        this.tipShown = false;
        return;
      }
      tip.textContent = '';
      const b = document.createElement('b');
      b.textContent = content.title;
      tip.appendChild(b);
      for (const line of content.lines) {
        tip.appendChild(document.createElement('br'));
        const span = document.createElement('span');
        span.textContent = line.text;
        if (line.color) span.style.color = line.color;
        tip.appendChild(span);
      }
    }
    // Same tile as the last call, which had nothing to show (outside the map): stay hidden.
    if (this.tipEmpty) return;
    tip.hidden = false;
    this.tipShown = true;
    this.placeTooltip();
  }

  private placeTooltip(): void {
    const tip = this.tooltip;
    if (!tip || tip.hidden) return;
    const pad = 8;
    const w = tip.offsetWidth, h = tip.offsetHeight;
    // Sit above the hovered tile so the tile itself (and a path marker on it) stays visible;
    // fall back to below the tile near the top edge.
    const tileTop = (this.hoverY * this.TD - this.oy) / this.dpr;
    const tileBottom = tileTop + this.TD / this.dpr;
    let left = this.mouseX + 16;
    let top = tileTop - h - 6;
    if (left + w > this.cssW - pad) left = this.mouseX - w - 12;
    if (top < pad) top = tileBottom + 8;
    if (top + h > this.cssH - pad) top = this.cssH - pad - h;
    tip.style.left = `${Math.max(pad, left)}px`;
    tip.style.top = `${Math.max(pad, top)}px`;
  }

  private ownerLine(owner: string | null): TipLine | null {
    if (!owner) return null;
    const p = this.store.player(owner);
    const name = owner === this.store.playerId ? 'You' : p?.name ?? 'Unknown lord';
    return { text: `Banner of ${name}`, color: playerColor(p ? p.color : -1).light };
  }

  private tooltipContent(x: number, y: number): { title: string; lines: TipLine[] } | null {
    const s = this.store;
    const map = s.map;
    if (!map || !this.inMap(x, y)) return null;
    const lines: TipLine[] = [];
    let title: string;
    if (!this.explored.isShown(y * map.width + x)) {
      title = 'Unexplored lands';
      lines.push({ text: 'Send a hero to lift the fog.', color: '#bba67e' });
    } else {
      const hero = this.drawnHeroAt(x, y);
      const obj = s.objectAt(x, y);
      if (hero) {
        title = hero.name;
        lines.push({ text: heroSubtitle(hero) });
        const ol = this.ownerLine(hero.owner);
        if (ol) lines.push(ol);
        const full = s.hero(hero.id) as Hero | undefined;
        if (full && hero.owner === s.playerId && typeof full.movement === 'number') {
          lines.push({ text: `Movement ${full.movement} / ${heroMaxMovement(full)}`, color: '#bba67e' });
        }
      } else if (obj) {
        title = objectName(obj);
        const sel = s.selectedHero();
        const detail = objectDetail(obj, (id) => (id === s.playerId ? 'you' : s.player(id)?.name ?? null), sel?.id ?? null);
        if (detail) lines.push({ text: detail });
        if ((obj.kind === 'town' || obj.kind === 'mine' || obj.kind === 'dwelling') && obj.owner) {
          const ol = this.ownerLine(obj.owner);
          if (ol) lines.push(ol);
        }
      } else {
        title = terrainLabel(map, x, y);
      }
    }
    const p = this.preview;
    const tgt = this.hoverTarget();
    if (p && tgt && p.tx === tgt.x && p.ty === tgt.y) {
      const total = p.costs[p.costs.length - 1];
      const today = p.affordable >= p.steps.length;
      const verb = ACTION_VERBS[p.action];
      let text: string;
      if (today) text = `${verb}: ${total} movement points. Click again to go.`;
      else {
        const when = p.days === 1 ? 'one day’s march' : p.days > 1 ? `${p.days} days’ march` : 'beyond today’s reach';
        text = `${verb}: ${when}. ${p.affordable > 0 ? 'Click again to set out.' : 'No movement left today.'}`;
      }
      lines.push({ text, color: today ? '#8ee07a' : '#ff8a72' });
    }
    return { title, lines };
  }
}
