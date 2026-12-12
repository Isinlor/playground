// Fog-of-war bookkeeping for the adventure view (agent: client-adventure). Pure logic, no DOM.
//  - computeVision: tiles currently visible to the player's group (own + allied heroes, towns, mines,
//    dwellings) using shared/visibility, with heroes at their *animated* positions;
//  - ExploredView: the explored set as displayed. Tiles the server reports as newly explored while one of
//    our heroes is still walking are held back and revealed progressively as the animated hero gets near,
//    so the fog recedes with the walk instead of jumping open at its start.
import type { Hero, HeroPublic, PlayerPublic, WorldObject } from '../../../shared/types';
import { VISION_HERO } from '../../../shared/constants';
import { heroVision } from '../../../shared/rules';
import { computeVisible, visionSources, type VisionSource } from '../../../shared/visibility';

/** The player plus all members of its alliance. */
export function visionGroup(playerId: string | null, allianceId: string | null, players: Iterable<PlayerPublic>): Set<string> {
  const group = new Set<string>();
  if (playerId) group.add(playerId);
  if (allianceId) for (const p of players) if (p.allianceId === allianceId) group.add(p.id);
  return group;
}

/** Vision radius of a hero record (public records lack skills/artifacts: base radius). */
export function heroVisionRadius(h: Hero | HeroPublic): number {
  const full = h as Hero;
  if (Array.isArray(full.skills) && full.artifacts && typeof full.artifacts === 'object') return heroVision(full);
  return VISION_HERO;
}

export interface VisionHero {
  owner: string;
  x: number;
  y: number;
  r: number;
}

/** Currently visible tiles (1 byte per tile) for the group. Hero positions must be integer tiles. */
export function computeVision(width: number, height: number, group: Set<string>, objects: Iterable<WorldObject>, heroes: Iterable<VisionHero>): Uint8Array {
  const sources: VisionSource[] = visionSources(group, objects, []);
  for (const h of heroes) if (group.has(h.owner)) sources.push({ x: h.x, y: h.y, r: h.r });
  return computeVisible(width, height, sources);
}

/** Calls fn for every in-bounds tile index within radius r (SPEC 2.4 disc rule) of (x, y). */
export function forEachInDisc(width: number, height: number, x: number, y: number, r: number, fn: (i: number) => void): void {
  if (!(r >= 0)) return;
  const lim = (r + 0.5) * (r + 0.5);
  const R = Math.floor(r + 0.5);
  for (let ty = Math.max(0, y - R); ty <= Math.min(height - 1, y + R); ty++) {
    const dy = ty - y;
    for (let tx = Math.max(0, x - R); tx <= Math.min(width - 1, x + R); tx++) {
      const dx = tx - x;
      if (dx * dx + dy * dy <= lim) fn(ty * width + tx);
    }
  }
}

/** Displayed explored set with deferred (progressive) reveals. */
export class ExploredView {
  width = 0;
  height = 0;
  /** Displayed explored bitset (bit i = tile i), same layout as Store.explored. */
  shown: Uint8Array = new Uint8Array(0);
  /** 1 = explored on the server but not displayed yet. */
  private pending: Uint8Array = new Uint8Array(0);
  pendingCount = 0;
  /** Bumped whenever `shown` changes. */
  version = 0;
  /** Tile indices whose displayed state changed since the last drain (-1 entry = everything changed). */
  readonly changed: number[] = [];
  /** Time (ms) the oldest pending reveal was queued (safety flush). */
  pendingSince = 0;

  reset(width: number, height: number, bits: Uint8Array | null): void {
    this.width = width;
    this.height = height;
    const nbytes = Math.ceil((width * height) / 8);
    this.shown = new Uint8Array(nbytes);
    if (bits) this.shown.set(bits.subarray(0, nbytes));
    this.pending = new Uint8Array(width * height);
    this.pendingCount = 0;
    this.changed.length = 0;
    this.changed.push(-1);
    this.version++;
  }

  isShown(i: number): boolean {
    return (this.shown[i >> 3] & (1 << (i & 7))) !== 0;
  }

  private show(i: number): void {
    this.shown[i >> 3] |= 1 << (i & 7);
    this.changed.push(i);
  }

  /**
   * Bring the displayed set up to date with the store's bitset. New tiles are revealed at once, or queued
   * when `defer` is true (one of our heroes is walking). Tiles that vanished from the store are hidden.
   */
  sync(bits: Uint8Array, defer: boolean, now: number): void {
    const n = this.width * this.height;
    let changed = false;
    const len = Math.min(bits.length, this.shown.length);
    for (let b = 0; b < len; b++) {
      const s = bits[b], d = this.shown[b];
      if (s === d) continue;
      const added = s & ~d;
      const removed = d & ~s;
      for (let k = 0; k < 8; k++) {
        const i = b * 8 + k;
        if (i >= n) break;
        const m = 1 << k;
        if (removed & m) {
          this.shown[b] &= ~m;
          if (this.pending[i]) {
            this.pending[i] = 0;
            this.pendingCount--;
          }
          this.changed.push(i);
          changed = true;
        } else if (added & m) {
          if (defer) {
            if (!this.pending[i]) {
              if (this.pendingCount === 0) this.pendingSince = now;
              this.pending[i] = 1;
              this.pendingCount++;
            }
          } else {
            this.show(i);
            if (this.pending[i]) {
              this.pending[i] = 0;
              this.pendingCount--;
            }
            changed = true;
          }
        }
      }
    }
    if (changed) this.version++;
  }

  /** Reveal pending tiles within radius r of (x, y). Returns true if anything was revealed. */
  revealDisc(x: number, y: number, r: number): boolean {
    if (this.pendingCount === 0) return false;
    let any = false;
    forEachInDisc(this.width, this.height, Math.round(x), Math.round(y), r, (i) => {
      if (!this.pending[i]) return;
      this.pending[i] = 0;
      this.pendingCount--;
      this.show(i);
      any = true;
    });
    if (any) this.version++;
    return any;
  }

  /** Reveal everything that is pending. */
  flush(): boolean {
    if (this.pendingCount === 0) return false;
    const n = this.width * this.height;
    for (let i = 0; i < n; i++) {
      if (!this.pending[i]) continue;
      this.pending[i] = 0;
      this.show(i);
    }
    this.pendingCount = 0;
    this.version++;
    return true;
  }
}
