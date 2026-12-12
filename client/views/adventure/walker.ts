// Hero walk animations on the adventure map (agent: client-adventure). Pure logic, no DOM.
// The server sends `heroPath` (start tile + steps) before the sync that carries the new position. Each
// hero gets a queue of steps that is played at ~6 tiles/s (long walks are sped up so a walk never takes
// much longer than WALK_MAX_MS); consecutive paths are appended. The view draws heroes at the animated
// position until the walk is over, even if the store already holds the final position.
import type { HeroPublic } from '../../../shared/types';

/** Normal walking speed (tiles per second); the auto-open dialogs in ui/modals assume the same. */
export const WALK_TILES_PER_SEC = 6;
/** Upper bound for one path's animation (ms); longer paths walk faster. */
export const WALK_MAX_MS = 2400;

export interface WalkPose {
  x: number;
  y: number;
  facing: 1 | -1;
  /** Tile the hero is entering (used for progressive fog reveal / vision). */
  tileX: number;
  tileY: number;
}

interface Walk {
  /** Flat list of points [x0, y0, x1, y1, ...]; segment i goes from point i to point i+1. */
  pts: number[];
  /** Duration (ms) of each segment. */
  dur: number[];
  idx: number;
  /** Start time (ms) of the current segment. */
  t0: number;
  facing: 1 | -1;
  /** Copy of the hero record taken when the walk started (drawn if the store drops the hero meanwhile). */
  snapshot: HeroPublic | null;
  pose: WalkPose;
}

export class HeroWalks {
  private walks = new Map<string, Walk>();
  /** Hero ids whose walk finished during the last update() (drained by the caller). */
  readonly finished: string[] = [];
  /** Bumped whenever any walking hero enters a new tile. */
  tileVersion = 0;

  /** Queue a path. `from` is the start tile, `path` the steps (start excluded). */
  enqueue(heroId: string, from: readonly [number, number], path: readonly (readonly [number, number])[], now: number, snapshot: HeroPublic | null): void {
    if (!path.length) return;
    const stepMs = Math.min(1000 / WALK_TILES_PER_SEC, WALK_MAX_MS / path.length);
    let w = this.walks.get(heroId);
    const n = w ? w.pts.length : 0;
    if (w && w.pts[n - 2] === from[0] && w.pts[n - 1] === from[1]) {
      for (const [x, y] of path) {
        w.pts.push(x, y);
        w.dur.push(stepMs);
      }
      if (snapshot) w.snapshot = snapshot;
      return;
    }
    const facing: 1 | -1 = w ? w.facing : snapshot && snapshot.facing < 0 ? -1 : 1;
    w = {
      pts: [from[0], from[1]],
      dur: [],
      idx: 0,
      t0: now,
      facing,
      snapshot,
      pose: { x: from[0], y: from[1], facing, tileX: from[0], tileY: from[1] },
    };
    for (const [x, y] of path) {
      w.pts.push(x, y);
      w.dur.push(stepMs);
    }
    this.walks.set(heroId, w);
    this.applyPose(w, now);
    this.tileVersion++;
  }

  /** Advance all walks to time `now` (ms). Returns true if anything is walking. */
  update(now: number): boolean {
    if (this.walks.size === 0) return false;
    this.now = now;
    this.walks.forEach(this.advance); // no iterator/entry allocations per frame
    return this.walks.size > 0;
  }

  private now = 0;

  private advance = (w: Walk, id: string): void => {
    const now = this.now;
    const before = w.idx;
    while (w.idx < w.dur.length && now - w.t0 >= w.dur[w.idx]) {
      w.t0 += w.dur[w.idx];
      w.idx++;
    }
    if (w.idx >= w.dur.length) {
      this.walks.delete(id);
      this.finished.push(id);
      this.tileVersion++;
      return;
    }
    if (w.idx !== before) this.tileVersion++;
    this.applyPose(w, now);
  };

  private applyPose(w: Walk, now: number): void {
    const i = w.idx * 2;
    const x0 = w.pts[i], y0 = w.pts[i + 1], x1 = w.pts[i + 2], y1 = w.pts[i + 3];
    const d = w.dur[w.idx] || 1;
    const f = Math.min(1, Math.max(0, (now - w.t0) / d));
    if (x1 > x0) w.facing = 1;
    else if (x1 < x0) w.facing = -1;
    const p = w.pose;
    p.x = x0 + (x1 - x0) * f;
    p.y = y0 + (y1 - y0) * f;
    p.facing = w.facing;
    p.tileX = x1;
    p.tileY = y1;
  }

  /** Current animated pose of a walking hero (undefined when idle). Do not keep the object. */
  pose(heroId: string): WalkPose | undefined {
    return this.walks.get(heroId)?.pose;
  }

  snapshot(heroId: string): HeroPublic | null {
    return this.walks.get(heroId)?.snapshot ?? null;
  }

  isWalking(heroId: string): boolean {
    return this.walks.has(heroId);
  }

  get size(): number {
    return this.walks.size;
  }

  /** Ids of all walking heroes. */
  ids(): IterableIterator<string> {
    return this.walks.keys();
  }

  /** Final tile of a hero's queued walk. */
  destination(heroId: string): [number, number] | null {
    const w = this.walks.get(heroId);
    if (!w) return null;
    const n = w.pts.length;
    return [w.pts[n - 2], w.pts[n - 1]];
  }

  /** Remaining walk time in ms at time `now`. Purely time based: correct even when update() has not run
   *  for a while (e.g. the view was paused), when the current segment index is stale. */
  remainingMs(heroId: string, now: number): number {
    const w = this.walks.get(heroId);
    if (!w) return 0;
    let elapsed = Math.max(0, now - w.t0);
    let ms = 0;
    for (let i = w.idx; i < w.dur.length; i++) {
      const d = w.dur[i];
      if (elapsed >= d) {
        elapsed -= d;
        continue;
      }
      ms += d - elapsed;
      elapsed = 0;
    }
    return ms;
  }

  /** Drop every walk (e.g. on a full re-init). */
  clear(): void {
    this.walks.clear();
    this.finished.length = 0;
    this.tileVersion++;
  }
}
