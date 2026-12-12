// Art warm-up for the adventure map (agent: client-adventure).
// The art module renders sprites and animation frames lazily the first time they are drawn, which
// costs a few milliseconds per new frame (a creature's idle cycle has 14-24 of them). Without help that
// work lands in the frames where a new monster type scrolls into view, as visible hitches. ArtWarmer
// replays the upcoming draws into a 1x1 scratch canvas during spare frame time, nearest art first, so
// the caches are warm before the camera gets there. Only exported art APIs are used.

import type { HeroPublic, WorldObject } from '../../../shared/types';
import type { PlayerColor } from '../../../shared/constants';
import { drawMapObject } from '../../render/objects';
import { drawHeroOnMap } from '../../render/heroes';

interface WarmJob {
  obj: WorldObject | null;
  hero: HeroPublic | null;
  color: PlayerColor | null;
  t: number;
  moving: boolean;
  /** Art key completed by this job (set on the key's last job only). */
  doneKey: string | null;
}

/** Longest idle cycle of any creature (s) and a time step shorter than any idle frame. */
const IDLE_SPAN = 3.6;
const IDLE_STEP = 0.05;
/** Hero trot frames are picked by floor(t * 8) % 4. */
const TROT_TIMES = [0, 0.125, 0.25, 0.375];

/** Objects sharing a key share their cached art. */
export function artKey(o: WorldObject): string {
  switch (o.kind) {
    case 'monster':
      return `m|${o.creature}`;
    case 'dwelling':
      return `d|${o.creature}`;
    case 'mine':
      return `n|${o.resource}`;
    case 'resource':
      return `r|${o.resource}`;
    case 'town':
      return `t|${o.faction}|${o.buildings.length}`;
    case 'shrine':
      return `s|${o.spell}`;
    case 'statue':
      return `u|${o.stat}`;
    case 'artifact':
      return `a|${o.artifact}`;
    default:
      return o.kind;
  }
}

export class ArtWarmer {
  private ctx: CanvasRenderingContext2D | null = null;
  private jobs: WarmJob[] = [];
  private idx = 0;
  private done = new Set<string>();
  private T = 0;
  /** Centre (tiles) of the last plan. */
  cx = -1e9;
  cy = -1e9;

  pending(): boolean {
    return this.idx < this.jobs.length;
  }

  /** Queue warm-up draws for art within `r` tiles of (cx, cy), nearest first. A new tile size starts over. */
  plan(
    T: number,
    cx: number,
    cy: number,
    r: number,
    objects: Iterable<WorldObject>,
    heroes: Iterable<HeroPublic>,
    colorOf: (owner: string | null) => PlayerColor | null,
  ): void {
    if (T !== this.T) {
      this.T = T;
      this.done.clear();
    }
    this.cx = cx;
    this.cy = cy;
    const queued = new Set<string>();
    const cand: { d: number; key: string; obj: WorldObject | null; hero: HeroPublic | null }[] = [];
    for (const o of objects) {
      const d = Math.max(Math.abs(o.x - cx), Math.abs(o.y - cy));
      if (d > r) continue;
      const key = artKey(o);
      if (this.done.has(key) || queued.has(key)) continue;
      queued.add(key);
      cand.push({ d, key, obj: o, hero: null });
    }
    for (const h of heroes) {
      const d = Math.max(Math.abs(h.x - cx), Math.abs(h.y - cy));
      if (d > r) continue;
      const key = `h|${h.faction}|${h.heroClass}|${colorOf(h.owner)?.name ?? '-'}`;
      if (this.done.has(key) || queued.has(key)) continue;
      queued.add(key);
      cand.push({ d, key, obj: null, hero: h });
    }
    cand.sort((a, b) => a.d - b.d);
    const jobs = this.jobs;
    jobs.length = 0;
    this.idx = 0;
    for (const c of cand) {
      if (c.obj) {
        const o = c.obj;
        const color = colorOf('owner' in o ? o.owner : null);
        if (o.kind === 'monster') {
          for (let t = 0; t < IDLE_SPAN; t += IDLE_STEP) jobs.push({ obj: o, hero: null, color, t, moving: false, doneKey: null });
          jobs[jobs.length - 1].doneKey = c.key;
        } else {
          jobs.push({ obj: o, hero: null, color, t: 0, moving: false, doneKey: c.key });
        }
      } else if (c.hero) {
        const color = colorOf(c.hero.owner);
        if (!color) continue;
        for (const facing of [1, -1] as const) {
          const hero: HeroPublic = { ...c.hero, facing };
          jobs.push({ obj: null, hero, color, t: 0, moving: false, doneKey: null });
          for (const t of TROT_TIMES) jobs.push({ obj: null, hero, color, t, moving: true, doneKey: null });
        }
        jobs[jobs.length - 1].doneKey = c.key;
      }
    }
  }

  /** Run queued draws for at most `budgetMs`. */
  run(budgetMs: number): void {
    if (!this.ctx) {
      const c = document.createElement('canvas');
      c.width = 1;
      c.height = 1;
      this.ctx = c.getContext('2d');
      if (!this.ctx) {
        this.jobs.length = 0;
        return;
      }
    }
    const ctx = this.ctx;
    const end = performance.now() + budgetMs;
    while (this.idx < this.jobs.length) {
      const j = this.jobs[this.idx++];
      if (j.obj) drawMapObject(ctx, j.obj, 0, 0, this.T, j.t, j.color);
      else if (j.hero && j.color) drawHeroOnMap(ctx, j.hero, 0, 0, this.T, j.color, j.t, j.moving);
      if (j.doneKey) this.done.add(j.doneKey);
      if (performance.now() >= end) break;
    }
    if (this.idx >= this.jobs.length) {
      this.jobs.length = 0;
      this.idx = 0;
    }
  }
}
