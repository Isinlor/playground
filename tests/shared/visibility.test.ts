// Vision and fog of war (SPEC 2.4, API 3.3): the disc rule dx^2 + dy^2 <= (r + 0.5)^2, clipping at map
// edges, vision sources of a player group, explored bitsets.
import { describe, expect, it } from 'vitest';
import { VISION_DWELLING, VISION_HERO, VISION_MINE, VISION_TOWN } from '../../shared/constants';
import { START_TOWN_BUILDINGS } from '../../shared/data/buildings';
import { bitGet, newBitset } from '../../shared/grid';
import { Rng } from '../../shared/rng';
import { emptyArmy, newHero } from '../../shared/rules';
import type { Hero, WorldObject } from '../../shared/types';
import {
  computeVisible, isObjectExplored, isTileVisible, markExplored, revealDisc, visionSources,
} from '../../shared/visibility';
import type { VisionSource } from '../../shared/visibility';

function bruteForce(width: number, height: number, sources: VisionSource[]): Uint8Array {
  const vis = new Uint8Array(width * height);
  for (const s of sources) {
    for (let y = 0; y < height; y++) {
      for (let x = 0; x < width; x++) {
        const dx = x - s.x;
        const dy = y - s.y;
        if (dx * dx + dy * dy <= (s.r + 0.5) * (s.r + 0.5)) vis[y * width + x] = 1;
      }
    }
  }
  return vis;
}

function hero(id: string, owner: string, x: number, y: number, patch: Partial<Hero> = {}): Hero {
  return { ...newHero({ id, owner, name: id, heroClass: 'warden', portrait: 1, x, y }), skills: [], ...patch };
}

describe('computeVisible', () => {
  it('uses the disc rule dx^2 + dy^2 <= (r + 0.5)^2', () => {
    const vis = computeVisible(21, 21, [{ x: 10, y: 10, r: 5 }]);
    const v = (dx: number, dy: number): boolean => isTileVisible(vis, 21, 21, 10 + dx, 10 + dy);
    expect(v(0, 0)).toBe(true);
    expect(v(5, 0)).toBe(true);
    expect(v(0, -5)).toBe(true);
    expect(v(5, 2)).toBe(true); // 29 <= 30.25
    expect(v(4, 3)).toBe(true); // 25
    expect(v(4, 4)).toBe(false); // 32
    expect(v(5, 3)).toBe(false); // 34
    expect(v(6, 0)).toBe(false); // 36
    let count = 0;
    for (const b of vis) count += b;
    expect(count).toBe(97);
  });

  it('matches a brute-force reference, including map edges and radius 0', () => {
    const rng = new Rng(77);
    for (let k = 0; k < 25; k++) {
      const w = rng.int(5, 30);
      const h = rng.int(5, 30);
      const sources: VisionSource[] = [];
      const ns = rng.int(1, 4);
      for (let s = 0; s < ns; s++) sources.push({ x: rng.int(-2, w + 1), y: rng.int(-2, h + 1), r: rng.int(0, 8) });
      expect(Array.from(computeVisible(w, h, sources))).toEqual(Array.from(bruteForce(w, h, sources)));
    }
    const single = computeVisible(3, 3, [{ x: 1, y: 1, r: 0 }]);
    expect(Array.from(single)).toEqual([0, 0, 0, 0, 1, 0, 0, 0, 0]);
    expect(isTileVisible(single, 3, 3, 5, 5)).toBe(false);
  });
});

describe('visionSources', () => {
  it('collects heroes and owned towns, mines and dwellings of the player group', () => {
    const objects: WorldObject[] = [
      {
        id: 'o1', kind: 'town', x: 5, y: 5, name: 'A', faction: 'dominion', owner: 'p1', buildings: [...START_TOWN_BUILDINGS],
        builtToday: false, garrison: emptyArmy(), available: {}, guildSpells: [], tavernOffers: [], startSite: true,
      },
      {
        id: 'o2', kind: 'town', x: 15, y: 5, name: 'B', faction: 'sylvan', owner: null, buildings: [...START_TOWN_BUILDINGS],
        builtToday: false, garrison: emptyArmy(), available: {}, guildSpells: [], tavernOffers: [], startSite: true,
      },
      { id: 'o3', kind: 'mine', x: 8, y: 9, resource: 'ore', owner: 'p2' },
      { id: 'o4', kind: 'mine', x: 2, y: 9, resource: 'ore', owner: 'p3' },
      { id: 'o5', kind: 'dwelling', x: 12, y: 12, creature: 'militia', available: 0, owner: 'p1' },
      { id: 'o6', kind: 'chest', x: 1, y: 1, gold: 1, xp: 1 },
    ];
    const heroes = [
      hero('h1', 'p1', 3, 3),
      hero('h2', 'p2', 7, 7, { skills: [{ id: 'scouting', level: 2 }], artifacts: { boots: 'rangers_boots' } }),
      hero('h3', 'p3', 9, 9),
    ];
    const sources = visionSources(new Set(['p1', 'p2']), objects, heroes);
    expect(sources).toEqual(expect.arrayContaining([
      { x: 3, y: 3, r: VISION_HERO },
      { x: 7, y: 7, r: VISION_HERO + 2 + 1 },
      { x: 5, y: 5, r: VISION_TOWN },
      { x: 8, y: 9, r: VISION_MINE },
      { x: 12, y: 12, r: VISION_DWELLING },
    ]));
    expect(sources).toHaveLength(5);
    expect(visionSources(new Set(['nobody']), objects, heroes)).toEqual([]);
  });
});

describe('explored bitsets', () => {
  it('reveals discs and reports only newly explored tiles', () => {
    const w = 12;
    const h = 10;
    const bits = newBitset(w * h);
    const first = revealDisc(bits, w, h, 2, 2, 2);
    const ref = bruteForce(w, h, [{ x: 2, y: 2, r: 2 }]);
    const expected: number[] = [];
    ref.forEach((b, i) => {
      if (b) expected.push(i);
    });
    expect(first).toEqual(expected);
    for (const i of expected) expect(bitGet(bits, i)).toBe(true);
    expect(revealDisc(bits, w, h, 2, 2, 2)).toEqual([]);
    const second = revealDisc(bits, w, h, 4, 2, 2);
    expect(second.length).toBeGreaterThan(0);
    expect(second.every((i) => !expected.includes(i))).toBe(true);
    expect([...second].sort((a, b) => a - b)).toEqual(second);
  });

  it('marks visible tiles as explored', () => {
    const w = 8;
    const h = 8;
    const bits = newBitset(w * h);
    const vis = computeVisible(w, h, [{ x: 0, y: 0, r: 1 }]);
    expect(markExplored(bits, vis)).toEqual([0, 1, 8, 9]);
    expect(markExplored(bits, vis)).toEqual([]);
  });

  it('treats an object as explored when any of its tiles is', () => {
    const w = 10;
    const h = 10;
    const bits = newBitset(w * h);
    revealDisc(bits, w, h, 3, 2, 0); // only tile (3,2)
    const town = { kind: 'town' as const, x: 4, y: 3 }; // footprint includes (3,2)
    expect(isObjectExplored(town, bits, w, h)).toBe(true);
    expect(isObjectExplored({ kind: 'chest', x: 4, y: 3 }, bits, w, h)).toBe(false);
    expect(isObjectExplored({ kind: 'chest', x: 3, y: 2 }, bits, w, h)).toBe(true);
  });
});

describe('degenerate vision sources (review hardening)', () => {
  const count = (v: Uint8Array): number => v.reduce((a, b) => a + b, 0);

  it('terminates for infinite and astronomically large radii (the whole map becomes visible)', () => {
    for (const r of [Number.POSITIVE_INFINITY, 1e300, Number.MAX_VALUE, 2 ** 60, 1e9]) {
      expect(count(computeVisible(10, 8, [{ x: 2, y: 3, r }]))).toBe(80);
    }
    // A far-away source with a radius that reaches the map still lights it exactly.
    expect(Array.from(computeVisible(12, 9, [{ x: -40, y: -30, r: 1e12 }]))).toEqual(new Array(108).fill(1));
    const far = { x: -20, y: 4, r: 25 };
    expect(Array.from(computeVisible(12, 9, [far]))).toEqual(Array.from(bruteForce(12, 9, [far])));
  });

  it('ignores sources with a non-finite or absurd center, and NaN / negative radii', () => {
    for (const s of [
      { x: Number.NaN, y: 2, r: 5 }, { x: 2, y: Number.POSITIVE_INFINITY, r: 5 }, { x: 1e300, y: 0, r: Number.POSITIVE_INFINITY },
      { x: 2, y: 2, r: Number.NaN }, { x: 2, y: 2, r: -1 },
    ]) {
      expect(count(computeVisible(6, 6, [s]))).toBe(0);
    }
  });

  it('revealDisc with an infinite radius reveals every tile exactly once', () => {
    const bits = newBitset(7 * 5);
    expect(revealDisc(bits, 7, 5, 3, 2, Number.POSITIVE_INFINITY)).toEqual(Array.from({ length: 35 }, (_, i) => i));
    expect(revealDisc(bits, 7, 5, 0, 0, Number.POSITIVE_INFINITY)).toEqual([]);
  });
});
