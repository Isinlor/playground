// Dev preview for the adventure-map art (agent: map-art). Open /preview-map.html with the Vite dev server.
// Query params: ?only=terrain|objects|heroes|portraits|seams|bench  &t=<seconds>  &anim=1 (live animation + fps)
//   bench: &tiles=48,72 &reps=2 &seed=1234 &size=64 (chunk bake timings, cold and re-bake)
//   gbench: &tile=48 &runs=5 (min-of-runs ground / mountain layer timings per chunk)
import type { BuildingId, DecodedMap, FactionId, HeroPublic, WorldObject, TownObj, PrimaryStat, SpellId, ResourceId } from '../../shared/types';
import { RESOURCE_IDS, ARMY_SLOTS } from '../../shared/types';
import { playerColor, type PlayerColor } from '../../shared/constants';
import { CREATURE_LIST } from '../../shared/data/creatures';
import { ARTIFACT_LIST } from '../../shared/data/artifacts';
import { HERO_CLASSES, FACTIONS } from '../../shared/data/factions';
import { TerrainRenderer, CHUNK_TILES } from '../render/terrain';
import { drawMapObject } from '../render/objects';
import { drawHeroOnMap, heroPortrait } from '../render/heroes';

const T = 48;
const params = new URLSearchParams(location.search);
const only = params.get('only');
const tParam = Number(params.get('t') ?? '1.3');
const anim = params.get('anim') === '1';
const stats: string[] = [];
const root = document.getElementById('root')!;
const statsEl = document.getElementById('stats')!;

// ----- synthetic map -------------------------------------------------------------------------------
const TER = { grass: 0, dirt: 1, sand: 2, snow: 3, swamp: 4, rough: 5, lava: 6, water: 7 } as const;
const OB = { none: 0, forest: 1, mountain: 2, rocks: 3 } as const;

function newMap(w: number, h: number, fill: number): DecodedMap {
  const m: DecodedMap = { width: w, height: h, terrain: new Uint8Array(w * h), obstacles: new Uint8Array(w * h), roads: new Uint8Array(w * h) };
  m.terrain.fill(fill);
  return m;
}

function hashN(x: number, y: number): number {
  let h = Math.imul(x, 374761393) ^ Math.imul(y, 668265263);
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
}

/** Paint an irregular blob of terrain (ellipse with per-tile noise on the edge). */
function blob(m: DecodedMap, layer: 'terrain' | 'obstacles', cx: number, cy: number, rx: number, ry: number, v: number, rough = 0.35): void {
  for (let y = Math.floor(cy - ry - 2); y <= cy + ry + 2; y++) {
    for (let x = Math.floor(cx - rx - 2); x <= cx + rx + 2; x++) {
      if (x < 0 || y < 0 || x >= m.width || y >= m.height) continue;
      const d = ((x - cx) / rx) ** 2 + ((y - cy) / ry) ** 2;
      if (d < 1 + (hashN(x * 3 + v, y * 7 + v) - 0.5) * rough * 2) m[layer][y * m.width + x] = v;
    }
  }
}

function rect(m: DecodedMap, layer: 'terrain' | 'obstacles' | 'roads', x0: number, y0: number, x1: number, y1: number, v: number): void {
  for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) {
    if (x >= 0 && y >= 0 && x < m.width && y < m.height) m[layer][y * m.width + x] = v;
  }
}

/** Rasterise a road polyline with 8-connected steps (diagonal where both coordinates change). */
function road(m: DecodedMap, pts: [number, number][]): void {
  let [x, y] = pts[0];
  m.roads[y * m.width + x] = 1;
  for (let i = 1; i < pts.length; i++) {
    const [tx, ty] = pts[i];
    while (x !== tx || y !== ty) {
      x += Math.sign(tx - x);
      y += Math.sign(ty - y);
      m.roads[y * m.width + x] = 1;
      m.obstacles[y * m.width + x] = 0;
    }
  }
}

function buildWorld(): DecodedMap {
  const m = newMap(48, 32, TER.grass);
  blob(m, 'terrain', 5, 4, 8, 6, TER.dirt);
  blob(m, 'terrain', 20, 3, 7, 5, TER.rough);
  blob(m, 'terrain', 40, 4, 10, 8, TER.snow);
  blob(m, 'terrain', 6, 18, 7, 7, TER.sand);
  blob(m, 'terrain', 18, 27, 8, 5, TER.swamp);
  blob(m, 'terrain', 40, 26, 9, 7, TER.lava);
  // sea on the left with a ragged coast, central lake with an island, swamp ponds, a river
  rect(m, 'terrain', 0, 13, 1, 31, TER.water);
  blob(m, 'terrain', 1, 24, 3, 9, TER.water);
  blob(m, 'terrain', 22, 16, 4.5, 3.2, TER.water, 0.2);
  rect(m, 'terrain', 22, 16, 22, 16, TER.grass);
  blob(m, 'terrain', 16, 28, 1.6, 1.2, TER.water, 0.2);
  blob(m, 'terrain', 21, 30, 1.8, 1.2, TER.water, 0.2);
  for (const [x, y] of [[26, 18], [27, 19], [27, 20], [28, 21], [29, 22], [29, 23], [30, 24], [31, 25], [31, 26]] as [number, number][]) m.terrain[y * m.width + x] = TER.water;
  blob(m, 'terrain', 44, 15, 2.2, 1.6, TER.water, 0.2);
  // forests per terrain
  blob(m, 'obstacles', 4, 2, 2.5, 1.6, OB.forest);
  blob(m, 'obstacles', 19, 1.5, 2.5, 1.5, OB.forest);
  blob(m, 'obstacles', 43, 5, 2.5, 2, OB.forest);
  blob(m, 'obstacles', 7, 15, 1.8, 1.6, OB.forest);
  blob(m, 'obstacles', 16, 25, 2, 1.4, OB.forest);
  blob(m, 'obstacles', 42, 28, 2.4, 1.6, OB.forest);
  blob(m, 'obstacles', 30, 15, 2.6, 2, OB.forest);
  blob(m, 'obstacles', 13, 13, 1.6, 1.4, OB.forest);
  // mountains per terrain
  rect(m, 'obstacles', 9, 1, 12, 1, OB.mountain);
  rect(m, 'obstacles', 10, 2, 11, 2, OB.mountain);
  rect(m, 'obstacles', 24, 4, 26, 5, OB.mountain);
  rect(m, 'obstacles', 33, 6, 38, 6, OB.mountain);
  rect(m, 'obstacles', 34, 7, 36, 7, OB.mountain);
  rect(m, 'obstacles', 5, 21, 7, 22, OB.mountain);
  rect(m, 'obstacles', 22, 26, 23, 27, OB.mountain);
  rect(m, 'obstacles', 36, 24, 38, 25, OB.mountain);
  rect(m, 'obstacles', 37, 26, 37, 26, OB.mountain);
  rect(m, 'obstacles', 40, 17, 43, 18, OB.mountain);
  rect(m, 'obstacles', 33, 10, 33, 10, OB.mountain);
  // rock groups
  for (const [x, y] of [[2, 9], [16, 5], [27, 1], [45, 10], [9, 25], [14, 22], [25, 29], [33, 29], [45, 22], [12, 18], [36, 18]] as [number, number][]) {
    m.obstacles[y * m.width + x] = OB.rocks;
  }
  // roads with turns, diagonals and a junction
  road(m, [[0, 7], [9, 7], [13, 11], [13, 20], [17, 20], [20, 21], [27, 21]]);
  road(m, [[26, 22], [34, 22], [37, 19], [37, 15], [47, 15]]);
  road(m, [[30, 0], [30, 8], [34, 12], [37, 15]]);
  road(m, [[9, 7], [9, 12], [7, 14], [7, 19], [10, 22], [10, 30]]);
  road(m, [[44, 20], [47, 20]]);
  // keep obstacles off water
  for (let i = 0; i < m.width * m.height; i++) if (m.terrain[i] === TER.water) m.obstacles[i] = 0;
  return m;
}

// ----- objects ----------------------------------------------------------------------------------------
let oid = 0;
const id = () => `o${++oid}`;
const ALL_BUILDINGS: BuildingId[] = ['hall1', 'hall2', 'hall3', 'hall4', 'fort1', 'fort2', 'fort3', 'tavern', 'market', 'treasury', 'guild1', 'guild2', 'guild3', 'dwell1', 'dwell2', 'dwell3', 'dwell4', 'dwell5', 'dwell6', 'dwell7'];

function town(faction: FactionId, fort: number, x: number, y: number, owner: string | null): TownObj {
  const b: BuildingId[] = ['hall1', 'tavern', 'dwell1'];
  if (fort >= 1) b.push('fort1', 'dwell2', 'hall2');
  if (fort >= 2) b.push('fort2', 'guild1', 'market', 'hall3');
  if (fort >= 3) b.push(...ALL_BUILDINGS);
  return {
    id: id(), kind: 'town', name: FACTIONS[faction].townNames[fort], faction, owner, buildings: [...new Set(b)], builtToday: false,
    garrison: Array(ARMY_SLOTS).fill(null), available: {}, guildSpells: [], tavernOffers: [], startSite: false, x, y,
  };
}

interface Placed { obj: WorldObject; color: PlayerColor | null }
interface HeroPlaced { hero: HeroPublic; color: PlayerColor; moving: boolean }

function hero(faction: FactionId, kind: 0 | 1, x: number, y: number, facing: 1 | -1, portrait: number): HeroPublic {
  return {
    id: `h${portrait}`, owner: 'p', name: 'Hero', faction, heroClass: FACTIONS[faction].heroClasses[kind], portrait, x, y, level: 3,
    army: Array(ARMY_SLOTS).fill(null), inBattle: null, facing,
  };
}

// ----- rendering helpers ----------------------------------------------------------------------------------
function section(title: string, w: number, h: number): CanvasRenderingContext2D {
  const div = document.createElement('div');
  div.className = 'section';
  div.innerHTML = `<h2>${title}</h2>`;
  const c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  c.id = `cv-${title.split(' ')[0].toLowerCase()}`;
  div.appendChild(c);
  root.appendChild(div);
  // timing sections end every sample with a 1-px getImageData (to include deferred raster work)
  return c.getContext('2d', { willReadFrequently: true })!;
}

function drawWorld(ctx: CanvasRenderingContext2D, tr: TerrainRenderer, objs: Placed[], heroes: HeroPlaced[], t: number, bakeLog: number[] | null): void {
  const m = tr.map;
  ctx.fillStyle = '#000';
  ctx.fillRect(0, 0, ctx.canvas.width, ctx.canvas.height);
  const ncx = Math.ceil(m.width / CHUNK_TILES), ncy = Math.ceil(m.height / CHUNK_TILES);
  for (let cy = 0; cy < ncy; cy++) {
    for (let cx = 0; cx < ncx; cx++) {
      const ch = tr.getChunk(cx, cy);
      if (bakeLog) bakeLog.push(tr.lastBakeMs);
      ctx.drawImage(ch.canvas, cx * CHUNK_TILES * T + ch.ox, cy * CHUNK_TILES * T + ch.oy);
    }
  }
  tr.drawAnimated(ctx, 0, 0, m.width - 1, m.height - 1, t);
  const items: { y: number; x: number; draw: () => void }[] = [];
  for (const p of objs) items.push({ y: p.obj.y, x: p.obj.x, draw: () => drawMapObject(ctx, p.obj, p.obj.x * T, p.obj.y * T, T, t, p.color) });
  for (const h of heroes) items.push({ y: h.hero.y, x: h.hero.x, draw: () => drawHeroOnMap(ctx, h.hero, h.hero.x * T, h.hero.y * T, T, h.color, t, h.moving) });
  items.sort((a, b) => a.y - b.y || a.x - b.x);
  for (const it of items) it.draw();
}

function worldSection(): void {
  const m = buildWorld();
  const ctx = section('Terrain world (48x32)', m.width * T, m.height * T);
  const tr = new TerrainRenderer(m, 12345, T);
  const objs: Placed[] = [
    { obj: town('dominion', 2, 11, 9, 'p1'), color: playerColor(1) },
    { obj: town('covenant', 3, 34, 21, 'p2'), color: playerColor(0) },
    { obj: town('sylvan', 1, 27, 11, 'p3'), color: playerColor(2) },
    { obj: { id: id(), kind: 'mine', resource: 'gold', owner: 'p1', x: 17, y: 11 }, color: playerColor(1) },
    { obj: { id: id(), kind: 'mine', resource: 'aether', owner: null, x: 45, y: 13 }, color: null },
    { obj: { id: id(), kind: 'mine', resource: 'ore', owner: null, x: 22, y: 9 }, color: null },
    { obj: { id: id(), kind: 'resource', resource: 'gold', amount: 500, x: 15, y: 18 }, color: null },
    { obj: { id: id(), kind: 'resource', resource: 'wood', amount: 5, x: 4, y: 9 }, color: null },
    { obj: { id: id(), kind: 'chest', gold: 1000, xp: 500, x: 25, y: 23 }, color: null },
    { obj: { id: id(), kind: 'artifact', artifact: 'sunforged_saber', x: 40, y: 10 }, color: null },
    { obj: { id: id(), kind: 'monster', creature: 'dire_wolf', count: 12, x: 18, y: 21 }, color: null },
    { obj: { id: id(), kind: 'monster', creature: 'frost_giant', count: 2, x: 37, y: 13 }, color: null },
    { obj: { id: id(), kind: 'shrine', spell: 'firebolt', x: 4, y: 12 }, color: null },
    { obj: { id: id(), kind: 'well', visitedToday: [], x: 28, y: 6 }, color: null },
    { obj: { id: id(), kind: 'portal', target: 'x', x: 9, y: 28 }, color: null },
    { obj: { id: id(), kind: 'statue', stat: 'attack', visitedBy: [], x: 44, y: 21 }, color: null },
    { obj: { id: id(), kind: 'dwelling', creature: 'cave_troll', available: 3, owner: null, x: 26, y: 27 }, color: null },
  ];
  const heroes: HeroPlaced[] = [
    { hero: hero('dominion', 0, 5, 7, 1, 11), color: playerColor(1), moving: false },
    { hero: hero('covenant', 1, 33, 22, -1, 12), color: playerColor(0), moving: true },
    { hero: hero('sylvan', 0, 20, 21, 1, 13), color: playerColor(2), moving: false },
  ];
  const bakes: number[] = [];
  const t0 = performance.now();
  drawWorld(ctx, tr, objs, heroes, tParam, bakes);
  stats.push(`world: ${bakes.length} chunks baked, avg ${(bakes.reduce((a, b) => a + b, 0) / bakes.length).toFixed(1)} ms, max ${Math.max(...bakes).toFixed(1)} ms (first includes table setup); total ${(performance.now() - t0).toFixed(0)} ms`);
  // re-bake timing without one-time setup
  const tr2 = new TerrainRenderer(m, 999, T);
  const times: number[] = [];
  const bd = { ground: 0, roads: 0, decor: 0, mountains: 0, sprites: 0 };
  for (let cy = 0; cy < 2; cy++) for (let cx = 0; cx < 3; cx++) {
    tr2.getChunk(cx, cy);
    times.push(tr2.lastBakeMs);
    for (const k of Object.keys(bd) as (keyof typeof bd)[]) bd[k] += tr2.lastBakeBreakdown[k] / 6;
  }
  stats.push(`re-bake (warm tables): avg ${(times.reduce((a, b) => a + b, 0) / times.length).toFixed(1)} ms, max ${Math.max(...times).toFixed(1)} ms ` +
    `[ground ${bd.ground.toFixed(1)}, roads ${bd.roads.toFixed(1)}, decor ${bd.decor.toFixed(1)}, mountains ${bd.mountains.toFixed(1)}, sprites ${bd.sprites.toFixed(1)}]`);
  // per-frame cost of animated overlay + objects + heroes (chunks cached)
  const f0 = performance.now();
  const N = 30;
  for (let i = 0; i < N; i++) drawWorld(ctx, tr, objs, heroes, tParam + i / 60, null);
  stats.push(`full frame (6 chunks + water anim + ${objs.length} objects + ${heroes.length} heroes): ${((performance.now() - f0) / N).toFixed(2)} ms`);
  {
    // component breakdown of a frame
    // each sample ends with a 1-px readback so deferred rasterization is included in the timing
    const part = (fn: (i: number) => void): string => {
      ctx.getImageData(0, 0, 1, 1);
      const s0 = performance.now();
      for (let i = 0; i < N; i++) {
        fn(i);
        ctx.getImageData(0, 0, 1, 1);
      }
      return ((performance.now() - s0) / N).toFixed(2);
    };
    const ncx = Math.ceil(m.width / CHUNK_TILES), ncy = Math.ceil(m.height / CHUNK_TILES);
    const blit = part(() => {
      for (let cy = 0; cy < ncy; cy++) for (let cx = 0; cx < ncx; cx++) {
        const ch = tr.getChunk(cx, cy);
        ctx.drawImage(ch.canvas, cx * CHUNK_TILES * T + ch.ox, cy * CHUNK_TILES * T + ch.oy);
      }
    });
    const water = part((i) => tr.drawAnimated(ctx, 0, 0, m.width - 1, m.height - 1, tParam + i / 60));
    const waterView = part((i) => tr.drawAnimated(ctx, 4, 4, 30, 19, tParam + i / 60));
    const ob = part((i) => { for (const p of objs) drawMapObject(ctx, p.obj, p.obj.x * T, p.obj.y * T, T, tParam + i / 60, p.color); });
    const he = part((i) => { for (const h of heroes) drawHeroOnMap(ctx, h.hero, h.hero.x * T, h.hero.y * T, T, h.color, tParam + i / 60, h.moving); });
    const per = objs.map((p) => ({ k: `${p.obj.kind}${'creature' in p.obj ? ':' + p.obj.creature : ''}`, ms: Number(part((i) => drawMapObject(ctx, p.obj, p.obj.x * T, p.obj.y * T, T, tParam + i / 60, p.color))) }));
    per.sort((a, b) => b.ms - a.ms);
    stats.push(`slowest objects: ${per.slice(0, 6).map((q) => `${q.k} ${q.ms.toFixed(2)}`).join(', ')}`);
    stats.push(`frame parts: chunk blits ${blit} ms (${m.width * T}x${m.height * T} px), animated overlay ${water} ms (whole map) / ${waterView} ms (27x16 tile view), objects ${ob} ms, heroes ${he} ms`);
  }
  drawWorld(ctx, tr, objs, heroes, tParam, null);
  if (anim) {
    let frames = 0;
    let last = performance.now();
    const loop = (now: number) => {
      drawWorld(ctx, tr, objs, heroes, now / 1000, null);
      frames++;
      if (now - last > 1000) {
        statsEl.textContent = stats.join('\n') + `\nlive fps: ${(frames * 1000 / (now - last)).toFixed(1)}`;
        frames = 0;
        last = now;
      }
      requestAnimationFrame(loop);
    };
    requestAnimationFrame(loop);
  }
}

function objectsSection(): void {
  const m = newMap(34, 26, TER.grass);
  blob(m, 'terrain', 28, 20, 6, 5, TER.dirt);
  road(m, [[0, 4], [33, 4]]);
  road(m, [[0, 9], [33, 9]]);
  road(m, [[0, 14], [33, 14]]);
  const ctx = section('Objects gallery', m.width * T, m.height * T);
  const tr = new TerrainRenderer(m, 777, T);
  const objs: Placed[] = [];
  const factions: FactionId[] = ['dominion', 'sylvan', 'covenant'];
  factions.forEach((f, row) => {
    for (let fort = 0; fort < 4; fort++) {
      const owned = fort !== 1 || row !== 1;
      const color = owned ? playerColor(row * 4 + fort) : null;
      objs.push({ obj: town(f, fort, 2 + fort * 5, 4 + row * 5, owned ? 'p' : null), color });
    }
  });
  // neutral towns at fort 2 for each faction
  factions.forEach((f, i) => objs.push({ obj: town(f, 2, 22 + i * 4, 4, null), color: null }));
  // mines (2x2) in a row
  RESOURCE_IDS.forEach((res: ResourceId, i) => {
    objs.push({ obj: { id: id(), kind: 'mine', resource: res, owner: i % 2 ? 'p' : null, x: 23 + (i % 3) * 3, y: 8 + Math.floor(i / 3) * 3 }, color: i % 2 ? playerColor(i) : null });
  });
  // resource piles, chest, artifacts
  RESOURCE_IDS.forEach((res, i) => objs.push({ obj: { id: id(), kind: 'resource', resource: res, amount: 5, x: 1 + i * 2, y: 17 }, color: null }));
  objs.push({ obj: { id: id(), kind: 'chest', gold: 1000, xp: 500, x: 11, y: 17 }, color: null });
  ARTIFACT_LIST.slice(0, 9).forEach((a, i) => objs.push({ obj: { id: id(), kind: 'artifact', artifact: a.id, x: 13 + i * 2, y: 17 }, color: null }));
  // shrines, statues, well, portal
  const spells: SpellId[] = ['firebolt', 'frost_lance', 'mending', 'storm_chain', 'enfeeble'];
  spells.forEach((s, i) => objs.push({ obj: { id: id(), kind: 'shrine', spell: s, x: 1 + i * 2, y: 20 }, color: null }));
  const statsList: PrimaryStat[] = ['attack', 'defense', 'power', 'knowledge'];
  statsList.forEach((s, i) => objs.push({ obj: { id: id(), kind: 'statue', stat: s, visitedBy: [], x: 11 + i * 2, y: 20 }, color: null }));
  objs.push({ obj: { id: id(), kind: 'well', visitedToday: [], x: 19, y: 20 }, color: null });
  objs.push({ obj: { id: id(), kind: 'portal', target: 'x', x: 21, y: 20 }, color: null });
  // monsters
  const monsters = ['brigand', 'dire_wolf', 'cave_troll', 'frost_giant', 'militia', 'verdant_wyrm', 'ashwing', 'wisp', 'oakheart'];
  monsters.forEach((c, i) => objs.push({ obj: { id: id(), kind: 'monster', creature: c, count: 10, x: 1 + i * 2, y: 23 }, color: null }));
  // dwellings (2x2)
  const dwell = ['brigand', 'dire_wolf', 'cave_troll', 'militia', 'thornling', 'wisp', 'gravehound', 'colossus'];
  dwell.forEach((c, i) => objs.push({ obj: { id: id(), kind: 'dwelling', creature: c, available: 4, owner: i % 3 === 0 ? 'p' : null, x: 20 + (i % 4) * 3 + 1, y: 15 + Math.floor(i / 4) * 3 + 4 }, color: i % 3 === 0 ? playerColor(i) : null }));
  drawWorld(ctx, tr, objs, [], tParam, null);
  {
    // per-frame cost of drawing every gallery object (animated overlays included), rasterization flushed
    const N = 20;
    ctx.getImageData(0, 0, 1, 1);
    const s0 = performance.now();
    for (let i = 0; i < N; i++) {
      for (const p of objs) drawMapObject(ctx, p.obj, p.obj.x * T, p.obj.y * T, T, tParam + i / 60, p.color);
      ctx.getImageData(0, 0, 1, 1);
    }
    stats.push(`objects gallery: ${objs.length} objects per frame ${((performance.now() - s0) / N).toFixed(2)} ms`);
    const per = objs.map((p) => {
      ctx.getImageData(0, 0, 1, 1);
      const q0 = performance.now();
      for (let i = 0; i < N; i++) {
        drawMapObject(ctx, p.obj, p.obj.x * T, p.obj.y * T, T, tParam + i / 60, p.color);
        ctx.getImageData(0, 0, 1, 1);
      }
      const o = p.obj as { kind: string; creature?: string; resource?: string; faction?: string };
      return { k: `${o.kind}:${o.creature ?? o.resource ?? o.faction ?? ''}`, ms: (performance.now() - q0) / N };
    });
    per.sort((a, b) => b.ms - a.ms);
    stats.push(`heaviest: ${per.slice(0, 8).map((q) => `${q.k} ${q.ms.toFixed(2)}`).join(', ')}; lightest: ${per.slice(-3).map((q) => `${q.k} ${q.ms.toFixed(2)}`).join(', ')}`);
    drawWorld(ctx, tr, objs, [], tParam, null);
  }
  void CREATURE_LIST;
}

function heroesSection(): void {
  const m = newMap(24, 4, TER.grass);
  road(m, [[0, 2], [23, 2]]);
  const ctx = section('Heroes on the map', m.width * T, m.height * T);
  const tr = new TerrainRenderer(m, 4242, T);
  const heroes: HeroPlaced[] = [];
  const factions: FactionId[] = ['dominion', 'sylvan', 'covenant'];
  let i = 0;
  for (const f of factions) {
    for (const kind of [0, 1] as const) {
      for (const facing of [1, -1] as const) {
        heroes.push({ hero: hero(f, kind, 1 + i * 2 - (i > 5 ? 0 : 0), 1 + (i % 2), facing, 100 + i), color: playerColor(i), moving: i % 3 === 0 });
        i++;
      }
    }
  }
  drawWorld(ctx, tr, [], heroes, tParam, null);
}

function portraitsSection(): void {
  const cols = 12;
  const classes = Object.values(HERO_CLASSES);
  const n = 24;
  const ctx = section('Portraits (96 px and 48 px)', cols * 104 + 8, Math.ceil(n / cols) * 104 + 8 + Math.ceil(n / cols) * 56 + 8);
  ctx.fillStyle = '#2b1d12';
  ctx.fillRect(0, 0, ctx.canvas.width, ctx.canvas.height);
  for (let i = 0; i < n; i++) {
    const cls = classes[i % classes.length];
    const h = { portrait: i * 7 + 3, faction: cls.faction, heroClass: cls.id };
    ctx.drawImage(heroPortrait(h, 96), 8 + (i % cols) * 104, 8 + Math.floor(i / cols) * 104);
    ctx.drawImage(heroPortrait(h, 48), 8 + (i % cols) * 104, 8 + Math.ceil(n / cols) * 104 + Math.floor(i / cols) * 56);
  }
}


// ----- bake benchmark (?only=bench): chunk bakes of the harness world and the synthetic world ----------
/* eslint-disable @typescript-eslint/no-explicit-any */
async function benchSection(): Promise<void> {
  const { generateWorld } = await import('../../shared/worldgen');
  const { decodeMap } = await import('../../shared/grid');
  const world = decodeMap(generateWorld({ seed: Number(params.get('seed') ?? 1234), size: Number(params.get('size') ?? 64) }).map);
  const maps: [string, DecodedMap][] = [['harness64', world], ['synthetic', buildWorld()]];
  const tiles = (params.get('tiles') ?? '48,72').split(',').map(Number);
  const reps = Number(params.get('reps') ?? 2);
  const fc = document.createElement('canvas');
  fc.width = fc.height = 1;
  const fctx = fc.getContext('2d', { willReadFrequently: true })!;
  // drawing the chunk into a 1x1 canvas and reading it back forces its deferred raster work
  const flush = (c: HTMLCanvasElement) => { fctx.drawImage(c, 0, 0, 1, 1); fctx.getImageData(0, 0, 1, 1); };
  type R = { getChunk(cx: number, cy: number): { canvas: HTMLCanvasElement }; invalidate(): void; lastBakeBreakdown: Record<string, number> };
  const make = (_kind: string, m: DecodedMap, seed: number, T: number): R => new TerrainRenderer(m, seed, T) as unknown as R;
  const kinds = ['new'];
  const fmt = (a: number[]) => {
    const s = a.slice().sort((x, y) => x - y);
    return `avg ${(a.reduce((x, y) => x + y, 0) / a.length).toFixed(1)} p50 ${s[s.length >> 1].toFixed(1)} max ${s[s.length - 1].toFixed(1)}`;
  };
  let seed = 5000;
  for (const T of tiles) {
    // warm the shared tables / sprite caches of this tile size first
    for (const kind of kinds) for (const [, m] of maps) { const tr = make(kind, m, 1, T); for (let i = 0; i < 4; i++) flush(tr.getChunk(i % 2, i >> 1).canvas); }
    for (const [name, m] of maps) {
      const ncx = Math.ceil(m.width / CHUNK_TILES), ncy = Math.ceil(m.height / CHUNK_TILES);
      const res: Record<string, { cold: number[]; warm: number[]; bd: Record<string, number> }> = {};
      for (let rep = 0; rep < reps; rep++) {
        seed++;
        for (const kind of kinds) {
          const r = (res[kind] ??= { cold: [], warm: [], bd: { ground: 0, roads: 0, decor: 0, mountains: 0, sprites: 0 } });
          const tr = make(kind, m, seed, T);
          for (const pass of ['cold', 'warm'] as const) {
            if (pass === 'warm') tr.invalidate();
            for (let cy = 0; cy < ncy; cy++) for (let cx = 0; cx < ncx; cx++) {
              const t0 = performance.now();
              flush(tr.getChunk(cx, cy).canvas);
              r[pass].push(performance.now() - t0);
              if (pass === 'warm') for (const k of Object.keys(r.bd)) r.bd[k] += tr.lastBakeBreakdown[k] / (ncx * ncy * reps);
            }
          }
        }
      }
      for (const kind of kinds) {
        const r = res[kind];
        stats.push(`${name} T=${T} ${kind}: cold ${fmt(r.cold)} | re-bake ${fmt(r.warm)} [${Object.entries(r.bd).map(([k, v]) => `${k} ${v.toFixed(1)}`).join(', ')}]`);
      }
    }
  }
}

/** Ground-painting micro benchmark (?only=gbench): min over runs of paintGround per chunk (robust to noise). */
async function groundBenchSection(): Promise<void> {
  const { generateWorld } = await import('../../shared/worldgen');
  const { decodeMap } = await import('../../shared/grid');
  const world = decodeMap(generateWorld({ seed: Number(params.get('seed') ?? 1234), size: Number(params.get('size') ?? 64) }).map);
  const T = Number(params.get('tile') ?? 48);
  const runs = Number(params.get('runs') ?? 5);
  for (const [name, m] of [['harness64', world], ['synthetic', buildWorld()]] as [string, DecodedMap][]) {
    const tr = new TerrainRenderer(m, 1, T) as any;
    const ncx = Math.ceil(m.width / CHUNK_TILES), ncy = Math.ceil(m.height / CHUNK_TILES);
    const c = document.createElement('canvas');
    c.width = CHUNK_TILES * T + 4; c.height = CHUNK_TILES * T + 200;
    const ctx = c.getContext('2d')!;
    const best: number[] = [];
    const pieces: Record<string, number[]> = {};
    for (let cy = 0; cy < ncy; cy++) for (let cx = 0; cx < ncx; cx++) {
      const tx0 = cx * CHUNK_TILES, ty0 = cy * CHUNK_TILES;
      const vw = Math.min(CHUNK_TILES, m.width - tx0) * T, vh = Math.min(CHUNK_TILES, m.height - ty0) * T;
      const xa = tx0 > 0 ? -2 : 0, xb = vw + (tx0 + CHUNK_TILES < m.width ? 2 : 0);
      const mb = ty0 + CHUNK_TILES < m.height ? 2 : 0; // bottom margin rows, as in TerrainRenderer.bake()
      let b = 1e9;
      for (let r = 0; r < runs; r++) {
        const t0 = performance.now();
        tr.paintGround(ctx, tx0, ty0, xa, xb, vw, vh, mb);
        b = Math.min(b, performance.now() - t0);
      }
      best.push(b);
      let bm = 1e9;
      for (let r = 0; r < runs; r++) {
        const t0 = performance.now();
        tr.mountains.renderChunk(tx0, ty0, vw / T, vh / T, T, tr.top, 2);
        bm = Math.min(bm, performance.now() - t0);
      }
      (pieces.mountains ??= []).push(bm);
    }
    const avg = (a: number[]) => (a.reduce((x, y) => x + y, 0) / a.length).toFixed(2);
    // cold mountains: a fresh field (new seed) per run, all chunks; min over runs of the per-chunk average
    let cold = 1e9;
    for (let r = 0; r < runs; r++) {
      const fresh = new TerrainRenderer(m, 1000 + r + (name === 'synthetic' ? 500 : 0), T) as any;
      const t0 = performance.now();
      for (let cy = 0; cy < ncy; cy++) for (let cx = 0; cx < ncx; cx++) {
        const tx0 = cx * CHUNK_TILES, ty0 = cy * CHUNK_TILES;
        fresh.mountains.renderChunk(tx0, ty0, Math.min(CHUNK_TILES, m.width - tx0), Math.min(CHUNK_TILES, m.height - ty0), T, fresh.top, 2);
      }
      cold = Math.min(cold, (performance.now() - t0) / (ncx * ncy));
    }
    stats.push(`${name} T=${T} cold mountains (fresh field, per chunk) min-of-${runs}: ${cold.toFixed(2)}`);
    stats.push(`${name} T=${T} ground min-of-${runs}: avg ${avg(best)} max ${Math.max(...best).toFixed(2)} | mountains avg ${avg(pieces.mountains)} max ${Math.max(...pieces.mountains).toFixed(2)}`);
  }
}

(window as unknown as { __buildWorld: () => DecodedMap }).__buildWorld = buildWorld;

async function run(): Promise<void> {
  const t0 = performance.now();
  if (only === 'bench') await benchSection();
  if (only === 'gbench') await groundBenchSection();
  if (!only || only === 'terrain') worldSection();
  if (!only || only === 'objects') objectsSection();
  if (!only || only === 'heroes') heroesSection();
  if (!only || only === 'portraits') portraitsSection();
  stats.push(`total ${(performance.now() - t0).toFixed(0)} ms`);
  statsEl.textContent = stats.join('\n');
  console.log(stats.join('\n'));
  (window as unknown as { __previewDone: boolean }).__previewDone = true;
}

run().catch((e) => {
  statsEl.textContent = 'ERROR: ' + (e instanceof Error ? e.stack : String(e));
  console.error(e);
  (window as unknown as { __previewDone: boolean }).__previewDone = true;
});
