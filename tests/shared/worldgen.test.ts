// World generation (SPEC 3.4): determinism, structural validity (validateWorld), start sites and
// neutral towns, connectivity, unguarded start gates, monster strength by zone, object catalogue
// coverage, map name and generation time.
import { describe, expect, it } from 'vitest';
import { creatureValue, getCreature } from '../../shared/data/creatures';
import { FACTIONS } from '../../shared/data/factions';
import { NEUTRAL_TOWN_BUILDINGS } from '../../shared/data/buildings';
import { SPELL_LIST, SPELLS } from '../../shared/data/spells';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { decodeMap } from '../../shared/grid';
import { buildNavGrid, findPath } from '../../shared/pathfinding';
import type { Point } from '../../shared/pathfinding';
import { weeklyGrowth } from '../../shared/rules';
import type { MonsterObj, TownObj, WorldObject } from '../../shared/types';
import { TERRAIN_IDS } from '../../shared/types';
import { generateWorld, generateWorldWithDebug, startSiteCount, validateWorld } from '../../shared/worldgen';
import type { GeneratedWorld, WorldGenDebug } from '../../shared/worldgen';

const cache = new Map<string, { world: GeneratedWorld; debug: WorldGenDebug }>();
function gen(seed: number, size: number): { world: GeneratedWorld; debug: WorldGenDebug } {
  const key = `${seed}/${size}`;
  let r = cache.get(key);
  if (!r) {
    r = generateWorldWithDebug({ seed, size });
    cache.set(key, r);
  }
  return r;
}

const SAMPLES: [number, number][] = [[101, 64], [202, 64], [303, 64], [7, 96], [8, 96], [9, 96], [55, 144], [56, 144]];
const WATER = String(TERRAIN_IDS.indexOf('water'));

function towns(world: GeneratedWorld): TownObj[] {
  return world.objects.filter((o): o is TownObj => o.kind === 'town');
}

function startTowns(world: GeneratedWorld): TownObj[] {
  return world.startTownIds.map((id) => world.objects.find((o) => o.id === id) as TownObj);
}

function monsterValue(m: MonsterObj): number {
  return creatureValue(getCreature(m.creature)) * m.count;
}

describe('generateWorld', () => {
  it('generates a 96x96 world in < 2 s', () => {
    const t0 = performance.now();
    const world = generateWorld({ seed: 987654, size: 96 });
    const ms = performance.now() - t0;
    expect(world.map.width).toBe(96);
    expect(ms).toBeLessThan(2000);
  });

  it('is deterministic for a seed', () => {
    const a = generateWorld({ seed: 4711, size: 96 });
    const b = generateWorld({ seed: 4711, size: 96 });
    expect(JSON.stringify(b)).toBe(JSON.stringify(a));
    const c = generateWorld({ seed: 4712, size: 96 });
    expect(c.map.terrain).not.toBe(a.map.terrain);
  });

  it('clamps the size and honours a given name', () => {
    expect(generateWorld({ seed: 1, size: 10 }).map.width).toBe(64);
    const big = generateWorld({ seed: 1, size: 500, name: 'The Test Reaches' });
    expect([big.map.width, big.map.height]).toEqual([192, 192]);
    expect(big.map.name).toBe('The Test Reaches');
    expect(big.map.seed).toBe(1);
  });

  it.each(SAMPLES)('produces a valid world (seed %i, size %i)', (seed, size) => {
    const { world, debug } = gen(seed, size);
    expect(validateWorld(world)).toEqual([]);
    expect(debug.leaks).toBe(0);
    expect(world.map.width).toBe(size);
    expect(world.map.terrain).toHaveLength(size * size);
    expect(world.map.name).toMatch(/^The [A-Z][a-z]+( of)? [A-Z]/);
  });

  it.each(SAMPLES)('places the start sites (seed %i, size %i)', (seed, size) => {
    const { world } = gen(seed, size);
    expect(world.startTownIds).toHaveLength(startSiteCount(size));
    expect(new Set(world.startTownIds).size).toBe(world.startTownIds.length);
    for (const t of startTowns(world)) {
      expect(t.kind).toBe('town');
      expect(t.startSite).toBe(true);
      expect(t.owner).toBeNull();
      expect(t.buildings).toEqual(NEUTRAL_TOWN_BUILDINGS);
      expect(t.garrison.every((s) => s === null)).toBe(true);
      expect(t.guildSpells).toHaveLength(6);
      expect(t.tavernOffers).toHaveLength(2);
      expect(t.name.length).toBeGreaterThan(2);
    }
    const names = towns(world).map((t) => t.name);
    expect(new Set(names).size).toBe(names.length);
    // Only start sites are flagged as such.
    expect(towns(world).filter((t) => t.startSite).map((t) => t.id).sort()).toEqual([...world.startTownIds].sort());
  });

  it('scales the number of start sites with the map area', () => {
    expect(startSiteCount(64)).toBe(6);
    expect(startSiteCount(96)).toBe(12);
    expect(startSiteCount(144)).toBe(27);
    expect(startSiteCount(192)).toBe(48);
  });

  it.each(SAMPLES)('places garrisoned neutral towns (seed %i, size %i)', (seed, size) => {
    const { world } = gen(seed, size);
    const neutral = towns(world).filter((t) => !t.startSite);
    expect(neutral.length).toBeGreaterThanOrEqual(2);
    for (const t of neutral) {
      expect(t.owner).toBeNull();
      expect(t.buildings).toEqual(NEUTRAL_TOWN_BUILDINGS);
      const stacks = t.garrison.filter((s) => s !== null);
      expect(stacks.length).toBeGreaterThan(0);
      for (const s of stacks) {
        const c = getCreature(s.creature);
        expect(c.faction).toBe(t.faction);
        expect(c.tier).toBeLessThanOrEqual(4);
      }
      const value = stacks.reduce((v, s) => v + creatureValue(getCreature(s.creature)) * s.count, 0);
      expect(value).toBeGreaterThan(4000);
      expect(value).toBeLessThan(15000);
      for (let tier = 1; tier <= 3; tier++) {
        expect(t.available[FACTIONS[t.faction].creatures[tier - 1]]).toBe(weeklyGrowth(t, tier));
      }
    }
  });

  it.each(SAMPLES)('assigns sequential object ids (seed %i, size %i)', (seed, size) => {
    const { world } = gen(seed, size);
    world.objects.forEach((o, i) => expect(o.id).toBe(`o${i + 1}`));
  });

  it.each(SAMPLES)('keeps start gates and their surroundings unguarded (seed %i, size %i)', (seed, size) => {
    const { world } = gen(seed, size);
    const nav = buildNavGrid(decodeMap(world.map), world.objects, [], { selfHeroId: null, pathfindingPct: 0 });
    for (const t of startTowns(world)) {
      for (let dy = -3; dy <= 3; dy++) {
        for (let dx = -3; dx <= 3; dx++) {
          const x = t.x + dx;
          const y = t.y + dy;
          expect(nav.guarded[y * world.map.width + x]).toBe(0);
          expect(nav.monster[y * world.map.width + x]).toBe(0);
        }
      }
      // The tile below the gate is free and walkable, and the gate sits on a road.
      expect(nav.blocked[(t.y + 1) * world.map.width + t.x]).toBe(0);
      expect(nav.occupied[(t.y + 1) * world.map.width + t.x]).toBe(0);
      expect(world.map.roads[t.y * world.map.width + t.x]).toBe('1');
    }
  });

  it.each(SAMPLES)('connects every start town to all others when monsters are beaten (seed %i, size %i)', (seed, size) => {
    const { world } = gen(seed, size);
    const nav = buildNavGrid(decodeMap(world.map), world.objects.filter((o) => o.kind !== 'monster'), [], { selfHeroId: null, pathfindingPct: 0 });
    const starts = startTowns(world);
    for (const t of starts.slice(1)) {
      expect(findPath(nav, { x: starts[0].x, y: starts[0].y }, { x: t.x, y: t.y })).not.toBeNull();
    }
  });

  it.each(SAMPLES)('gives every start town a nearby wood and ore mine (seed %i, size %i)', (seed, size) => {
    const { world } = gen(seed, size);
    const nav = buildNavGrid(decodeMap(world.map), world.objects.filter((o) => o.kind !== 'monster'), [], { selfHeroId: null, pathfindingPct: 0 });
    for (const t of startTowns(world)) {
      for (const resource of ['wood', 'ore'] as const) {
        let best = Infinity;
        for (const m of world.objects) {
          if (m.kind !== 'mine' || m.resource !== resource || Math.max(Math.abs(m.x - t.x), Math.abs(m.y - t.y)) > 18) continue;
          const p = findPath(nav, { x: t.x, y: t.y }, { x: m.x, y: m.y }) as Point[] | null;
          if (p) best = Math.min(best, p.length);
        }
        expect(best).toBeLessThanOrEqual(18);
      }
    }
  });

  it.each(SAMPLES)('scales monster strength from the start zones to the center (seed %i, size %i)', (seed, size) => {
    const { world, debug } = gen(seed, size);
    const roleOf = new Map(debug.zones.map((z) => [z.id, z.role]));
    const passTiles = new Set(debug.passes.map((p) => p.y * size + p.x));
    const monsters = world.objects.filter((o): o is MonsterObj => o.kind === 'monster');
    for (const m of monsters) {
      expect(m.count).toBeGreaterThanOrEqual(4);
      expect(m.count).toBeLessThanOrEqual(60);
    }
    const inner = monsters.filter((m) => !passTiles.has(m.y * size + m.x));
    const startValues = inner.filter((m) => roleOf.get(debug.zoneOf[m.y * size + m.x]) === 'start').map(monsterValue);
    const centerValues = inner.filter((m) => roleOf.get(debug.zoneOf[m.y * size + m.x]) === 'center').map(monsterValue);
    expect(startValues.length).toBeGreaterThan(0);
    expect(centerValues.length).toBeGreaterThan(0);
    // Start zones: weak (1500-3000). Center: very strong (40000-80000), a few objects only strong.
    expect(Math.max(...startValues)).toBeLessThanOrEqual(3400);
    expect(Math.min(...centerValues)).toBeGreaterThanOrEqual(14000);
    expect(centerValues.reduce((a, b) => a + b, 0) / centerValues.length).toBeGreaterThanOrEqual(30000);
    // Every pass is guarded by a monster on its guard tile.
    for (const p of debug.passes) {
      expect(monsters.some((m) => m.x === p.x && m.y === p.y)).toBe(true);
    }
  });

  it.each(SAMPLES)('places the full object catalogue (seed %i, size %i)', (seed, size) => {
    const { world, debug } = gen(seed, size);
    const kinds = new Set(world.objects.map((o) => o.kind));
    for (const k of ['town', 'mine', 'resource', 'chest', 'artifact', 'monster', 'dwelling', 'shrine', 'statue', 'well', 'portal']) {
      expect(kinds.has(k as WorldObject['kind'])).toBe(true);
    }
    const mines = new Set(world.objects.flatMap((o) => (o.kind === 'mine' ? [o.resource] : [])));
    expect(mines.size).toBe(5);
    const spells = new Set(world.objects.flatMap((o) => (o.kind === 'shrine' ? [o.spell] : [])));
    for (const s of SPELL_LIST) expect(spells.has(s.id)).toBe(true);
    for (const o of world.objects) {
      if (o.kind === 'shrine') expect(SPELLS[o.spell]).toBeDefined();
      if (o.kind === 'dwelling') {
        expect(getCreature(o.creature).tier).toBeLessThanOrEqual(4);
        expect(o.owner).toBeNull();
      }
      if (o.kind === 'mine') expect(o.owner).toBeNull();
    }
    // Portals come in 1-3 mutually linked pairs.
    const portals = world.objects.filter((o) => o.kind === 'portal');
    expect(portals.length % 2).toBe(0);
    expect(portals.length / 2).toBeGreaterThanOrEqual(1);
    expect(portals.length / 2).toBeLessThanOrEqual(3);
    for (const p of portals) {
      if (p.kind !== 'portal') continue;
      const other = world.objects.find((o) => o.id === p.target);
      expect(other?.kind === 'portal' && other.target === p.id).toBe(true);
    }
    // Relics only in the center; artifact rarities follow the zone danger.
    const roleOf = new Map(debug.zones.map((z) => [z.id, z.role]));
    let relics = 0;
    for (const o of world.objects) {
      if (o.kind !== 'artifact') continue;
      const role = roleOf.get(debug.zoneOf[o.y * size + o.x]);
      if (ARTIFACTS[o.artifact].rarity === 'relic') {
        relics++;
        expect(role).toBe('center');
      }
      if (role === 'start') expect(ARTIFACTS[o.artifact].rarity).toBe('minor');
    }
    expect(relics).toBeGreaterThanOrEqual(1);
    // Some lakes and a road network.
    expect(world.map.terrain.split(WATER).length - 1).toBeGreaterThan(0);
    expect(world.map.roads.split('1').length - 1).toBeGreaterThan(size * 2);
  });
});

describe('validateWorld', () => {
  it('reports broken worlds', () => {
    const { world } = gen(7, 96);
    const clone = (): GeneratedWorld => JSON.parse(JSON.stringify(world)) as GeneratedWorld;
    const map = decodeMap(world.map);

    // An object moved onto an obstacle.
    const onRock = clone();
    const chest = onRock.objects.find((o) => o.kind === 'chest') as WorldObject;
    const blockedIdx = map.obstacles.findIndex((v, i) => v !== 0 && i % 96 > 2 && i % 96 < 93 && i > 96 * 2 && i < 96 * 93);
    chest.x = blockedIdx % 96;
    chest.y = Math.floor(blockedIdx / 96);
    expect(validateWorld(onRock).some((p) => p.includes('not walkable'))).toBe(true);

    // Two objects on the same tile.
    const overlap = clone();
    const [a, b] = overlap.objects.filter((o) => o.kind === 'resource');
    b.x = a.x;
    b.y = a.y;
    expect(validateWorld(overlap).some((p) => p.includes('overlaps'))).toBe(true);

    // A monster next to a start gate.
    const guarded = clone();
    const start = guarded.objects.find((o) => o.id === guarded.startTownIds[0]) as TownObj;
    const m = guarded.objects.find((o) => o.kind === 'monster') as MonsterObj;
    m.x = start.x;
    m.y = start.y + 2;
    expect(validateWorld(guarded).length).toBeGreaterThan(0);

    // Broken portal pairing.
    const portals = clone();
    const p = portals.objects.find((o) => o.kind === 'portal');
    if (p && p.kind === 'portal') p.target = p.id;
    expect(validateWorld(portals).some((s) => s.includes('not paired'))).toBe(true);

    // Wrong ids.
    const ids = clone();
    ids.objects[0].id = 'x1';
    expect(validateWorld(ids).some((s) => s.includes('expected o1'))).toBe(true);

    // A sealed-off object.
    const sealed = clone();
    const shrine = sealed.objects.find((o) => o.kind === 'shrine') as WorldObject;
    const obstacles = sealed.map.obstacles.split('');
    for (let dy = -1; dy <= 1; dy++) {
      for (let dx = -1; dx <= 1; dx++) {
        if (dx === 0 && dy === 0) continue;
        const i = (shrine.y + dy) * 96 + shrine.x + dx;
        if (!sealed.objects.some((o) => o.y * 96 + o.x === i)) obstacles[i] = '2';
      }
    }
    sealed.map.obstacles = obstacles.join('');
    expect(validateWorld(sealed).some((s) => s.includes('unreachable'))).toBe(true);
  });
});
