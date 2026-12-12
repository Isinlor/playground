// Pure adventure-map helpers (agent: client-adventure). No DOM access, so they run in unit tests.
//  - genre descriptors for monster counts,
//  - what a click on a tile would do (move / attack / pick up / enter / visit / meet / blocked),
//  - display names for terrain, objects and heroes (tooltips),
//  - path-step geometry for the footstep arrows.
import type { DecodedMap, HeroPublic, ObjKind, PrimaryStat, TownObj, WorldObject } from '../../../shared/types';
import { MINE_NAMES, RESOURCE_NAMES } from '../../../shared/constants';
import { ARTIFACTS } from '../../../shared/data/artifacts';
import { CREATURES } from '../../../shared/data/creatures';
import { FACTIONS, HERO_CLASSES } from '../../../shared/data/factions';
import { SPELLS } from '../../../shared/data/spells';

// ----- Monster count descriptors ----------------------------------------------------------------

/** Genre-style quantity words (upper bound inclusive). */
export const MONSTER_DESCRIPTORS: readonly { max: number; name: string; range: string }[] = [
  { max: 4, name: 'Few', range: '1-4' },
  { max: 9, name: 'Several', range: '5-9' },
  { max: 19, name: 'Pack', range: '10-19' },
  { max: 49, name: 'Lots', range: '20-49' },
  { max: 99, name: 'Horde', range: '50-99' },
  { max: 249, name: 'Throng', range: '100-249' },
  { max: 499, name: 'Swarm', range: '250-499' },
  { max: Infinity, name: 'Legion', range: '500+' },
];

/** Index into MONSTER_DESCRIPTORS for a creature count (counts below 1 count as 1). */
export function monsterDescriptorIndex(count: number): number {
  const n = Number.isFinite(count) ? Math.max(1, Math.floor(count)) : 1;
  for (let i = 0; i < MONSTER_DESCRIPTORS.length; i++) if (n <= MONSTER_DESCRIPTORS[i].max) return i;
  return MONSTER_DESCRIPTORS.length - 1;
}

/** "Few", "Several", "Pack", ... for a creature count. */
export function monsterDescriptor(count: number): string {
  return MONSTER_DESCRIPTORS[monsterDescriptorIndex(count)].name;
}

/** "A pack of Gravehounds" style title for a map monster. */
export function monsterTitle(creature: string, count: number): string {
  const def = CREATURES[creature];
  const plural = def ? def.plural : creature;
  const d = monsterDescriptor(count);
  return `${d} ${plural}`;
}

// ----- Click intent -----------------------------------------------------------------------------

export type MapAction = 'move' | 'attack' | 'pickup' | 'enter' | 'visit' | 'meet' | 'blocked';

/** World queries needed to classify a target tile (implemented by the store + nav grid). */
export interface ActionWorld {
  playerId: string | null;
  isAlly(playerId: string | null | undefined): boolean;
  heroAt(x: number, y: number): HeroPublic | undefined;
  visitObjectAt(x: number, y: number): WorldObject | undefined;
  /** True if the tile is in a monster's zone of control. */
  guarded(x: number, y: number): boolean;
}

/** True if an army slot list holds at least one creature. */
function hasCreatures(army: readonly ({ count: number } | null)[] | undefined): boolean {
  if (!army) return false;
  for (const s of army) if (s && s.count > 0) return true;
  return false;
}

/** What the server will do when hero `heroId` ends its walk on (x, y) (SPEC 2.3 stop rules). */
export function classifyTarget(w: ActionWorld, heroId: string, x: number, y: number): MapAction {
  const other = w.heroAt(x, y);
  if (other && other.id !== heroId) {
    if (other.owner === w.playerId) return 'meet';
    if (w.isAlly(other.owner)) return 'blocked';
    return 'attack';
  }
  const obj = w.visitObjectAt(x, y);
  if (obj) return objectAction(w, obj);
  if (w.guarded(x, y)) return 'attack';
  return 'move';
}

/** The interaction for entering an object's visit tile. */
export function objectAction(w: Pick<ActionWorld, 'playerId' | 'isAlly'>, obj: WorldObject): MapAction {
  switch (obj.kind) {
    case 'monster':
      return 'attack';
    case 'resource':
    case 'chest':
    case 'artifact':
      return 'pickup';
    case 'town':
      return townAction(w, obj);
    case 'portal':
      return 'enter';
    case 'mine':
    case 'dwelling':
    case 'shrine':
    case 'statue':
    case 'well':
      return 'visit';
  }
  return 'move';
}

function townAction(w: Pick<ActionWorld, 'playerId' | 'isAlly'>, town: TownObj): MapAction {
  if (town.owner === w.playerId && w.playerId !== null) return 'enter';
  if (town.owner !== null && w.isAlly(town.owner)) return 'blocked';
  if (town.owner === null && town.startSite) return 'blocked';
  return hasCreatures(town.garrison) ? 'attack' : 'enter';
}

// ----- Names ------------------------------------------------------------------------------------

export const TERRAIN_NAMES: readonly string[] = [
  'Grassland', 'Dirt Plains', 'Sand Dunes', 'Snowfield', 'Swamp', 'Rough Highlands', 'Lava Fields', 'Water',
];
export const OBSTACLE_NAMES: readonly string[] = ['', 'Forest', 'Mountains', 'Rocks'];

const STAT_NAMES: Record<PrimaryStat, string> = {
  attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge',
};

/** Terrain description of a tile: "Grassland", "Forest (Grassland)", "Road (Sand Dunes)". */
export function terrainLabel(map: DecodedMap, x: number, y: number): string {
  if (x < 0 || y < 0 || x >= map.width || y >= map.height) return 'The edge of the world';
  const i = y * map.width + x;
  const ter = TERRAIN_NAMES[map.terrain[i]] ?? 'Unknown lands';
  const ob = OBSTACLE_NAMES[map.obstacles[i]] ?? '';
  if (ob) return `${ob} (${ter})`;
  if (map.roads[i] === 1) return `Road (${ter})`;
  return ter;
}

const KIND_NAMES: Record<ObjKind, string> = {
  town: 'Town', mine: 'Mine', resource: 'Resource', chest: 'Treasure Chest', artifact: 'Artifact',
  monster: 'Monster', dwelling: 'Dwelling', shrine: 'Shrine', statue: 'Statue', well: 'Mystic Well',
  portal: 'Portal',
};

/** Display name of a map object (no owner info). */
export function objectName(obj: WorldObject): string {
  switch (obj.kind) {
    case 'town':
      return obj.name;
    case 'mine':
      return MINE_NAMES[obj.resource] ?? 'Mine';
    case 'resource':
      return RESOURCE_NAMES[obj.resource] ?? 'Resource';
    case 'chest':
      return 'Treasure Chest';
    case 'artifact':
      return ARTIFACTS[obj.artifact]?.name ?? 'Artifact';
    case 'monster':
      return monsterTitle(obj.creature, obj.count);
    case 'dwelling': {
      const c = CREATURES[obj.creature];
      return c ? `${c.name} Dwelling` : 'Dwelling';
    }
    case 'shrine': {
      const s = SPELLS[obj.spell];
      return s ? `Shrine of ${s.name}` : 'Shrine';
    }
    case 'statue':
      return `Statue of ${STAT_NAMES[obj.stat] ?? 'Valor'}`;
    case 'well':
      return 'Mystic Well';
    case 'portal':
      return 'Ancient Portal';
  }
  return KIND_NAMES[(obj as WorldObject).kind] ?? 'Object';
}

/** One-line hint describing the object (shown under the name in the tooltip). */
export function objectDetail(obj: WorldObject, ownerName: (id: string | null) => string | null, viewerHeroId: string | null): string {
  switch (obj.kind) {
    case 'town': {
      const f = FACTIONS[obj.faction]?.short ?? '';
      if (obj.owner) return `${f} town of ${ownerName(obj.owner) ?? 'a stranger'}`;
      return obj.startSite ? 'Unclaimed settlement (reserved for newcomers)' : `Neutral ${f} town`;
    }
    case 'mine':
    case 'dwelling':
      return obj.owner ? `Held by ${ownerName(obj.owner) ?? 'a stranger'}` : 'Unclaimed';
    case 'resource':
      return `${obj.amount} ${RESOURCE_NAMES[obj.resource] ?? ''}`.trim();
    case 'chest':
      return 'Gold or experience';
    case 'artifact': {
      const a = ARTIFACTS[obj.artifact];
      return a ? a.description : '';
    }
    case 'monster': {
      const d = MONSTER_DESCRIPTORS[monsterDescriptorIndex(obj.count)];
      return `${d.range} creatures`;
    }
    case 'shrine': {
      const s = SPELLS[obj.spell];
      return s ? `Teaches a circle ${s.level} spell` : '';
    }
    case 'statue':
      return viewerHeroId && obj.visitedBy.includes(viewerHeroId) ? 'Already visited by this hero' : `+1 ${STAT_NAMES[obj.stat] ?? ''}`;
    case 'well':
      return viewerHeroId && obj.visitedToday.includes(viewerHeroId) ? 'Visited today' : 'Restores mana';
    case 'portal':
      return 'Leads to a distant twin portal';
  }
  return '';
}

/** "Level 3 Knight-Captain" */
export function heroSubtitle(h: HeroPublic): string {
  const cls = HERO_CLASSES[h.heroClass]?.name ?? 'Hero';
  return `Level ${h.level} ${cls}`;
}

/** Verb shown for a click intent (tooltips / path hints). */
export const ACTION_VERBS: Record<MapAction, string> = {
  move: 'Travel here',
  attack: 'Attack',
  pickup: 'Pick up',
  enter: 'Enter',
  visit: 'Visit',
  meet: 'Meet',
  blocked: 'Cannot go there',
};

// ----- Path geometry ----------------------------------------------------------------------------

/** Direction index 0..7 for a step (dx, dy) in -1..1, clockwise from east: E, SE, S, SW, W, NW, N, NE. */
export function stepDir(dx: number, dy: number): number {
  const sx = Math.sign(dx), sy = Math.sign(dy);
  if (sx === 1 && sy === 0) return 0;
  if (sx === 1 && sy === 1) return 1;
  if (sx === 0 && sy === 1) return 2;
  if (sx === -1 && sy === 1) return 3;
  if (sx === -1 && sy === 0) return 4;
  if (sx === -1 && sy === -1) return 5;
  if (sx === 0 && sy === -1) return 6;
  return 7;
}

/** Number of days needed for cumulative path costs: day 0 = today. -1 for unreachable steps. */
export function stepDays(costs: readonly number[], movementToday: number, maxMovement: number): number[] {
  const out: number[] = [];
  const full = Math.max(1, maxMovement);
  for (const c of costs) {
    if (!Number.isFinite(c)) out.push(-1);
    else if (c <= movementToday) out.push(0);
    else out.push(1 + Math.floor((c - movementToday - 1) / full));
  }
  return out;
}
