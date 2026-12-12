// =============================================================================
// World lookups shared by the game handlers (agent: server-core).
// All id lookups are own-property lookups (client ids such as "__proto__" never resolve).
// =============================================================================
import type { Hero, MonsterObj, TownObj, WorldObject } from '../../shared/types';
import { NEWCOMER_PROTECTION_DAYS } from '../../shared/constants';
import { footprintTiles } from '../../shared/grid';
import { buildNavGrid, type NavGrid } from '../../shared/pathfinding';
import { skillValue } from '../../shared/data/skills';
import type { PlayerState, WorldState } from '../types';
import type { CoreContext } from '../context';
import { fail, getOwn } from './util';

export function requirePlayer(ctx: CoreContext, playerId: string): PlayerState {
  const p = getOwn(ctx.world.players, playerId);
  if (!p) fail('Unknown player');
  return p;
}

/** A hero of the player (any state). */
export function requireOwnHero(ctx: CoreContext, playerId: string, heroId: unknown): Hero {
  const hero = getOwn(ctx.world.heroes, heroId);
  if (!hero || hero.owner !== playerId) fail('Unknown hero');
  return hero;
}

/** A hero of the player that is not fighting. */
export function requireIdleHero(ctx: CoreContext, playerId: string, heroId: unknown): Hero {
  const hero = requireOwnHero(ctx, playerId, heroId);
  if (hero.inBattle !== null) fail(`${hero.name} is in battle`);
  return hero;
}

export function requireOwnTown(ctx: CoreContext, playerId: string, townId: unknown): TownObj {
  const town = getOwn(ctx.world.objects, townId);
  if (!town || town.kind !== 'town') fail('Unknown town');
  if (town.owner !== playerId) fail('You do not own this town');
  return town;
}

export function heroesOf(world: WorldState, playerId: string): Hero[] {
  return Object.values(world.heroes).filter((h) => h.owner === playerId);
}

export function townsOf(world: WorldState, playerId: string): TownObj[] {
  const out: TownObj[] = [];
  for (const o of Object.values(world.objects)) if (o.kind === 'town' && o.owner === playerId) out.push(o);
  return out;
}

/** Hero standing on (x,y), ignoring `exceptId`. */
export function heroAt(world: WorldState, x: number, y: number, exceptId: string | null = null): Hero | undefined {
  for (const h of Object.values(world.heroes)) if (h.x === x && h.y === y && h.id !== exceptId) return h;
  return undefined;
}

/** Object whose visit tile is (x,y). */
export function visitObjectAt(world: WorldState, x: number, y: number): WorldObject | undefined {
  for (const o of Object.values(world.objects)) if (o.x === x && o.y === y) return o;
  return undefined;
}

/** Object whose visit tile or footprint covers (x,y). */
export function objectCovering(world: WorldState, x: number, y: number): WorldObject | undefined {
  for (const o of Object.values(world.objects)) {
    if (o.x === x && o.y === y) return o;
    for (const [fx, fy] of footprintTiles(o)) if (fx === x && fy === y) return o;
  }
  return undefined;
}

/** Hero standing on the town's gate (visit tile). */
export function heroInTown(world: WorldState, town: TownObj): Hero | undefined {
  return heroAt(world, town.x, town.y);
}

/** True if a monster group is currently fighting someone. */
export function monsterInBattle(world: WorldState, objId: string): boolean {
  for (const m of Object.values(world.battleMeta)) if (m.defender.type === 'monster' && m.defender.objId === objId) return true;
  return false;
}

/** True if a town's garrison is currently being attacked. */
export function townUnderSiege(world: WorldState, townId: string): boolean {
  for (const m of Object.values(world.battleMeta)) if (m.defender.type === 'garrison' && m.defender.townId === townId) return true;
  return false;
}

/** Newcomer protection (SPEC 2.9): other players cannot attack this player's heroes or towns yet. */
export function isProtected(ctx: CoreContext, playerId: string | null): boolean {
  if (playerId === null) return false;
  const p = getOwn(ctx.world.players, playerId);
  if (!p) return false;
  return ctx.now() - p.createdAt < NEWCOMER_PROTECTION_DAYS * ctx.config.dayLengthMs;
}

/** Navigation grid for a hero (the hero itself is not an obstacle). */
export function navFor(ctx: CoreContext, hero: Hero | null): NavGrid {
  return buildNavGrid(ctx.core.map, Object.values(ctx.world.objects), Object.values(ctx.world.heroes), {
    selfHeroId: hero ? hero.id : null,
    pathfindingPct: hero ? skillValue(hero.skills, 'pathfinding') : 0,
  });
}

/** Hero names in use (heroes on the map plus names offered in taverns). */
export function usedHeroNames(world: WorldState): Set<string> {
  const used = new Set<string>();
  for (const h of Object.values(world.heroes)) used.add(h.name);
  for (const o of Object.values(world.objects)) {
    if (o.kind === 'town') for (const offer of o.tavernOffers) used.add(offer.name);
  }
  return used;
}

export function playerName(world: WorldState, playerId: string | null): string {
  if (playerId === null) return 'neutral forces';
  return getOwn(world.players, playerId)?.name ?? 'someone';
}

/** The monster object standing on tile index `idx` (as given by NavGrid.primaryGuard). */
export function monsterAtIndex(world: WorldState, idx: number): MonsterObj | undefined {
  const w = world.map.width;
  const x = idx % w;
  const y = (idx - x) / w;
  const o = visitObjectAt(world, x, y);
  return o && o.kind === 'monster' ? o : undefined;
}
