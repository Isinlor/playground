// =============================================================================
// Player creation and restart (agent: server-core). SPEC 2.2.
// When no start site is free, the longest-absent realm (config.dormantDays) is retired to make room.
// =============================================================================
import type { FactionId, Hero, TownObj } from '../../shared/types';
import { FACTION_IDS } from '../../shared/types';
import { PLAYER_COLORS, START_RESOURCES, VISION_TOWN } from '../../shared/constants';
import { FACTIONS } from '../../shared/data/factions';
import { START_TOWN_BUILDINGS } from '../../shared/data/buildings';
import { emptyArmy, newHero, pickHeroName, prepareStartTown, startingArmy } from '../../shared/rules';
import type { PlayerState, WorldState } from '../types';
import type { CoreContext } from '../context';
import { announce } from './events';
import { freeSpotNear, revealAround } from './position';
import { heroesOf, townUnderSiege, townsOf, usedHeroNames } from './queries';
import { visitOwnTown } from './towns';
import { getOwn } from './util';

export function isFaction(v: unknown): v is FactionId {
  return typeof v === 'string' && (FACTION_IDS as readonly string[]).includes(v);
}

/** Unowned start-site towns (SPEC 2.2). */
export function freeStartSites(world: WorldState): TownObj[] {
  const out: TownObj[] = [];
  for (const o of Object.values(world.objects)) if (o.kind === 'town' && o.startSite && o.owner === null) out.push(o);
  return out;
}

/** The lowest PLAYER_COLORS index not used by another player (least used, lowest index when all are taken). */
export function pickColor(world: WorldState, exceptPlayerId: string | null = null): number {
  const uses = new Array<number>(PLAYER_COLORS.length).fill(0);
  for (const p of Object.values(world.players)) {
    if (p.id === exceptPlayerId) continue;
    const c = Number.isInteger(p.color) && p.color >= 0 ? p.color % PLAYER_COLORS.length : -1;
    if (c >= 0) uses[c]++;
  }
  let best = 0;
  for (let i = 1; i < uses.length; i++) if (uses[i] < uses[best]) best = i;
  return best;
}

/** Claims a start site for the player: town prepared for the faction, starting hero at the gate. */
function settle(ctx: CoreContext, player: PlayerState, town: TownObj, faction: FactionId): Hero {
  prepareStartTown(town, faction, player.id, ctx.rng, usedHeroNames(ctx.world));
  player.homeTownId = town.id;
  const heroClass = ctx.rng.pick(FACTIONS[faction].heroClasses);
  const name = pickHeroName(faction, usedHeroNames(ctx.world), ctx.rng);
  const spot = freeSpotNear(ctx, null, town.x, town.y, 3) ?? { x: town.x, y: town.y };
  const hero = newHero({
    id: ctx.newId('h'), owner: player.id, name, heroClass, portrait: ctx.rng.int(1, 999_999),
    x: spot.x, y: spot.y, army: startingArmy(faction, ctx.rng),
  });
  ctx.world.heroes[hero.id] = hero;
  ctx.core.explored.revealForGroup(player.id, town.x, town.y, VISION_TOWN);
  revealAround(ctx, hero);
  if (hero.x === town.x && hero.y === town.y) visitOwnTown(ctx, hero, town, false);
  return hero;
}

/**
 * The realm to retire when the world is full (config.dormantDays; 0 = never): the player away the longest,
 * at least dormantDays, who is offline, holds a start-site town (retiring anyone else frees no start
 * site), and has no hero in battle and no town under siege. Null if there is none.
 */
export function findDormantRealm(ctx: CoreContext, now: number = ctx.now()): PlayerState | null {
  const days = ctx.config.dormantDays;
  if (!(days > 0)) return null;
  const cutoff = now - days * 86_400_000;
  const world = ctx.world;
  let best: PlayerState | null = null;
  for (const p of Object.values(world.players)) {
    // A missing or corrupt lastSeen never counts as dormant.
    if (!(p.lastSeen <= cutoff) || (best && best.lastSeen <= p.lastSeen) || ctx.hub.isOnline(p.id)) continue;
    const towns = townsOf(world, p.id);
    if (!towns.some((t) => t.startSite) || towns.some((t) => townUnderSiege(world, t.id))) continue;
    if (heroesOf(world, p.id).some((h) => h.inBattle !== null)) continue;
    best = p;
  }
  return best;
}

/**
 * Retires a dormant realm to make room for a new player: its heroes leave the map, its mines and dwellings
 * are released, its open trade orders are cancelled, it leaves its alliance, its start-site towns become
 * free start sites again and its other towns turn neutral with whatever garrison they hold. The account
 * and player record stay:
 * at the next login the owner holds nothing and can start over wherever a start site is free.
 */
export function retireRealm(ctx: CoreContext, player: PlayerState): void {
  const world = ctx.world;
  const pid = player.id;
  cancelOrdersOf(ctx, pid);
  // Leaving hands the alliance's leadership to its longest-standing member.
  if (player.allianceId !== null) {
    try {
      ctx.social.handle(pid, { t: 'allianceLeave' });
    } catch (e) {
      ctx.core.log.error('alliance leave while retiring a realm failed', e);
    }
  }
  for (const h of heroesOf(world, pid)) delete world.heroes[h.id];
  const freed: string[] = [];
  for (const o of Object.values(world.objects)) {
    if ((o.kind === 'mine' || o.kind === 'dwelling') && o.owner === pid) o.owner = null;
    else if (o.kind === 'town' && o.owner === pid) {
      o.owner = null;
      if (o.startSite) {
        o.garrison = emptyArmy();
        o.buildings = [...START_TOWN_BUILDINGS];
        o.available = {};
        o.builtToday = false;
        freed.push(o.name);
      }
    }
  }
  player.homeTownId = null;
  const away = Math.floor((ctx.now() - player.lastSeen) / 86_400_000);
  announce(ctx, `The banners of ${player.name} have faded after ${away} days of silence. ${freed.join(' and ')} awaits a new lord.`);
  ctx.core.log.info(`retired the dormant realm of ${player.name} (${pid}), away ${away} days; freed ${freed.join(', ')}`);
  ctx.markPlayerDirty(pid);
  ctx.markDirty();
}

/** Free start sites, after retiring a dormant realm if there are none. */
function startSitesMakingRoom(ctx: CoreContext): TownObj[] {
  const free = freeStartSites(ctx.world);
  if (free.length > 0) return free;
  const dormant = findDormantRealm(ctx);
  if (!dormant) return free;
  retireRealm(ctx, dormant);
  return freeStartSites(ctx.world);
}

/** Cancels the player's open trade orders through the trading post (refund + order list broadcast). */
function cancelOrdersOf(ctx: CoreContext, playerId: string): void {
  const world = ctx.world;
  for (const order of Object.values(world.orders)) {
    if (order.seller !== playerId) continue;
    try {
      ctx.market.handle(playerId, { t: 'orderCancel', orderId: order.id });
    } catch (e) {
      ctx.core.log.error('market cancel failed', e);
    }
    if (getOwn(world.orders, order.id)) delete world.orders[order.id];
  }
}

export function createPlayer(ctx: CoreContext, accountId: string, name: string, faction: FactionId): { player: PlayerState } | { error: string } {
  if (!isFaction(faction)) return { error: 'Unknown faction' };
  const free = startSitesMakingRoom(ctx);
  if (free.length === 0) return { error: 'The world is full' };
  const town = ctx.rng.pick(free);
  const now = ctx.now();
  const player: PlayerState = {
    id: ctx.newId('p'),
    accountId,
    name,
    faction,
    color: pickColor(ctx.world),
    allianceId: null,
    resources: { ...START_RESOURCES },
    explored: '',
    score: 0,
    createdAt: now,
    lastSeen: now,
    homeTownId: town.id,
    stats: { battlesWon: 0, battlesLost: 0, townsCaptured: 0, monstersSlain: 0 },
  };
  ctx.world.players[player.id] = player;
  settle(ctx, player, town, faction);
  announce(ctx, `${name} of the ${FACTIONS[faction].name} has claimed ${town.name}.`);
  ctx.markDirty();
  return { player };
}

/**
 * Starts over (SPEC 2.2): only without towns and outside battles. Removes the player's heroes, releases
 * mines and dwellings, cancels open trade orders, resets resources and claims a new start site.
 * Explored tiles, alliance and stats are kept; newcomer protection starts again.
 */
export function restartPlayer(ctx: CoreContext, playerId: string, faction: FactionId): string | null {
  const world = ctx.world;
  const player = getOwn(world.players, playerId);
  if (!player) return 'Unknown player';
  if (!isFaction(faction)) return 'Unknown faction';
  if (townsOf(world, playerId).length > 0) return 'You can only start over when you own no towns';
  const heroes = heroesOf(world, playerId);
  if (heroes.some((h) => h.inBattle !== null)) return 'You cannot start over during a battle';
  const free = startSitesMakingRoom(ctx);
  if (free.length === 0) return 'The world is full';

  cancelOrdersOf(ctx, playerId);
  for (const h of heroes) delete world.heroes[h.id];
  for (const o of Object.values(world.objects)) {
    if ((o.kind === 'mine' || o.kind === 'dwelling') && o.owner === playerId) o.owner = null;
  }
  const town = ctx.rng.pick(free);
  player.faction = faction;
  player.resources = { ...START_RESOURCES };
  player.createdAt = ctx.now();
  settle(ctx, player, town, faction);
  announce(ctx, `${player.name} raises a new banner of the ${FACTIONS[faction].name} over ${town.name}.`);
  ctx.markPlayerDirty(playerId);
  ctx.markDirty();
  return null;
}
