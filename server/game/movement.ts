// =============================================================================
// Hero movement on the adventure map (agent: server-core). SPEC 2.3 "Moving".
//
// The server pathfinds itself (client paths are never trusted), then walks the path step by step with
// the exact step costs of pathCosts() while the hero can pay the next step. Every step looks at what is
// on the next tile and decides:
//   own hero              stop before it, `meet` event (no movement needed)
//   allied hero           stop before it, notice
//   enemy hero            stop before it, pay the step, PvP battle (army needed, newcomer protection)
//   monster tile          stop before it, pay the step, monster battle
//   allied / reserved / besieged-own town gate          stop before it, notice
//   enemy or neutral town with a garrison               stop before the gate, pay, town battle
//   guarded tile (monster zone of control)              step onto it (pay), battle its primary guard
//   other visit tile (incl. own town, empty enemy town) step onto it (pay), interaction; walk ends
//   anything else                                       step onto it
// After the walk: facing, explored tiles along the walked path, `heroPath` to every player who can see
// a tile of it (owner and allies always), then the deferred action (interaction or battle).
// =============================================================================
import type { Hero, MonsterObj, WorldObject } from '../../shared/types';
import type { C2S } from '../../shared/protocol';
import { findPath, pathCosts, type NavGrid, type Point } from '../../shared/pathfinding';
import { armyIsEmpty, heroVision } from '../../shared/rules';
import type { CoreContext } from '../context';
import { emitEvent, notice } from './events';
import { interact, revisit, startBattle } from './interactions';
import {
  isProtected, monsterInBattle, navFor, objectCovering, playerName, requireIdleHero, townUnderSiege,
} from './queries';
import { areAllied, playerSources, sourcesSee } from './vision';
import { fail, requireInt } from './util';

type MoveMsg = Extract<C2S, { t: 'move' }>;

/** What the walk does with the next tile. */
type Step =
  | { kind: 'enter' }                                   // step onto it and keep walking
  | { kind: 'enterThen'; then: (origin: Point, stepCost: number) => void } // step onto it (pay), then run `then`; walk ends
  | { kind: 'stopThen'; pay: boolean; then: (paid: number) => void } // stay; optionally pay the step; run `then`
  | { kind: 'blocked'; message: string };               // stay; tell the player why

const NO_ARMY = 'Your hero needs an army to fight';

export function handleMove(ctx: CoreContext, playerId: string, msg: MoveMsg): void {
  const world = ctx.world;
  const hero = requireIdleHero(ctx, playerId, msg.heroId);
  const w = world.map.width;
  let tx = requireInt(msg.x, 0, w - 1, 'target tile');
  let ty = requireInt(msg.y, 0, world.map.height - 1, 'target tile');
  // Clicking any tile of a building targets its entrance.
  const covering = objectCovering(world, tx, ty);
  if (covering) {
    tx = covering.x;
    ty = covering.y;
  }
  if (tx === hero.x && ty === hero.y) {
    revisit(ctx, hero);
    return;
  }
  const nav = navFor(ctx, hero);
  const path = findPath(nav, { x: hero.x, y: hero.y }, { x: tx, y: ty });
  if (!path || path.length === 0) fail('There is no path to that tile');
  const costs = pathCosts(nav, { x: hero.x, y: hero.y }, path);

  // Tile indexes of objects (visit tiles) and other heroes.
  const objAt = new Map<number, WorldObject>();
  for (const o of Object.values(world.objects)) objAt.set(o.y * w + o.x, o);
  const heroAtTile = new Map<number, Hero>();
  for (const h of Object.values(world.heroes)) if (h.id !== hero.id) heroAtTile.set(h.y * w + h.x, h);

  const from: Point = { x: hero.x, y: hero.y };
  const walked: Point[] = [];
  let spent = 0;
  let deferred: (() => void) | null = null;
  let faceToward: Point | null = null;
  let outOfMovement = false;

  for (let i = 0; i < path.length; i++) {
    const p = path[i];
    const stepCost = costs[i] - (i > 0 ? costs[i - 1] : 0);
    if (!Number.isFinite(stepCost) || stepCost <= 0) break;
    const step = decideStep(ctx, nav, hero, p, objAt, heroAtTile);
    if (step.kind === 'blocked') {
      notice(ctx, playerId, step.message, 'bad');
      faceToward = p;
      break;
    }
    const needsPay = step.kind !== 'stopThen' || step.pay;
    if (needsPay && hero.movement - spent < stepCost) {
      outOfMovement = true;
      break;
    }
    if (step.kind === 'enter') {
      walked.push(p);
      spent += stepCost;
      continue;
    }
    if (step.kind === 'enterThen') {
      const origin = walked.length > 0 ? walked[walked.length - 1] : from;
      const then = step.then;
      walked.push(p);
      spent += stepCost;
      deferred = () => then(origin, stepCost);
      break;
    }
    const paid = step.pay ? stepCost : 0;
    const then = step.then;
    deferred = () => then(paid);
    faceToward = p;
    break;
  }

  if (walked.length > 0) {
    const last = walked[walked.length - 1];
    const prev = walked.length > 1 ? walked[walked.length - 2] : from;
    hero.movement -= spent;
    hero.x = last.x;
    hero.y = last.y;
    if (last.x > prev.x) hero.facing = 1;
    else if (last.x < prev.x) hero.facing = -1;
    const r = heroVision(hero);
    for (const s of walked) ctx.core.explored.revealForGroup(hero.owner, s.x, s.y, r);
    sendHeroPath(ctx, hero, from, walked);
  } else if (faceToward) {
    if (faceToward.x > hero.x) hero.facing = 1;
    else if (faceToward.x < hero.x) hero.facing = -1;
  }
  ctx.markDirty();
  if (deferred) deferred();
  else if (walked.length === 0 && outOfMovement) fail('Not enough movement points');
}

/** Decides how the walk treats the next tile `p` (see the table at the top of the file). */
function decideStep(
  ctx: CoreContext, nav: NavGrid, hero: Hero, p: Point, objAt: Map<number, WorldObject>, heroAtTile: Map<number, Hero>,
): Step {
  const world = ctx.world;
  const pid = hero.owner;
  const idx = p.y * nav.width + p.x;

  const other = heroAtTile.get(idx);
  if (other) {
    if (other.owner === pid) {
      return {
        kind: 'stopThen', pay: false,
        then: () => emitEvent(ctx, pid, { type: 'meet', text: `${hero.name} meets ${other.name}.`, heroId: hero.id, otherHeroId: other.id }),
      };
    }
    if (areAllied(world, other.owner, pid)) return { kind: 'blocked', message: 'An allied hero blocks the way' };
    if (isProtected(ctx, other.owner)) return { kind: 'blocked', message: `${playerName(world, other.owner)} is still under newcomer protection` };
    if (armyIsEmpty(hero.army)) return { kind: 'blocked', message: NO_ARMY };
    if (other.inBattle !== null) return { kind: 'blocked', message: `${other.name} is already in battle` };
    return {
      kind: 'stopThen', pay: true,
      then: (paid) => startBattle(ctx, hero, { type: 'hero', heroId: other.id, playerId: other.owner }, paid),
    };
  }

  const obj = objAt.get(idx);
  if (obj && obj.kind === 'monster') {
    if (armyIsEmpty(hero.army)) return { kind: 'blocked', message: NO_ARMY };
    if (monsterInBattle(world, obj.id)) return { kind: 'blocked', message: 'Those creatures are already fighting someone' };
    return { kind: 'stopThen', pay: true, then: (paid) => startBattle(ctx, hero, { type: 'monster', objId: obj.id }, paid) };
  }

  if (obj && obj.kind === 'town') {
    if (obj.owner === pid) {
      if (townUnderSiege(world, obj.id)) return { kind: 'blocked', message: `${obj.name} is under siege` };
    } else if (obj.owner !== null && areAllied(world, obj.owner, pid)) {
      return { kind: 'blocked', message: 'You cannot enter an allied town' };
    } else if (obj.owner === null && obj.startSite) {
      return { kind: 'blocked', message: `${obj.name} is reserved for new players` };
    } else {
      if (isProtected(ctx, obj.owner)) return { kind: 'blocked', message: `${playerName(world, obj.owner)} is still under newcomer protection` };
      if (townUnderSiege(world, obj.id)) return { kind: 'blocked', message: `${obj.name} is already under siege` };
      if (!armyIsEmpty(obj.garrison)) {
        if (armyIsEmpty(hero.army)) return { kind: 'blocked', message: NO_ARMY };
        return {
          kind: 'stopThen', pay: true,
          then: (paid) => startBattle(ctx, hero, { type: 'garrison', townId: obj.id, playerId: obj.owner }, paid),
        };
      }
      // Empty garrison: captured on entry (below).
    }
  }

  const guardIdx = nav.primaryGuard[idx];
  if (nav.guarded[idx] === 1 && guardIdx >= 0) {
    const guard = objAt.get(guardIdx);
    if (guard && guard.kind === 'monster') {
      if (armyIsEmpty(hero.army)) return { kind: 'blocked', message: `${NO_ARMY}: monsters guard that tile` };
      if (monsterInBattle(world, guard.id)) return { kind: 'blocked', message: 'Those creatures are already fighting someone' };
      return { kind: 'enterThen', then: (origin, stepCost) => fightGuard(ctx, hero, guard, origin, stepCost) };
    }
  }

  if (obj) return { kind: 'enterThen', then: () => interact(ctx, hero, obj) };
  return { kind: 'enter' };
}

/**
 * The hero stepped onto a guarded tile: fight the guard. If the battle cannot start (rare: the battle
 * manager refused), the step is undone — the hero returns to `origin` and gets `stepCost` back.
 */
function fightGuard(ctx: CoreContext, hero: Hero, guard: MonsterObj, origin: Point, stepCost: number): void {
  const at = { x: hero.x, y: hero.y };
  if (startBattle(ctx, hero, { type: 'monster', objId: guard.id }, 0)) return;
  if (hero.inBattle !== null || hero.x !== at.x || hero.y !== at.y) return;
  hero.x = origin.x;
  hero.y = origin.y;
  hero.movement += stepCost;
  ctx.markDirty();
}

/** Sends `heroPath` to the owner, allies and every player who can currently see a tile of the path. */
function sendHeroPath(ctx: CoreContext, hero: Hero, from: Point, walked: Point[]): void {
  const msg = {
    t: 'heroPath' as const,
    heroId: hero.id,
    from: [from.x, from.y] as [number, number],
    path: walked.map((p) => [p.x, p.y] as [number, number]),
  };
  const tiles = [from, ...walked];
  const objects = Object.values(ctx.world.objects);
  const heroes = Object.values(ctx.world.heroes);
  for (const pid of ctx.hub.onlinePlayerIds()) {
    if (areAllied(ctx.world, pid, hero.owner)) {
      ctx.hub.sendTo(pid, msg);
      continue;
    }
    const sources = playerSources(ctx.world, pid, objects, heroes);
    if (tiles.some((t) => sourcesSee(sources, t.x, t.y))) ctx.hub.sendTo(pid, msg);
  }
}
