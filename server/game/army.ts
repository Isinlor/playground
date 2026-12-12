// =============================================================================
// Army transfers and map-dwelling recruitment (agent: server-core). SPEC 2.7.
//
// transfer: allowed within one army, between two own heroes within Chebyshev distance 1, and between
// a hero and the garrison of the own town it stands in. Moving `count` (default: the whole stack) onto an
// empty slot places it, onto the same creature merges, onto a different creature swaps (whole stack
// only). A hero must keep at least one creature. Heroes in battle and besieged garrisons are locked.
// =============================================================================
import type { Army, Hero, TownObj } from '../../shared/types';
import { ARMY_SLOTS } from '../../shared/types';
import type { ArmyRef, C2S } from '../../shared/protocol';
import { chebyshev } from '../../shared/grid';
import { getCreature } from '../../shared/data/creatures';
import { addToArmy, armyTotal, hasResources, normalizeArmy, recruitCost, subtractResources } from '../../shared/rules';
import type { CoreContext } from '../context';
import { requireIdleHero, requireOwnTown, requirePlayer, townUnderSiege } from './queries';
import { fail, getOwn, requireInt } from './util';

type Msg<T extends C2S['t']> = Extract<C2S, { t: T }>;

type ArmyHolder = { kind: 'hero'; id: string; hero: Hero } | { kind: 'garrison'; id: string; town: TownObj };

function resolveArmy(ctx: CoreContext, playerId: string, ref: ArmyRef): ArmyHolder {
  if (ref.kind === 'hero') {
    const hero = requireIdleHero(ctx, playerId, ref.id);
    return { kind: 'hero', id: hero.id, hero };
  }
  if (ref.kind === 'garrison') {
    const town = requireOwnTown(ctx, playerId, ref.id);
    if (townUnderSiege(ctx.world, town.id)) fail(`${town.name} is under siege`);
    return { kind: 'garrison', id: town.id, town };
  }
  fail('Invalid army');
}

function armyOf(h: ArmyHolder): Army {
  return h.kind === 'hero' ? h.hero.army : h.town.garrison;
}

function setArmy(h: ArmyHolder, army: Army): void {
  if (h.kind === 'hero') h.hero.army = army;
  else h.town.garrison = army;
}

/** Checks that the two (different) armies may exchange creatures. */
function checkPair(a: ArmyHolder, b: ArmyHolder): void {
  if (a.kind === 'hero' && b.kind === 'hero') {
    if (chebyshev(a.hero.x, a.hero.y, b.hero.x, b.hero.y) > 1) fail('The heroes must stand next to each other');
    return;
  }
  if (a.kind === 'garrison' && b.kind === 'garrison') fail('Garrisons of different towns cannot exchange troops');
  const hero = a.kind === 'hero' ? a.hero : (b as Extract<ArmyHolder, { kind: 'hero' }>).hero;
  const town = a.kind === 'garrison' ? a.town : (b as Extract<ArmyHolder, { kind: 'garrison' }>).town;
  if (hero.x !== town.x || hero.y !== town.y) fail(`${hero.name} must be in ${town.name}`);
}

export function handleTransfer(ctx: CoreContext, playerId: string, msg: Msg<'transfer'>): void {
  const fromSlot = requireInt(msg.fromSlot, 0, ARMY_SLOTS - 1, 'slot');
  const toSlot = requireInt(msg.toSlot, 0, ARMY_SLOTS - 1, 'slot');
  const from = resolveArmy(ctx, playerId, msg.from);
  const to = resolveArmy(ctx, playerId, msg.to);
  const same = from.kind === to.kind && from.id === to.id;
  if (!same) checkPair(from, to);
  if (same && fromSlot === toSlot) fail('Nothing to transfer');

  const src = normalizeArmy(armyOf(from));
  const dst = same ? src : normalizeArmy(armyOf(to));
  const stack = src[fromSlot];
  if (!stack) fail('That slot is empty');
  const count = msg.count === undefined ? stack.count : requireInt(msg.count, 1, stack.count, 'count');
  const rest = count === stack.count ? null : { creature: stack.creature, count: stack.count - count };
  const target = dst[toSlot];
  if (!target) {
    dst[toSlot] = { creature: stack.creature, count };
    src[fromSlot] = rest;
  } else if (target.creature === stack.creature) {
    dst[toSlot] = { creature: stack.creature, count: target.count + count };
    src[fromSlot] = rest;
  } else if (count === stack.count) {
    dst[toSlot] = stack;
    src[fromSlot] = target;
  } else {
    fail('Those slots hold different creatures');
  }
  if (from.kind === 'hero' && armyTotal(src) === 0) fail('A hero must keep at least one creature');
  if (to.kind === 'hero' && armyTotal(dst) === 0) fail('A hero must keep at least one creature');
  setArmy(from, src);
  if (!same) setArmy(to, dst);
  ctx.markDirty();
}

export function handleRecruitDwelling(ctx: CoreContext, playerId: string, msg: Msg<'recruitDwelling'>): void {
  const hero = requireIdleHero(ctx, playerId, msg.heroId);
  const d = getOwn(ctx.world.objects, msg.dwellingId);
  if (!d || d.kind !== 'dwelling') fail('Unknown dwelling');
  if (hero.x !== d.x || hero.y !== d.y) fail(`${hero.name} must stand at the dwelling`);
  if (d.owner !== playerId) fail('You do not control this dwelling');
  const count = requireInt(msg.count, 1, 1_000_000, 'count');
  const name = getCreature(d.creature).plural;
  if (count > d.available) fail(d.available > 0 ? `Only ${d.available} ${name} are available` : `No ${name} are available this week`);
  const player = requirePlayer(ctx, playerId);
  const cost = recruitCost(d.creature, count);
  if (!hasResources(player.resources, cost)) fail('Not enough resources');
  const army = normalizeArmy(hero.army);
  if (!addToArmy(army, d.creature, count)) fail(`${hero.name} has no free army slot`);
  hero.army = army;
  subtractResources(player.resources, cost);
  d.available -= count;
  ctx.markPlayerDirty(playerId);
  ctx.markDirty();
}
