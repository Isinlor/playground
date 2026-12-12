// =============================================================================
// Game time (agent: server-core). SPEC 2.1.
//
// tick(now) rolls days over when now >= dayStartedAt + dayLengthMs (at most MAX_CATCH_UP_DAYS per call
// after downtime, then dayStartedAt is re-aligned to the current day boundary). Every new day: hero
// movement/mana refresh, builtToday reset, wells reset, daily income for every player (online or not),
// `newDay` events. A new week (day-of-week 1) adds town growth, map dwelling growth, monster growth,
// re-rolls tavern offers and sends `newWeek` events. A `time` message is broadcast after a rollover.
// =============================================================================
import type { ResourceCost, Resources, TimeInfo } from '../../shared/types';
import { RESOURCE_IDS } from '../../shared/types';
import { RESOURCE_NAMES } from '../../shared/constants';
import {
  addResources, applyWeeklyGrowth, dailyIncome, dayOfWeek, growDwelling, growMonster, heroManaRegen, heroMaxMana,
  heroMaxMovement, rollTavernOffers, weekOfDay,
} from '../../shared/rules';
import type { CoreContext } from '../context';
import { emitEvent } from './events';
import { usedHeroNames } from './queries';

export const MAX_CATCH_UP_DAYS = 7;

export function timeInfo(ctx: CoreContext): TimeInfo {
  return {
    day: ctx.world.day,
    dayLengthMs: ctx.config.dayLengthMs,
    dayStartedAt: ctx.world.dayStartedAt,
    serverNow: ctx.now(),
  };
}

function compactIncome(inc: Resources): ResourceCost {
  const out: ResourceCost = {};
  for (const r of RESOURCE_IDS) if (inc[r] !== 0) out[r] = inc[r];
  return out;
}

function describeIncome(inc: Resources): string {
  const parts = RESOURCE_IDS.filter((r) => inc[r] > 0).map((r) => `${inc[r]} ${RESOURCE_NAMES[r]}`);
  return parts.length > 0 ? `Income: ${parts.join(', ')}.` : 'No income today.';
}

/** Applies the effects of the day that just started (world.day already incremented). */
export function startNewDay(ctx: CoreContext): void {
  const world = ctx.world;
  const day = world.day;
  const week = weekOfDay(day);
  const objects = Object.values(world.objects);
  const heroes = Object.values(world.heroes);

  for (const hero of heroes) {
    hero.movement = heroMaxMovement(hero);
    hero.mana = Math.min(heroMaxMana(hero), hero.mana + heroManaRegen(hero));
  }
  for (const o of objects) {
    if (o.kind === 'town') o.builtToday = false;
    else if (o.kind === 'well') o.visitedToday = [];
  }
  for (const p of Object.values(world.players)) {
    const income = dailyIncome(p.id, objects, heroes);
    addResources(p.resources, income);
    ctx.markPlayerDirty(p.id);
    emitEvent(ctx, p.id, {
      type: 'newDay', text: `Day ${dayOfWeek(day)} of week ${week} dawns. ${describeIncome(income)}`, day, income: compactIncome(income),
    });
  }

  if (dayOfWeek(day) === 1) {
    const used = usedHeroNames(world);
    for (const o of objects) {
      if (o.kind === 'town') {
        applyWeeklyGrowth(o);
        if (o.buildings.includes('tavern')) {
          o.tavernOffers = rollTavernOffers(ctx.rng, o.faction, used);
          for (const offer of o.tavernOffers) used.add(offer.name);
        }
      } else if (o.kind === 'dwelling') {
        growDwelling(o);
      } else if (o.kind === 'monster') {
        growMonster(o);
      }
    }
    for (const pid of ctx.hub.onlinePlayerIds()) {
      emitEvent(ctx, pid, { type: 'newWeek', text: `Week ${week} begins: creatures multiply across the land.`, week });
    }
  }
  ctx.markDirty();
}

/** Day rollover check (called ~4x per second). */
export function tick(ctx: CoreContext, now: number): void {
  const world = ctx.world;
  const len = ctx.config.dayLengthMs;
  if (!Number.isFinite(now)) return;
  // A clock that jumped backwards would freeze time forever; restart the current day instead.
  if (world.dayStartedAt > now + len) world.dayStartedAt = now;
  if (now < world.dayStartedAt + len) return;
  let processed = 0;
  while (now >= world.dayStartedAt + len && processed < MAX_CATCH_UP_DAYS) {
    world.day += 1;
    world.dayStartedAt += len;
    processed++;
    startNewDay(ctx);
  }
  if (now >= world.dayStartedAt + len) world.dayStartedAt = now - ((now - world.dayStartedAt) % len);
  ctx.hub.broadcast({ t: 'time', time: timeInfo(ctx) });
  ctx.markDirty();
}
