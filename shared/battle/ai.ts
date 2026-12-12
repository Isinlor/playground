// =============================================================================
// Battle AI (SPEC 2.8 "AI"). chooseAIAction(state, side) returns ONE legal action for the active
// unit of `side`; the caller applies it and asks again while the side is still to move (a cast
// does not end the turn, so a turn can be "cast, then act").
//
// Decision order:
//  1. Hero spell (once per round): the best-valued castable spell, if a damage spell kills at
//     least one creature or a buff/debuff lands on a high-value stack.
//  2. Ranged units that can shoot: target maximizing expected kill value, preferring threats.
//  3. Melee (and blocked shooters): best (target, from-hex) by expected value dealt minus expected
//     retaliation value (accounting for charge, breath splash, life drain, double strike, and the
//     breath of a retaliating target scorching whoever stands behind the strike hex).
//     Losing trades are avoided (wait, then defend) unless the attacker must force the issue.
//     With no enemy in reach: wait once so enemies come closer, then advance toward the most
//     valuable nearby enemy.
//  4. Otherwise wait (once per round) or defend.
// Every candidate is checked with validateAction; the final fallback is 'defend' (always legal
// on the side's turn). The AI never consumes the battle rng and never loops: per activation it
// can return at most one cast (once per round per side) and one wait (once per round per unit).
// =============================================================================
import { creatureValue, getCreature } from '../data/creatures';
import { SPELL_EFFECT_VALUE, spellDuration, spellHealAmount } from '../data/spells';
import { HEX_COUNT, hexBehind, hexDistance, hexFromIndex, hexIndex } from '../hex';
import type { BattleAction, BattleEffect, BattleHero, BattleState, BattleUnit, Hex, SpellId } from '../types';
import {
  creatureHp, effectiveStats, expectedStrikeDamage, findEffect, simulateDamage, spellDamage, unitHas, unitTotalHp,
} from './damage';
import {
  MENDING_CLEARS, STARFALL_RADIUS, activeUnit, blockedHexes, canShoot, castableSpells, getUnit, hexNeighborIndices,
  meleeTargets, reachableHexes, stormChainPlan, unitAt, validTargets, validateAction,
} from './engine';

// ----- Tuning ------------------------------------------------------------------------------

/** Value of damage that kills nobody, relative to the value of the hp it removes. */
const PARTIAL_WEIGHT = 0.5;
/** Wiping out a stack also removes its turns and retaliation. */
const STACK_KILL_BONUS = 1.15;
/** Enemy shooters with ammo are priority melee targets (a survivor next to us is also blocked). */
const SHOOTER_TARGET_BONUS = 1.3;
/** Shooters prefer targets that can hurt them next turn. */
const THREAT_BONUS = 1.25;
/** Own losses from splash or Starfall count more than enemy losses. */
const FRIENDLY_FIRE_WEIGHT = 1.5;
/** Buffs/debuffs target stacks worth at least this share of their army (or the best stack). */
const HIGH_VALUE_SHARE = 0.2;
/** Rounds of benefit counted for buffs/debuffs. */
const BUFF_ROUNDS_CAP = 3;
/** Ironhide only matters when the stack is actually attacked. */
const DEFENSIVE_WEIGHT = 0.6;
/** Mire: share of the enemy's damage output it is assumed to prevent per round. */
const MIRE_WEIGHT = 0.35;
const HEAL_WEIGHT = 0.8;
const DEBUFF_REMOVAL_WEIGHT = 0.25;
/** The attacker loses on timeout, so from this round on it accepts losing trades. */
const AGGRESSION_ROUND = 10;
/** A side this many times stronger than the enemy accepts losing trades. */
const DOMINANCE_RATIO = 2;
const UNREACHABLE_TURNS = 99;

// ----- Context & valuation -------------------------------------------------------------------

interface AiCtx {
  state: BattleState;
  side: 0 | 1;
  unit: BattleUnit;
  allies: BattleUnit[];
  enemies: BattleUnit[];
  allyValue: number;
  enemyValue: number;
}

interface Stack {
  count: number;
  hpTop: number;
}

interface HitResult {
  value: number;
  kills: number;
  /** Hit points actually removed. */
  removed: number;
  left: Stack;
}

interface AttackChoice {
  target: number;
  from: Hex;
  score: number;
}

const worthCache = new Map<string, number>();

/** creatureValue() of one creature, cached. */
function creatureWorth(id: string): number {
  let v = worthCache.get(id);
  if (v === undefined) {
    v = Math.max(1, creatureValue(getCreature(id)));
    worthCache.set(id, v);
  }
  return v;
}

function stackWorth(u: BattleUnit): number {
  return u.count * creatureWorth(u.creature);
}

function isShooter(u: BattleUnit): boolean {
  return u.shots > 0 && unitHas(u, 'ranged');
}

function makeCtx(state: BattleState, side: 0 | 1, unit: BattleUnit): AiCtx {
  const allies: BattleUnit[] = [];
  const enemies: BattleUnit[] = [];
  let allyValue = 0;
  let enemyValue = 0;
  for (const u of state.units) {
    if (u.count <= 0) continue;
    if (u.side === side) {
      allies.push(u);
      allyValue += stackWorth(u);
    } else {
      enemies.push(u);
      enemyValue += stackWorth(u);
    }
  }
  return { state, side, unit, allies, enemies, allyValue, enemyValue };
}

/**
 * Partial-damage weight for a target. Regenerating creatures heal their top creature at the start
 * of their turn: worthless if that turn is still to come this round, half value if it already
 * started (the damage stays until next round and allies acting later can build on it).
 */
function partialWeight(state: BattleState, target: BattleUnit): number {
  if (!unitHas(target, 'regenerate')) return PARTIAL_WEIGHT;
  const turnStarted = target.acted || target.waited || target.uid === state.active;
  return turnStarted ? PARTIAL_WEIGHT / 2 : 0;
}

/**
 * Value of `damage` hp against `target` (optionally in a hypothetical state `stack`): killed
 * creatures at full value, damage on the surviving top creature at a partial weight, a bonus for
 * wiping out the stack.
 */
function hitValue(state: BattleState, target: BattleUnit, damage: number, stack: Stack = target): HitResult {
  const hp = creatureHp(target);
  const worth = creatureWorth(target.creature);
  const sim = simulateDamage(stack.count, stack.hpTop, hp, damage);
  let value = sim.kills * worth;
  if (sim.count > 0) {
    const killedHp = sim.kills > 0 ? stack.hpTop + (sim.kills - 1) * hp : 0;
    const partial = sim.removed - killedHp;
    if (partial > 0) value += (partialWeight(state, target) * partial * worth) / hp;
  } else {
    value *= STACK_KILL_BONUS;
  }
  return { value, kills: sim.kills, removed: sim.removed, left: { count: sim.count, hpTop: sim.hpTop } };
}

/** Rough check whether `enemy` can hurt `me` on its next turn (shooters always can). */
function threatens(state: BattleState, enemy: BattleUnit, me: BattleUnit): boolean {
  if (isShooter(enemy)) return true;
  return hexDistance(enemy, me) - 1 <= effectiveStats(state, enemy).speed;
}

/**
 * Smooth value of one turn's worth of strikes by `attacker` against `target` (hp removed x value
 * per hp). Used for buff/debuff estimates: effects last several rounds, so kill thresholds and
 * regeneration average out and a smooth measure ranks them better than the discrete hitValue.
 */
function strikeValue(state: BattleState, attacker: BattleUnit, target: BattleUnit): number {
  const ranged = isShooter(attacker);
  const strikes = !ranged && unitHas(attacker, 'doubleStrike') ? 2 : 1;
  const damage = strikes * expectedStrikeDamage(state, attacker, target, { ranged, moved: 0 });
  return (Math.min(damage, unitTotalHp(target)) * creatureWorth(target.creature)) / creatureHp(target);
}

function bestOutgoing(state: BattleState, attacker: BattleUnit, targets: readonly BattleUnit[]): number {
  let best = 0;
  for (const t of targets) best = Math.max(best, strikeValue(state, attacker, t));
  return best;
}

function worstIncoming(state: BattleState, unit: BattleUnit, enemies: readonly BattleUnit[]): number {
  let worst = 0;
  for (const e of enemies) worst = Math.max(worst, strikeValue(state, e, unit));
  return worst;
}

/** Runs `fn` with `effect` temporarily applied to `unit` (restored afterwards). */
function withEffect<T>(unit: BattleUnit, effect: BattleEffect, fn: () => T): T {
  const saved = unit.effects;
  unit.effects = [...saved.filter((e) => e.id !== effect.id), effect];
  try {
    return fn();
  } finally {
    unit.effects = saved;
  }
}

function enemiesYetToAct(ctx: AiCtx): boolean {
  return ctx.enemies.some((e) => !e.acted);
}

function isAggressive(ctx: AiCtx): boolean {
  return (ctx.side === 0 && ctx.state.round >= AGGRESSION_ROUND) || ctx.allyValue >= DOMINANCE_RATIO * ctx.enemyValue;
}

// ----- Ranged ---------------------------------------------------------------------------------

function bestShot(ctx: AiCtx): BattleUnit | null {
  let best: BattleUnit | null = null;
  let bestScore = -Infinity;
  for (const e of ctx.enemies) {
    const damage = expectedStrikeDamage(ctx.state, ctx.unit, e, { ranged: true });
    let score = hitValue(ctx.state, e, damage).value;
    if (threatens(ctx.state, e, ctx.unit)) score *= THREAT_BONUS;
    if (score > bestScore) {
      bestScore = score;
      best = e;
    }
  }
  return best;
}

// ----- Melee ------------------------------------------------------------------------------------

/**
 * A breathing target's retaliation also scorches the unit behind the attacker's strike hex (seen from
 * the target): negative value when that unit is ours, positive when it is one of theirs.
 */
function retaliationSplashValue(ctx: AiCtx, target: BattleUnit, from: Hex, count: number): number {
  const { state, unit, side } = ctx;
  const behind = hexBehind(target, from);
  // The attacker leaves its current hex, so nothing stands there any more.
  if (!behind || (behind.c === unit.c && behind.r === unit.r)) return 0;
  const victim = unitAt(state, behind);
  if (!victim) return 0;
  const damage = expectedStrikeDamage(state, target, victim, { ranged: false, retaliation: true, count });
  const value = hitValue(state, victim, damage).value;
  return victim.side === side ? -FRIENDLY_FIRE_WEIGHT * value : value;
}

/**
 * Expected net value of attacking `target` from `from` after moving `moved` hexes: damage dealt
 * (plus breath splash and life drain) minus the retaliation taken (and its breath splash), plus the
 * second strike of doubleStrike creatures (computed with the stacks as they are after the retaliation).
 */
function evaluateAttack(ctx: AiCtx, target: BattleUnit, from: Hex, moved: number): number {
  const { state, unit, side } = ctx;
  const opts = { ranged: false, fromHex: from, moved };
  const targetBonus = isShooter(target) ? SHOOTER_TARGET_BONUS : 1;

  const first = hitValue(state, target, expectedStrikeDamage(state, unit, target, opts));
  let score = first.value * targetBonus;

  if (unitHas(unit, 'breath')) {
    const behind = hexBehind(from, target);
    // The attacker leaves its current hex, so whatever "stands" there is not hit.
    const victim = behind && !(behind.c === unit.c && behind.r === unit.r) ? unitAt(state, behind) : null;
    if (victim && victim.uid !== target.uid) {
      const splash = hitValue(state, victim, expectedStrikeDamage(state, unit, victim, opts)).value;
      score += victim.side === side ? -FRIENDLY_FIRE_WEIGHT * splash : splash;
    }
  }

  let me: Stack = { count: unit.count, hpTop: unit.hpTop };
  if (unitHas(unit, 'lifeDrain')) {
    // Drains 50% of the hp actually removed (before the retaliation lands).
    const hp = creatureHp(unit);
    const missing = unit.startCount * hp - unitTotalHp(unit);
    const healed = Math.max(0, Math.min(missing, Math.floor(first.removed / 2)));
    if (healed > 0) {
      score += (HEAL_WEIGHT * healed * creatureWorth(unit.creature)) / hp;
      const total = unitTotalHp(unit) + healed;
      const count = Math.ceil(total / hp);
      me = { count, hpTop: total - (count - 1) * hp };
    }
  }

  if (first.left.count > 0 && target.retaliations > 0 && !unitHas(unit, 'noRetaliation')) {
    const retaliation = expectedStrikeDamage(state, target, unit, { ranged: false, retaliation: true, count: first.left.count });
    const lost = hitValue(state, unit, retaliation, me);
    score -= lost.value;
    me = lost.left;
    if (unitHas(target, 'breath')) score += retaliationSplashValue(ctx, target, from, first.left.count);
  }

  if (unitHas(unit, 'doubleStrike') && me.count > 0 && first.left.count > 0) {
    const second = expectedStrikeDamage(state, unit, target, { ...opts, count: me.count });
    score += hitValue(state, target, second, first.left).value * targetBonus;
  }
  return score;
}

function bestMeleeAttack(ctx: AiCtx, reach: Map<number, number>): AttackChoice | null {
  const { state, unit } = ctx;
  let best: AttackChoice | null = null;
  for (const option of meleeTargets(state, unit.uid)) {
    const target = getUnit(state, option.target);
    if (!target) continue;
    for (const from of option.from) {
      const moved = from.c === unit.c && from.r === unit.r ? 0 : (reach.get(hexIndex(from.c, from.r)) ?? 0);
      const score = evaluateAttack(ctx, target, from, moved);
      if (!best || score > best.score) best = { target: target.uid, from, score };
    }
  }
  return best;
}

/** Multi-source BFS distance (through free hexes) from every hex to a free hex adjacent to `enemy`. */
function distanceToEnemy(enemy: BattleUnit, blocked: Uint8Array): Int16Array {
  const dist = new Int16Array(HEX_COUNT).fill(-1);
  const queue: number[] = [];
  for (const n of hexNeighborIndices(hexIndex(enemy.c, enemy.r))) {
    if (!blocked[n]) {
      dist[n] = 0;
      queue.push(n);
    }
  }
  for (let qi = 0; qi < queue.length; qi++) {
    const cur = queue[qi];
    for (const n of hexNeighborIndices(cur)) {
      if (!blocked[n] && dist[n] < 0) {
        dist[n] = dist[cur] + 1;
        queue.push(n);
      }
    }
  }
  return dist;
}

/**
 * Reachable hex that brings the unit closest to the most attractive enemy (stack value, shooters
 * preferred, divided by the turns needed to reach it). Ground units measure real path distance
 * (falling back to hex distance when the enemy is walled off); fliers use hex distance. Returns
 * null when no move makes progress.
 */
function approachHex(ctx: AiCtx, reach: Map<number, number>): Hex | null {
  const { state, unit } = ctx;
  if (reach.size === 0 || ctx.enemies.length === 0) return null;
  const start = hexIndex(unit.c, unit.r);
  const speed = Math.max(1, effectiveStats(state, unit).speed);
  const blocked = unitHas(unit, 'flying') ? null : blockedHexes(state, unit.uid);

  let target: BattleUnit | null = null;
  let targetField: Int16Array | null = null;
  let bestPriority = -Infinity;
  for (const e of ctx.enemies) {
    let field: Int16Array | null = null;
    let dist: number;
    if (blocked) {
      field = distanceToEnemy(e, blocked);
      dist = field[start] >= 0 ? field[start] : Infinity;
    } else {
      dist = Math.max(0, hexDistance(unit, e) - 1);
    }
    const turns = Number.isFinite(dist) ? Math.max(1, Math.ceil(dist / speed)) : UNREACHABLE_TURNS;
    const priority = (stackWorth(e) * (isShooter(e) ? SHOOTER_TARGET_BONUS : 1)) / turns;
    if (priority > bestPriority) {
      bestPriority = priority;
      target = e;
      targetField = field;
    }
  }
  if (!target) return null;

  const enemy = target;
  const usePath = targetField !== null && targetField[start] >= 0;
  const remaining = (i: number): number => {
    if (usePath && targetField) return targetField[i] >= 0 ? targetField[i] : Infinity;
    return hexDistance(hexFromIndex(i), enemy);
  };
  let bestIdx = -1;
  let bestRemaining = remaining(start);
  let bestMove = 0;
  for (const [i, moveDist] of reach) {
    const r = remaining(i);
    if (r < bestRemaining || (bestIdx >= 0 && r === bestRemaining && moveDist < bestMove)) {
      bestIdx = i;
      bestRemaining = r;
      bestMove = moveDist;
    }
  }
  return bestIdx >= 0 ? hexFromIndex(bestIdx) : null;
}

function chooseUnitAction(ctx: AiCtx): BattleAction {
  const { state, unit } = ctx;
  if (canShoot(state, unit.uid)) {
    const target = bestShot(ctx);
    if (target) return { type: 'shoot', target: target.uid };
  }
  const reach = reachableHexes(state, unit.uid);
  const canWait = !unit.waited && !unit.moraleUsed;
  const attack = bestMeleeAttack(ctx, reach);
  if (attack) {
    if (attack.score > 0) return { type: 'attack', target: attack.target, from: attack.from };
    // Only losing trades: let others act first, then hold unless the side must force the issue.
    if (canWait) return { type: 'wait' };
    if (isAggressive(ctx)) return { type: 'attack', target: attack.target, from: attack.from };
    return { type: 'defend' };
  }
  // Nothing in reach. Waiting lets enemies walk into our reach (and gives us the first strike).
  if (canWait && enemiesYetToAct(ctx)) return { type: 'wait' };
  const to = approachHex(ctx, reach);
  if (to) return { type: 'move', to };
  return canWait ? { type: 'wait' } : { type: 'defend' };
}

// ----- Spells ---------------------------------------------------------------------------------

function isHighValue(ctx: AiCtx, u: BattleUnit): boolean {
  const group = u.side === ctx.side ? ctx.allies : ctx.enemies;
  const total = u.side === ctx.side ? ctx.allyValue : ctx.enemyValue;
  const worth = stackWorth(u);
  if (worth >= HIGH_VALUE_SHARE * total) return true;
  return group.every((o) => stackWorth(o) <= worth);
}

/** Refreshing an effect that still has 2+ rounds left is a waste. */
function hasFreshEffect(u: BattleUnit, id: BattleEffect['id']): boolean {
  const e = findEffect(u, id);
  return !!e && e.rounds >= 2;
}

function effectFor(hero: BattleHero, spell: SpellId): BattleEffect {
  return { id: spell, rounds: spellDuration(hero.power), value: SPELL_EFFECT_VALUE[spell] ?? 0 };
}

/** Estimated value (in creature-value units) of casting `spell` at `target`; 0 = not worth it. */
function evaluateSpell(ctx: AiCtx, hero: BattleHero, spell: SpellId, target: Hex): number {
  const { state, side } = ctx;
  const rounds = Math.min(BUFF_ROUNDS_CAP, spellDuration(hero.power));
  const u = unitAt(state, target);
  const ally = u && u.side === side ? u : null;
  const enemy = u && u.side !== side ? u : null;
  switch (spell) {
    case 'firebolt':
    case 'frost_lance': {
      if (!enemy) return 0;
      const hit = hitValue(state, enemy, spellDamage(hero, spell));
      return hit.kills >= 1 ? hit.value : 0;
    }
    case 'storm_chain': {
      if (!enemy) return 0;
      let value = 0;
      let kills = 0;
      for (const step of stormChainPlan(state, side, enemy, spellDamage(hero, spell))) {
        const hit = hitValue(state, step.unit, step.damage);
        value += hit.value;
        kills += hit.kills;
      }
      return kills >= 1 ? value : 0;
    }
    case 'starfall': {
      const damage = spellDamage(hero, spell);
      let value = 0;
      let kills = 0;
      for (const v of state.units) {
        if (v.count <= 0 || hexDistance(v, target) > STARFALL_RADIUS) continue;
        const hit = hitValue(state, v, damage);
        if (v.side === side) value -= FRIENDLY_FIRE_WEIGHT * hit.value;
        else {
          value += hit.value;
          kills += hit.kills;
        }
      }
      return kills >= 1 ? value : 0;
    }
    case 'valor':
    case 'fury': {
      if (!ally || !isHighValue(ctx, ally) || hasFreshEffect(ally, spell)) return 0;
      const before = bestOutgoing(state, ally, ctx.enemies);
      const after = withEffect(ally, effectFor(hero, spell), () => bestOutgoing(state, ally, ctx.enemies));
      return Math.max(0, after - before) * rounds;
    }
    case 'ironhide': {
      if (!ally || !isHighValue(ctx, ally) || hasFreshEffect(ally, spell)) return 0;
      const before = worstIncoming(state, ally, ctx.enemies);
      const after = withEffect(ally, effectFor(hero, spell), () => worstIncoming(state, ally, ctx.enemies));
      return Math.max(0, before - after) * rounds * DEFENSIVE_WEIGHT;
    }
    case 'swiftness': {
      // Worth it when the extra speed lets the active melee unit strike right now.
      if (!ally || ally.uid !== ctx.unit.uid || hasFreshEffect(ally, spell) || isShooter(ally)) return 0;
      if (meleeTargets(state, ally.uid).length > 0) return 0;
      const attack = withEffect(ally, effectFor(hero, spell), () => bestMeleeAttack(ctx, reachableHexes(state, ally.uid)));
      return attack && attack.score > 0 ? attack.score : 0;
    }
    case 'enfeeble': {
      if (!enemy || !isHighValue(ctx, enemy) || hasFreshEffect(enemy, spell)) return 0;
      const before = bestOutgoing(state, enemy, ctx.allies);
      const after = withEffect(enemy, effectFor(hero, spell), () => bestOutgoing(state, enemy, ctx.allies));
      return Math.max(0, before - after) * rounds;
    }
    case 'mire': {
      if (!enemy || !isHighValue(ctx, enemy) || hasFreshEffect(enemy, spell) || isShooter(enemy)) return 0;
      // Already engaged in melee: halving its speed changes little.
      if (ctx.allies.some((a) => hexDistance(a, enemy) === 1)) return 0;
      return bestOutgoing(state, enemy, ctx.allies) * MIRE_WEIGHT * Math.min(2, rounds);
    }
    case 'mending': {
      if (!ally) return 0;
      const hp = creatureHp(ally);
      const healed = Math.max(0, Math.min(ally.startCount * hp - unitTotalHp(ally), spellHealAmount(hero.power)));
      let value = (HEAL_WEIGHT * healed * creatureWorth(ally.creature)) / hp;
      const debuffs = MENDING_CLEARS.filter((id) => findEffect(ally, id)).length;
      if (debuffs > 0) value += debuffs * DEBUFF_REMOVAL_WEIGHT * bestOutgoing(state, ally, ctx.enemies);
      return value;
    }
    default:
      return 0;
  }
}

/** Starfall only matters near enemies: candidate hexes are those within its radius of one. */
function spellCandidates(ctx: AiCtx, spell: SpellId): Hex[] {
  if (spell !== 'starfall') return validTargets(ctx.state, ctx.side, spell);
  const seen = new Set<number>();
  for (const e of ctx.enemies) {
    const center = hexIndex(e.c, e.r);
    seen.add(center);
    for (const n of hexNeighborIndices(center)) seen.add(n);
  }
  return [...seen].sort((a, b) => a - b).map((i) => hexFromIndex(i));
}

function chooseSpell(ctx: AiCtx): BattleAction | null {
  const spells = castableSpells(ctx.state, ctx.side);
  const hero = ctx.state.sides[ctx.side].hero;
  if (spells.length === 0 || !hero) return null;
  let best: { spell: SpellId; target: Hex; value: number } | null = null;
  for (const spell of spells) {
    for (const target of spellCandidates(ctx, spell)) {
      const value = evaluateSpell(ctx, hero, spell, target);
      if (value > 0 && (!best || value > best.value)) best = { spell, target, value };
    }
  }
  return best ? { type: 'cast', spell: best.spell, target: best.target } : null;
}

// ----- Entry point -----------------------------------------------------------------------------

/**
 * One legal action for the active unit of `side`. If it is not that side's turn (or the battle is
 * over) nothing is legal and { type: 'defend' } is returned; callers should not ask then.
 */
export function chooseAIAction(state: BattleState, side: 0 | 1): BattleAction {
  const fallback: BattleAction = { type: 'defend' };
  const unit = activeUnit(state);
  if (!unit || unit.side !== side) return fallback;
  const ctx = makeCtx(state, side, unit);
  const spell = chooseSpell(ctx);
  if (spell && validateAction(state, side, spell) === null) return spell;
  const action = chooseUnitAction(ctx);
  if (validateAction(state, side, action) === null) return action;
  return fallback;
}
