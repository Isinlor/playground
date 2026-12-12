// =============================================================================
// Battle math (SPEC 2.8): effective unit stats, morale/luck, the per-strike
// damage formula, damage application and healing.
//
// Everything here is pure. The only randomness is the `Rng` passed in by the
// engine (which is seeded from and written back to BattleState.rng), so the
// same state + rng always produces the same numbers.
// =============================================================================
import { DEFEND_BONUS_PCT, LUCK_CHANCE_PER_POINT, RANGED_FAR_DISTANCE } from '../constants';
import { getCreature } from '../data/creatures';
import { skillValue } from '../data/skills';
import { spellBaseDamage } from '../data/spells';
import { hexDistance } from '../hex';
import type { Rng } from '../rng';
import type { AbilityId, BattleEffect, BattleHero, BattleState, BattleUnit, Hex, SpellId } from '../types';

// ----- Battle tunables that are not part of the shared constants -------------

/** Chance that a hit by a creature with `curse` curses the victim. */
export const CURSE_CHANCE = 0.3;
/** Rounds a curse lasts (ticks down at round end like spell effects). */
export const CURSE_ROUNDS = 2;
/** A cursed stack deals this much less damage (percent). Stored in BattleEffect.value. */
export const CURSE_DAMAGE_PCT = 30;
/** `charge`: bonus melee damage per hex moved during the current activation (percent). */
export const CHARGE_PCT_PER_HEX = 6;
/** `lifeDrain`: share of the melee damage actually dealt that heals the attacker (percent). */
export const LIFE_DRAIN_PCT = 50;
/** Shots at targets farther than RANGED_FAR_DISTANCE deal this share of damage (percent). */
export const FAR_SHOT_PCT = 50;
/** Ranged creatures fighting in melee deal this share of damage unless `noMeleePenalty` (percent). */
export const MELEE_PENALTY_PCT = 50;
/** Retaliation counter given each round to `unlimitedRetaliation` creatures. */
export const UNLIMITED_RETALIATIONS = 999;
/** Stacks larger than this roll LARGE_STACK_ROLLS dice and use their average. */
export const LARGE_STACK = 10;
const LARGE_STACK_ROLLS = 10;

const ATTACK_STEP = 0.05; // +5% per point of attack above defense
const MAX_ATTACK_MULT = 3.0;
const DEFENSE_STEP = 0.025; // -2.5% per point of defense above attack
const MIN_DEFENSE_MULT = 0.3;

/**
 * Damage results are floored. Products like 100 * 1.15 evaluate to 114.99999999999999 in
 * floating point, so a tiny epsilon is added before flooring to get the mathematically exact
 * result. (Deterministic either way; this just keeps the numbers "correct".)
 */
const FLOOR_EPSILON = 1e-6;

export function floorDamage(x: number): number {
  return Math.floor(x + FLOOR_EPSILON);
}

// ----- Small unit helpers ------------------------------------------------------

export function isAlive(unit: Pick<BattleUnit, 'count'>): boolean {
  return unit.count > 0;
}

export function unitHas(unit: Pick<BattleUnit, 'creature'>, ability: AbilityId): boolean {
  return getCreature(unit.creature).abilities.includes(ability);
}

/** Hit points of one creature of the unit's type. */
export function creatureHp(unit: Pick<BattleUnit, 'creature'>): number {
  return getCreature(unit.creature).hp;
}

/** Total remaining hit points of a stack. */
export function unitTotalHp(unit: Pick<BattleUnit, 'creature' | 'count' | 'hpTop'>): number {
  return unit.count > 0 ? (unit.count - 1) * creatureHp(unit) + unit.hpTop : 0;
}

export function findEffect(unit: Pick<BattleUnit, 'effects'>, id: BattleEffect['id']): BattleEffect | undefined {
  return unit.effects.find((e) => e.id === id);
}

export function hasEffect(unit: Pick<BattleUnit, 'effects'>, id: BattleEffect['id']): boolean {
  return unit.effects.some((e) => e.id === id);
}

/** Magnitude of an active effect (0 if absent). Effects never stack: casting again refreshes. */
export function effectValue(unit: Pick<BattleUnit, 'effects'>, id: BattleEffect['id']): number {
  const e = findEffect(unit, id);
  return e ? e.value : 0;
}

function clampInt(v: number, lo: number, hi: number): number {
  const n = Number.isFinite(v) ? Math.trunc(v) : 0;
  return Math.max(lo, Math.min(hi, n));
}

// ----- Morale & luck --------------------------------------------------------------

/** Side morale = hero morale clamped to -3..3; 0 without a hero and for neutral sides. */
export function sideMorale(state: BattleState, side: 0 | 1): number {
  const s = state.sides[side];
  if (!s.hero || s.playerId === null) return 0;
  return clampInt(s.hero.morale, -3, 3);
}

/** Morale that applies to one unit (undead creatures always have 0). */
export function unitMorale(state: BattleState, unit: BattleUnit): number {
  return unitHas(unit, 'undead') ? 0 : sideMorale(state, unit.side);
}

/** Side luck = hero luck clamped to 0..3; 0 without a hero and for neutral sides. */
export function sideLuck(state: BattleState, side: 0 | 1): number {
  const s = state.sides[side];
  if (!s.hero || s.playerId === null) return 0;
  return clampInt(s.hero.luck, 0, 3);
}

/** Probability that a strike by this side is lucky (double damage). */
export function luckChance(state: BattleState, side: 0 | 1): number {
  return LUCK_CHANCE_PER_POINT * sideLuck(state, side);
}

// ----- Effective stats ---------------------------------------------------------------

export interface EffectiveStats {
  attack: number;
  /** Includes the side's fortification bonus and, while the unit defends, the x1.3 (rounded up) bonus. */
  defense: number;
  speed: number;
  /** With Valor active the stack always deals maximum damage, so minDamage === maxDamage. */
  minDamage: number;
  maxDamage: number;
}

/** Defense of a defending unit: x(1 + DEFEND_BONUS_PCT%) rounded up (exact integer math). */
export function defendedDefense(defense: number): number {
  return Math.floor((defense * (100 + DEFEND_BONUS_PCT) + 99) / 100);
}

/**
 * Effective stats = creature base + hero attack/defense totals + spell effects
 * (Fury +att, Enfeeble -att, Ironhide +def, Swiftness +speed, then Mire reduces speed by its
 * percentage, floored) + side defenseBonus. Attack/defense never go below 0, speed below 1.
 */
export function effectiveStats(state: BattleState, unit: BattleUnit): EffectiveStats {
  const def = getCreature(unit.creature);
  const side = state.sides[unit.side];
  const hero = side.hero;
  const attack = Math.max(0, def.attack + (hero ? hero.attack : 0) + effectValue(unit, 'fury') - effectValue(unit, 'enfeeble'));
  let defense = Math.max(0, def.defense + (hero ? hero.defense : 0) + effectValue(unit, 'ironhide') + (side.defenseBonus || 0));
  if (unit.defending) defense = defendedDefense(defense);
  let speed = def.speed + effectValue(unit, 'swiftness');
  const mire = findEffect(unit, 'mire');
  if (mire) speed = Math.floor((speed * (100 - mire.value)) / 100);
  speed = Math.max(1, speed);
  const valor = hasEffect(unit, 'valor');
  return { attack, defense, speed, minDamage: valor ? def.maxDamage : def.minDamage, maxDamage: def.maxDamage };
}

// ----- Damage formula -------------------------------------------------------------------

/** Options describing one strike. Optional overrides let the AI / UI evaluate hypothetical strikes. */
export interface StrikeOptions {
  ranged: boolean;
  /** Retaliation strikes never get the charge bonus. */
  retaliation?: boolean;
  /** Hex the attacker strikes from (default: its current hex). Matters for the far-shot penalty. */
  fromHex?: Hex;
  /** Hexes moved during this activation before striking (default: unit.movedThisTurn). Matters for charge. */
  moved?: number;
  /** Attacker stack size (default: unit.count), e.g. a retaliation after losses. */
  count?: number;
}

/** Attack-vs-defense multiplier (steps 2 of the formula). */
export function attackDefenseMultiplier(attack: number, defense: number): number {
  if (attack >= defense) return Math.min(MAX_ATTACK_MULT, 1 + ATTACK_STEP * (attack - defense));
  return Math.max(MIN_DEFENSE_MULT, 1 - DEFENSE_STEP * (defense - attack));
}

/**
 * Every deterministic multiplier of a strike (formula steps 2-4): attack/defense, hero skills
 * (offense/archery of the attacker, armor of the target), far-shot and melee penalties, curse and
 * charge. Excludes the base roll and luck.
 */
export function strikeMultiplier(state: BattleState, attacker: BattleUnit, target: BattleUnit, o: StrikeOptions): number {
  const attack = effectiveStats(state, attacker).attack;
  const defense = effectiveStats(state, target).defense; // includes the defending bonus
  let mult = attackDefenseMultiplier(attack, defense);

  const attackerHero = state.sides[attacker.side].hero;
  const targetHero = state.sides[target.side].hero;
  if (attackerHero) mult *= 1 + skillValue(attackerHero.skills, o.ranged ? 'archery' : 'offense') / 100;
  if (targetHero) mult *= 1 - skillValue(targetHero.skills, 'armor') / 100;

  if (o.ranged) {
    const from = o.fromHex ?? attacker;
    if (hexDistance(from, target) > RANGED_FAR_DISTANCE) mult *= FAR_SHOT_PCT / 100;
  } else {
    const def = getCreature(attacker.creature);
    if (def.abilities.includes('ranged') && !def.abilities.includes('noMeleePenalty')) mult *= MELEE_PENALTY_PCT / 100;
    if (!o.retaliation && def.abilities.includes('charge')) {
      const moved = o.moved ?? attacker.movedThisTurn;
      mult *= 1 + (CHARGE_PCT_PER_HEX * Math.max(0, moved)) / 100;
    }
  }
  const curse = findEffect(attacker, 'curse');
  if (curse) mult *= 1 - curse.value / 100;
  return mult;
}

/**
 * Formula step 1: base damage = count x roll, where roll is one random int in [min,max] for
 * stacks of up to 10 creatures and the average of 10 rolls for larger stacks. Valor (min === max)
 * needs no roll.
 */
export function rollBaseDamage(state: BattleState, attacker: BattleUnit, count: number, rng: Rng): number {
  const { minDamage, maxDamage } = effectiveStats(state, attacker);
  if (minDamage >= maxDamage) return count * maxDamage;
  if (count <= LARGE_STACK) return count * rng.int(minDamage, maxDamage);
  let sum = 0;
  for (let i = 0; i < LARGE_STACK_ROLLS; i++) sum += rng.int(minDamage, maxDamage);
  return (count * sum) / LARGE_STACK_ROLLS;
}

export interface ComputeStrikeOptions {
  ranged: boolean;
  rng: Rng;
  /** Retaliation strikes never get the charge bonus. */
  retaliation?: boolean;
  /** Predetermined luck (breath splash reuses the luck roll of the main strike). */
  lucky?: boolean;
}

/**
 * One strike of `attacker` against `target` (SPEC 2.8 damage formula). Consumes rng for the base
 * roll (unless Valor) and then for luck (only when the side has luck > 0 and `lucky` is not given).
 */
export function computeStrikeDamage(
  state: BattleState,
  attacker: BattleUnit,
  target: BattleUnit,
  opts: ComputeStrikeOptions,
): { damage: number; lucky: boolean } {
  const base = rollBaseDamage(state, attacker, attacker.count, opts.rng);
  const mult = strikeMultiplier(state, attacker, target, { ranged: opts.ranged, retaliation: opts.retaliation });
  let lucky: boolean;
  if (opts.lucky !== undefined) {
    lucky = opts.lucky;
  } else {
    const p = luckChance(state, attacker.side);
    lucky = p > 0 && opts.rng.chance(p);
  }
  return { damage: Math.max(1, floorDamage(base * mult * (lucky ? 2 : 1))), lucky };
}

/** Damage bounds of a strike without luck (UI previews). */
export function strikeDamageRange(
  state: BattleState,
  attacker: BattleUnit,
  target: BattleUnit,
  o: StrikeOptions,
): { min: number; max: number } {
  const { minDamage, maxDamage } = effectiveStats(state, attacker);
  const count = o.count ?? attacker.count;
  const mult = strikeMultiplier(state, attacker, target, o);
  return {
    min: Math.max(1, floorDamage(count * minDamage * mult)),
    max: Math.max(1, floorDamage(count * maxDamage * mult)),
  };
}

/** Expected damage of a strike (average roll, expected luck). Used by the AI. */
export function expectedStrikeDamage(state: BattleState, attacker: BattleUnit, target: BattleUnit, o: StrikeOptions): number {
  const { minDamage, maxDamage } = effectiveStats(state, attacker);
  const count = o.count ?? attacker.count;
  if (count <= 0) return 0;
  const mult = strikeMultiplier(state, attacker, target, o);
  const luck = 1 + luckChance(state, attacker.side);
  return Math.max(1, floorDamage((count * (minDamage + maxDamage) * mult * luck) / 2));
}

// ----- Applying damage & healing ----------------------------------------------------------

export interface DamageSimulation {
  count: number;
  hpTop: number;
  kills: number;
  /** Hit points actually removed (capped by the stack's remaining hp). */
  removed: number;
}

/** Hit points per creature as a usable divisor (at least 1). */
function hpDivisor(hp: number): number {
  return hp >= 1 ? Math.floor(hp) : 1;
}

/**
 * Result of `damage` on a stack (count, hpTop) of creatures with `hp` each, without mutation:
 * total = (count-1)*hp + hpTop; remaining = total - damage; count' = ceil(remaining/hp);
 * hpTop' = remaining - (count'-1)*hp. Damage is whole hit points: fractions are floored and NaN or
 * negative damage removes nothing (so a bad input can never turn counts into NaN or fractions).
 */
export function simulateDamage(count: number, hpTop: number, hpPerCreature: number, damage: number): DamageSimulation {
  if (count <= 0) return { count: 0, hpTop: 0, kills: 0, removed: 0 };
  const hp = hpDivisor(hpPerCreature);
  const total = (count - 1) * hp + hpTop;
  const dmg = damage > 0 ? Math.floor(damage) : 0;
  if (dmg >= total) return { count: 0, hpTop: 0, kills: count, removed: total };
  const remaining = total - dmg;
  const newCount = Math.ceil(remaining / hp);
  return { count: newCount, hpTop: remaining - (newCount - 1) * hp, kills: count - newCount, removed: dmg };
}

/** Applies damage to a unit (mutates count/hpTop) and returns the number of creatures killed. */
export function applyDamage(unit: BattleUnit, damage: number, hpPerCreature: number): number {
  const r = simulateDamage(unit.count, unit.hpTop, hpPerCreature, damage);
  unit.count = r.count;
  unit.hpTop = r.hpTop;
  return r.kills;
}

/**
 * Heals a living stack by `amount` hp, reviving fallen creatures but never above startCount
 * creatures at full health. Mutates the unit; returns hp actually restored and creatures revived.
 * NaN or non-positive amounts heal nothing.
 */
export function healUnit(unit: BattleUnit, amount: number, hpPerCreature: number): { healed: number; revived: number } {
  if (unit.count <= 0 || !(amount > 0)) return { healed: 0, revived: 0 };
  const hp = hpDivisor(hpPerCreature);
  const total = (unit.count - 1) * hp + unit.hpTop;
  const cap = Math.max(unit.count, unit.startCount) * hp;
  const newTotal = Math.min(cap, total + Math.floor(amount));
  if (newTotal <= total) return { healed: 0, revived: 0 };
  const newCount = Math.ceil(newTotal / hp);
  const revived = newCount - unit.count;
  unit.count = newCount;
  unit.hpTop = newTotal - (newCount - 1) * hp;
  return { healed: newTotal - total, revived };
}

// ----- Spells -------------------------------------------------------------------------------

/** Damage of a damage spell cast by this hero: spellBaseDamage x (1 + spellDamagePct/100), floored. */
export function spellDamage(hero: Pick<BattleHero, 'power' | 'spellDamagePct'>, spell: SpellId): number {
  return floorDamage(spellBaseDamage(spell, hero.power) * (1 + (hero.spellDamagePct || 0) / 100));
}
