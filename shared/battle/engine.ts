// =============================================================================
// Battle engine (SPEC 2.8 / 3.5): a deterministic state machine over BattleState.
//
//  - createBattle() deploys both armies, places obstacles and starts round 1.
//  - applyAction() validates an action for the active unit's side, mutates the state, emits
//    BattleEvents and then advances automatically to the next unit's turn (new rounds, turn-start
//    regeneration, negative morale skips, effect expiry, battle end, max rounds). It never runs
//    the AI; the server asks chooseAIAction() (ai.ts) for auto-controlled sides.
//  - All randomness comes from BattleState.rng (an Rng is seeded from it per call and the new
//    state written back), so the same state + actions always replay to the same events.
//
// Turn order: at round start every living unit resets acted/waited/moraleUsed/retaliations.
// The queue is derived from the units' flags (not stored independently): units that have not
// acted yet act by effective speed (desc; ties: side 0, lower slot, lower uid), followed by
// units that waited (asc speed, same ties). It is recomputed after every action, so speed
// changes from Swiftness/Mire take effect within the round. state.queue[0] === state.active.
// =============================================================================
import { BATTLE_MAX_ROUNDS, MORALE_CHANCE_PER_POINT } from '../constants';
import { getCreature } from '../data/creatures';
import { SPELLS, SPELL_EFFECT_VALUE, spellDuration, spellHealAmount } from '../data/spells';
import { HEX_COUNT, areAdjacent, hexBehind, hexDistance, hexFromIndex, hexIndex, hexNeighbors, inBattleBounds } from '../hex';
import { Rng } from '../rng';
import { ARMY_SLOTS, BATTLE_COLS, BATTLE_ROWS } from '../types';
import type {
  Army, ArmyStack, BattleAction, BattleEffect, BattleEvent, BattleHero, BattleKind, BattleOutcome, BattleSide,
  BattleState, BattleUnit, Hex, SpellDef, SpellId, TerrainId,
} from '../types';
import {
  CURSE_CHANCE, CURSE_DAMAGE_PCT, CURSE_ROUNDS, LIFE_DRAIN_PCT, UNLIMITED_RETALIATIONS, applyDamage,
  computeStrikeDamage, creatureHp, effectiveStats, healUnit, simulateDamage, spellDamage, strikeDamageRange,
  unitHas, unitMorale, unitTotalHp, type StrikeOptions,
} from './damage';

// SPEC 3.5 lists effectiveStats under the engine; it lives in damage.ts to avoid an import cycle.
export { effectiveStats } from './damage';
export type { EffectiveStats } from './damage';

// ----- Public parameter types ------------------------------------------------------------

export interface SideInit {
  playerId: string | null;
  name: string;
  color: number;
  hero: BattleHero | null;
  army: Army;
  auto: boolean;
  defenseBonus?: number;
}

export interface CreateBattleParams {
  id: string;
  kind: BattleKind;
  seed: number;
  terrain: TerrainId;
  attacker: SideInit;
  defender: SideInit;
}

// ----- Field layout -----------------------------------------------------------------------

/** Deployment rows for N stacks (index N), assigned in army slot order. */
export const DEPLOY_ROWS: readonly (readonly number[])[] = [
  [], [5], [2, 8], [2, 5, 8], [0, 4, 6, 10], [0, 2, 5, 8, 10], [0, 2, 4, 6, 8, 10], [0, 2, 4, 5, 6, 8, 10],
];
/** Deployment column of side 0 (attacker) and side 1 (defender). */
export const DEPLOY_COLUMNS: readonly [number, number] = [0, BATTLE_COLS - 1];
export const OBSTACLE_MIN = 3;
export const OBSTACLE_MAX = 7;
export const OBSTACLE_MIN_COL = 2;
export const OBSTACLE_MAX_COL = BATTLE_COLS - 3;
const OBSTACLE_ATTEMPTS = 50;

/** Storm Chain hits the target plus up to this many more stacks. */
export const STORM_CHAIN_JUMPS = 3;
/** Starfall hits every stack within this hex radius of the target hex. */
export const STARFALL_RADIUS = 1;
/** Effects removed by Mending. */
export const MENDING_CLEARS: readonly BattleEffect['id'][] = ['mire', 'enfeeble', 'curse'];

/** Neighbor hex indices of every hex, in direction order (E, NE, NW, W, SW, SE). */
const NEIGHBORS: readonly (readonly number[])[] = (() => {
  const out: number[][] = [];
  for (let i = 0; i < HEX_COUNT; i++) out.push(hexNeighbors(hexFromIndex(i)).map((h) => hexIndex(h.c, h.r)));
  return out;
})();

/** In-bounds neighbor indices of a hex index (shared, do not mutate). */
export function hexNeighborIndices(index: number): readonly number[] {
  return NEIGHBORS[index] ?? [];
}

// ----- Lookups ---------------------------------------------------------------------------------

export function getUnit(state: BattleState, uid: number): BattleUnit | null {
  for (const u of state.units) if (u.uid === uid) return u;
  return null;
}

/** The unit whose turn it is (null when the battle is over). */
export function activeUnit(state: BattleState): BattleUnit | null {
  if (state.status !== 'active' || state.active === null) return null;
  const u = getUnit(state, state.active);
  return u && u.count > 0 ? u : null;
}

/** The living unit standing on a hex, if any. */
export function unitAt(state: BattleState, hex: Hex): BattleUnit | null {
  for (const u of state.units) if (u.count > 0 && u.c === hex.c && u.r === hex.r) return u;
  return null;
}

/** Runtime check for a well-formed in-bounds hex (actions come from the network). */
export function isBattleHex(value: unknown): value is Hex {
  if (typeof value !== 'object' || value === null) return false;
  const h = value as { c?: unknown; r?: unknown };
  return Number.isInteger(h.c) && Number.isInteger(h.r) && inBattleBounds(h.c as number, h.r as number);
}

function indexOf(h: Hex): number {
  return hexIndex(h.c, h.r);
}

function spellDef(spell: unknown): SpellDef | null {
  if (typeof spell !== 'string' || !Object.prototype.hasOwnProperty.call(SPELLS, spell)) return null;
  return SPELLS[spell as SpellId];
}

// ----- Movement ------------------------------------------------------------------------------

/** 1 for every hex holding an obstacle or a living unit (except `ignoreUid`). */
export function blockedHexes(state: BattleState, ignoreUid: number | null): Uint8Array {
  const blocked = new Uint8Array(HEX_COUNT);
  for (const o of state.obstacles) if (o >= 0 && o < HEX_COUNT) blocked[o] = 1;
  for (const u of state.units) if (u.count > 0 && u.uid !== ignoreUid) blocked[hexIndex(u.c, u.r)] = 1;
  return blocked;
}

/** Ground BFS from `start` through free hexes, up to `maxDist` steps. dist = -1 when unreached. */
function groundSearch(start: number, blocked: Uint8Array, maxDist: number): { dist: Int16Array; parent: Int16Array } {
  const dist = new Int16Array(HEX_COUNT).fill(-1);
  const parent = new Int16Array(HEX_COUNT).fill(-1);
  dist[start] = 0;
  const queue = [start];
  for (let qi = 0; qi < queue.length; qi++) {
    const cur = queue[qi];
    if (dist[cur] >= maxDist) continue;
    for (const n of NEIGHBORS[cur]) {
      if (blocked[n] || dist[n] >= 0) continue;
      dist[n] = dist[cur] + 1;
      parent[n] = cur;
      queue.push(n);
    }
  }
  return { dist, parent };
}

/**
 * Hexes the unit can move to this activation, mapped to their movement distance (excludes the
 * unit's own hex). Ground units: BFS through free hexes up to speed. Fliers: any free hex within
 * hex distance <= speed. Insertion order is ascending hex index.
 */
export function reachableHexes(state: BattleState, uid: number): Map<number, number> {
  const out = new Map<number, number>();
  const unit = getUnit(state, uid);
  if (!unit || unit.count <= 0) return out;
  const speed = effectiveStats(state, unit).speed;
  const start = hexIndex(unit.c, unit.r);
  const blocked = blockedHexes(state, unit.uid);
  if (unitHas(unit, 'flying')) {
    for (let i = 0; i < HEX_COUNT; i++) {
      if (i === start || blocked[i]) continue;
      const d = hexDistance(unit, hexFromIndex(i));
      if (d <= speed) out.set(i, d);
    }
    return out;
  }
  const { dist } = groundSearch(start, blocked, speed);
  for (let i = 0; i < HEX_COUNT; i++) if (dist[i] > 0) out.set(i, dist[i]);
  return out;
}

/**
 * Path the unit would take to `to`, including its start hex: every hex stepped for ground units,
 * [start, end] for fliers, [start] when `to` is the unit's own hex. Null if unreachable.
 */
export function movePath(state: BattleState, uid: number, to: Hex): Hex[] | null {
  const unit = getUnit(state, uid);
  if (!unit || unit.count <= 0 || !isBattleHex(to)) return null;
  const start = hexIndex(unit.c, unit.r);
  const target = indexOf(to);
  if (target === start) return [hexFromIndex(start)];
  const blocked = blockedHexes(state, unit.uid);
  if (blocked[target]) return null;
  const speed = effectiveStats(state, unit).speed;
  if (unitHas(unit, 'flying')) {
    return hexDistance(unit, to) <= speed ? [hexFromIndex(start), hexFromIndex(target)] : null;
  }
  const { dist, parent } = groundSearch(start, blocked, speed);
  if (dist[target] < 0) return null;
  const path: Hex[] = [];
  for (let cur = target; cur !== -1; cur = parent[cur]) path.push(hexFromIndex(cur));
  return path.reverse();
}

/** Hexes moved along a path (`movedThisTurn`): steps for ground units, hex distance for fliers. */
function pathLength(unit: BattleUnit, path: readonly Hex[]): number {
  if (path.length < 2) return 0;
  return unitHas(unit, 'flying') ? hexDistance(path[0], path[path.length - 1]) : path.length - 1;
}

interface AttackHexOption {
  idx: number;
  dist: number;
}

/**
 * Hexes from which `unit` can strike `target` this activation: its own hex if adjacent (distance
 * 0) plus reachable free hexes adjacent to the target. Sorted by movement distance, then index,
 * so the first entry is the auto-chosen hex.
 */
function attackHexOptions(state: BattleState, unit: BattleUnit, target: BattleUnit, reach?: Map<number, number>): AttackHexOption[] {
  const reachable = reach ?? reachableHexes(state, unit.uid);
  const start = hexIndex(unit.c, unit.r);
  const options: AttackHexOption[] = [];
  for (const n of NEIGHBORS[hexIndex(target.c, target.r)]) {
    if (n === start) options.push({ idx: n, dist: 0 });
    else {
      const d = reachable.get(n);
      if (d !== undefined) options.push({ idx: n, dist: d });
    }
  }
  options.sort((a, b) => a.dist - b.dist || a.idx - b.idx);
  return options;
}

/**
 * Enemies the unit can attack in melee this activation, by uid, each with the hexes it can strike
 * from (sorted by movement distance then index: `from[0]` is what an attack without `from` uses).
 */
export function meleeTargets(state: BattleState, uid: number): { target: number; from: Hex[] }[] {
  const unit = getUnit(state, uid);
  if (!unit || unit.count <= 0) return [];
  const reach = reachableHexes(state, uid);
  const out: { target: number; from: Hex[] }[] = [];
  for (const enemy of state.units) {
    if (enemy.count <= 0 || enemy.side === unit.side) continue;
    const options = attackHexOptions(state, unit, enemy, reach);
    if (options.length > 0) out.push({ target: enemy.uid, from: options.map((o) => hexFromIndex(o.idx)) });
  }
  return out;
}

function enemyAdjacent(state: BattleState, unit: BattleUnit): boolean {
  for (const u of state.units) {
    if (u.count > 0 && u.side !== unit.side && areAdjacent(u, unit)) return true;
  }
  return false;
}

/** A unit can shoot when it is a living ranged creature with shots left and no adjacent enemy. */
export function canShoot(state: BattleState, uid: number): boolean {
  const unit = getUnit(state, uid);
  if (!unit || unit.count <= 0 || unit.shots <= 0 || !unitHas(unit, 'ranged')) return false;
  return !enemyAdjacent(state, unit);
}

// ----- Spells: targeting --------------------------------------------------------------------

/**
 * Hexes a spell may target for `side` (ignores mana / turn / once-per-round): living enemy stacks
 * for 'enemy' spells, living allied stacks for 'ally' spells, every hex for 'hex' spells.
 */
export function validTargets(state: BattleState, side: 0 | 1, spell: SpellId): Hex[] {
  const def = spellDef(spell);
  if (!def || def.target === 'adventure') return [];
  if (def.target === 'hex') {
    const all: Hex[] = [];
    for (let i = 0; i < HEX_COUNT; i++) all.push(hexFromIndex(i));
    return all;
  }
  const out: Hex[] = [];
  for (const u of state.units) {
    if (u.count <= 0) continue;
    if (def.target === 'enemy' ? u.side !== side : u.side === side) out.push({ c: u.c, r: u.r });
  }
  return out.sort((a, b) => indexOf(a) - indexOf(b));
}

function isValidSpellTarget(state: BattleState, side: 0 | 1, def: SpellDef, target: Hex): boolean {
  if (def.target === 'hex') return true;
  if (def.target === 'adventure') return false;
  const u = unitAt(state, target);
  if (!u) return false;
  return def.target === 'enemy' ? u.side !== side : u.side === side;
}

/**
 * Spells the side's hero can cast right now: it is one of the side's units' turns, no spell was
 * cast by this side this round, the spell is known, is a battle spell, is affordable and has a target.
 */
export function castableSpells(state: BattleState, side: 0 | 1): SpellId[] {
  if (state.status !== 'active') return [];
  const sideState = state.sides[side];
  const hero = sideState?.hero;
  if (!hero || sideState.castThisRound) return [];
  const active = activeUnit(state);
  if (!active || active.side !== side) return [];
  const out: SpellId[] = [];
  for (const id of hero.spells) {
    const def = spellDef(id);
    if (!def || def.target === 'adventure' || out.includes(def.id) || hero.mana < def.mana) continue;
    if (validTargets(state, side, def.id).length > 0) out.push(def.id);
  }
  return out;
}

/**
 * Storm Chain plan: the target takes full damage, then up to STORM_CHAIN_JUMPS more distinct
 * enemy stacks, each the nearest remaining enemy (ties: lowest uid) to the previous one, for half
 * of the previous damage (floored; the chain stops at 0).
 */
export function stormChainPlan(state: BattleState, side: 0 | 1, first: BattleUnit, damage: number): { unit: BattleUnit; damage: number }[] {
  const plan: { unit: BattleUnit; damage: number }[] = [];
  const used = new Set<number>();
  let current: BattleUnit | null = first;
  let dmg = damage;
  while (current && dmg > 0 && plan.length <= STORM_CHAIN_JUMPS) {
    plan.push({ unit: current, damage: dmg });
    used.add(current.uid);
    let next: BattleUnit | null = null;
    let best = Infinity;
    for (const u of state.units) {
      if (u.count <= 0 || u.side === side || used.has(u.uid)) continue;
      const d = hexDistance(current, u);
      if (d < best) {
        best = d;
        next = u;
      }
    }
    current = next;
    dmg = Math.floor(dmg / 2);
  }
  return plan;
}

// ----- Validation ------------------------------------------------------------------------------

function resolveTarget(state: BattleState, unit: BattleUnit, uid: unknown): BattleUnit | string {
  if (typeof uid !== 'number' || !Number.isInteger(uid)) return 'Invalid target';
  const target = getUnit(state, uid);
  if (!target || target.count <= 0) return 'Invalid target';
  if (target.side === unit.side) return 'Cannot attack your own troops';
  return target;
}

function resolveAttack(state: BattleState, unit: BattleUnit, uid: unknown, from: unknown): { target: BattleUnit; from: Hex } | string {
  const target = resolveTarget(state, unit, uid);
  if (typeof target === 'string') return target;
  const options = attackHexOptions(state, unit, target);
  if (from !== undefined && from !== null) {
    if (!isBattleHex(from)) return 'Invalid hex';
    const idx = indexOf(from);
    if (!options.some((o) => o.idx === idx)) return 'Cannot attack from there';
    return { target, from: hexFromIndex(idx) };
  }
  if (options.length === 0) return 'Target is out of reach';
  return { target, from: hexFromIndex(options[0].idx) };
}

function resolveShot(state: BattleState, unit: BattleUnit, uid: unknown): BattleUnit | string {
  const target = resolveTarget(state, unit, uid);
  if (typeof target === 'string') return target;
  if (!unitHas(unit, 'ranged')) return 'This unit cannot shoot';
  if (unit.shots <= 0) return 'No shots left';
  if (enemyAdjacent(state, unit)) return 'Cannot shoot while an enemy is adjacent';
  return target;
}

function validateMove(state: BattleState, unit: BattleUnit, to: unknown): string | null {
  if (!isBattleHex(to)) return 'Invalid hex';
  if (to.c === unit.c && to.r === unit.r) return 'The unit is already there';
  if (!reachableHexes(state, unit.uid).has(indexOf(to))) return 'Cannot move there';
  return null;
}

function validateCast(state: BattleState, side: 0 | 1, spell: unknown, target: unknown): string | null {
  const sideState = state.sides[side];
  const hero = sideState.hero;
  if (!hero) return 'No hero to cast spells';
  const def = spellDef(spell);
  if (!def) return 'Unknown spell';
  if (def.target === 'adventure') return 'This spell cannot be cast in battle';
  if (!hero.spells.includes(def.id)) return 'Your hero does not know this spell';
  if (sideState.castThisRound) return 'A spell was already cast this round';
  if (hero.mana < def.mana) return 'Not enough mana';
  if (!isBattleHex(target)) return 'Choose a target for the spell';
  if (!isValidSpellTarget(state, side, def, target)) return 'Invalid spell target';
  return null;
}

/** Error message for an illegal action, or null if `side` may perform it now. */
export function validateAction(state: BattleState, side: 0 | 1, action: BattleAction): string | null {
  if (typeof action !== 'object' || action === null) return 'Invalid action';
  if (action.type === 'auto') return null; // handled by the server battle manager
  if (state.status !== 'active') return 'The battle is over';
  const unit = activeUnit(state);
  if (!unit || unit.side !== side) return 'Not your turn';
  switch (action.type) {
    case 'move':
      return validateMove(state, unit, action.to);
    case 'attack': {
      const r = resolveAttack(state, unit, action.target, action.from);
      return typeof r === 'string' ? r : null;
    }
    case 'shoot': {
      const r = resolveShot(state, unit, action.target);
      return typeof r === 'string' ? r : null;
    }
    case 'wait':
      // Once per round; not during a morale bonus action (moraleUsed is set when it is granted).
      return unit.waited || unit.moraleUsed ? 'This unit cannot wait again this round' : null;
    case 'defend':
      return null;
    case 'cast':
      return validateCast(state, side, action.spell, action.target);
    case 'retreat':
      return state.sides[side].hero ? null : 'Only a side led by a hero can retreat';
    default:
      return 'Unknown action';
  }
}

// ----- Turn flow -------------------------------------------------------------------------------

interface Ctx {
  state: BattleState;
  rng: Rng;
  events: BattleEvent[];
}

/** Units still to act this round (excluding `excludeUid`), in turn order. */
function pendingOrder(state: BattleState, excludeUid: number | null): BattleUnit[] {
  const fresh: { u: BattleUnit; speed: number }[] = [];
  const waited: { u: BattleUnit; speed: number }[] = [];
  for (const u of state.units) {
    if (u.count <= 0 || u.acted || u.uid === excludeUid) continue;
    (u.waited ? waited : fresh).push({ u, speed: effectiveStats(state, u).speed });
  }
  fresh.sort((a, b) => b.speed - a.speed || a.u.side - b.u.side || a.u.slot - b.u.slot || a.u.uid - b.u.uid);
  waited.sort((a, b) => a.speed - b.speed || a.u.side - b.u.side || a.u.slot - b.u.slot || a.u.uid - b.u.uid);
  return [...fresh, ...waited].map((x) => x.u);
}

function refreshQueue(state: BattleState): void {
  const active = activeUnit(state);
  const rest = pendingOrder(state, active ? active.uid : null).map((u) => u.uid);
  state.queue = active ? [active.uid, ...rest] : rest;
}

function startRound(ctx: Ctx): void {
  const { state } = ctx;
  state.round += 1;
  for (const side of state.sides) side.castThisRound = false;
  for (const u of state.units) {
    if (u.count <= 0) continue;
    u.acted = false;
    u.waited = false;
    u.moraleUsed = false;
    u.retaliations = unitHas(u, 'unlimitedRetaliation') ? UNLIMITED_RETALIATIONS : 1;
  }
  ctx.events.push({ type: 'round', round: state.round });
}

/** End of round: spell effects and curses tick down; expired ones are removed ('effectEnd'). */
function endRound(ctx: Ctx): void {
  for (const u of ctx.state.units) {
    if (u.count <= 0 || u.effects.length === 0) continue;
    const kept: BattleEffect[] = [];
    for (const e of u.effects) {
      e.rounds -= 1;
      if (e.rounds > 0) kept.push(e);
      else ctx.events.push({ type: 'effectEnd', uid: u.uid, effect: e.id });
    }
    u.effects = kept;
  }
}

function finishBattle(ctx: Ctx, winner: 0 | 1): void {
  const { state } = ctx;
  state.status = 'finished';
  state.winner = winner;
  state.active = null;
  state.queue = [];
  state.turnDeadline = null;
  ctx.events.push({ type: 'end', winner });
}

/** Ends the battle if a side has no living units (both wiped out at once: the defender wins). */
function checkBattleEnd(ctx: Ctx): boolean {
  const { state } = ctx;
  if (state.status !== 'active') return true;
  let alive0 = false;
  let alive1 = false;
  for (const u of state.units) {
    if (u.count <= 0) continue;
    if (u.side === 0) alive0 = true;
    else alive1 = true;
  }
  if (alive0 && alive1) return false;
  finishBattle(ctx, alive0 ? 0 : 1);
  return true;
}

/** `regenerate`: the top creature heals to full at the start of the unit's turn. */
function regenerate(ctx: Ctx, unit: BattleUnit): void {
  if (!unitHas(unit, 'regenerate')) return;
  const hp = creatureHp(unit);
  const amount = hp - unit.hpTop;
  if (amount <= 0) return;
  unit.hpTop = hp;
  ctx.events.push({ type: 'regen', uid: unit.uid, amount });
}

/**
 * Starts the next unit's turn, rolling over rounds as needed. A unit that waited resumes its turn
 * (no second regeneration / morale check). Negative morale may skip a fresh turn. Terminates:
 * every iteration starts a turn, consumes one (bad morale) or ends a round, and rounds are capped.
 */
function beginNextTurn(ctx: Ctx): void {
  const { state, rng, events } = ctx;
  for (let guard = 0; guard < 100_000; guard++) {
    if (state.status !== 'active') return;
    const next = pendingOrder(state, null)[0];
    if (!next) {
      if (state.round >= BATTLE_MAX_ROUNDS) {
        finishBattle(ctx, 1); // time is up: the defender holds
        return;
      }
      endRound(ctx);
      startRound(ctx);
      continue;
    }
    state.active = next.uid;
    events.push({ type: 'turn', uid: next.uid });
    if (!next.waited) {
      next.defending = false;
      next.movedThisTurn = 0;
      regenerate(ctx, next);
      const morale = unitMorale(state, next);
      if (morale < 0 && rng.chance(MORALE_CHANCE_PER_POINT * -morale)) {
        events.push({ type: 'morale', uid: next.uid, good: false });
        next.acted = true;
        state.active = null;
        continue;
      }
    }
    refreshQueue(state);
    return;
  }
  throw new Error('Battle turn order did not settle');
}

/**
 * Ends the active unit's turn. After an attack, shot or move (`tookAction`) positive morale may
 * grant one extra action this round: the same unit stays active ('morale' good + 'turn').
 */
function endTurn(ctx: Ctx, unit: BattleUnit, tookAction: boolean): void {
  const { state, rng, events } = ctx;
  if (checkBattleEnd(ctx)) return;
  if (tookAction && unit.count > 0 && !unit.moraleUsed) {
    const morale = unitMorale(state, unit);
    if (morale > 0 && rng.chance(MORALE_CHANCE_PER_POINT * morale)) {
      unit.moraleUsed = true;
      unit.movedThisTurn = 0; // a new activation: charge counts from here
      events.push({ type: 'morale', uid: unit.uid, good: true });
      events.push({ type: 'turn', uid: unit.uid });
      state.active = unit.uid;
      refreshQueue(state);
      return;
    }
  }
  unit.acted = true;
  state.active = null;
  beginNextTurn(ctx);
}

// ----- Combat resolution --------------------------------------------------------------------

/**
 * BattleOutcome.killedHp bookkeeping: `side` just killed `kills` creatures of `victim`. Only enemy
 * kills are credited (a stack lost to its own side's Starfall or breath is nobody's kill), and kills
 * stay credited if the victims are revived later. States without the running total (created before
 * it existed) are left alone: battleOutcome then falls back to net losses.
 */
function creditKills(state: BattleState, side: 0 | 1, victim: BattleUnit, kills: number): void {
  if (kills <= 0 || victim.side === side || !state.killedHp) return;
  state.killedHp[side] += kills * creatureHp(victim);
}

function killUnit(ctx: Ctx, unit: BattleUnit): void {
  unit.count = 0;
  unit.hpTop = 0;
  unit.effects = [];
  unit.defending = false;
  unit.retaliations = 0;
  ctx.events.push({ type: 'death', uid: unit.uid });
}

/** Adds an effect, or refreshes duration/value if the unit already has one with that id. */
function setEffect(unit: BattleUnit, effect: BattleEffect): void {
  const existing = unit.effects.find((e) => e.id === effect.id);
  if (existing) {
    existing.rounds = effect.rounds;
    existing.value = effect.value;
  } else {
    unit.effects.push({ ...effect });
  }
}

function removeEffect(unit: BattleUnit, id: BattleEffect['id']): boolean {
  const before = unit.effects.length;
  unit.effects = unit.effects.filter((e) => e.id !== id);
  return unit.effects.length !== before;
}

function relocate(ctx: Ctx, unit: BattleUnit, path: Hex[]): void {
  const end = path[path.length - 1];
  unit.movedThisTurn = pathLength(unit, path);
  unit.c = end.c;
  unit.r = end.r;
  ctx.events.push({ type: 'move', uid: unit.uid, path });
}

/** `curse`: 30% chance per hit that the (surviving) victim is cursed for 2 rounds. */
function tryCurse(ctx: Ctx, striker: BattleUnit, victim: BattleUnit): void {
  if (victim.count <= 0 || !unitHas(striker, 'curse')) return;
  if (!ctx.rng.chance(CURSE_CHANCE)) return;
  setEffect(victim, { id: 'curse', rounds: CURSE_ROUNDS, value: CURSE_DAMAGE_PCT });
  ctx.events.push({ type: 'effect', uid: victim.uid, effect: 'curse', rounds: CURSE_ROUNDS });
}

/**
 * `breath`: the unit on the hex behind the victim (seen from the striker), of either side, takes
 * the same kind of strike with its own damage roll (the main strike's luck applies).
 */
function breathSplash(ctx: Ctx, striker: BattleUnit, victim: BattleUnit, retaliation: boolean, lucky: boolean): void {
  const behind = hexBehind(striker, victim);
  if (!behind) return;
  const other = unitAt(ctx.state, behind);
  if (!other || other.uid === striker.uid || other.uid === victim.uid) return;
  const { damage } = computeStrikeDamage(ctx.state, striker, other, { ranged: false, rng: ctx.rng, retaliation, lucky });
  const kills = applyDamage(other, damage, creatureHp(other));
  creditKills(ctx.state, striker.side, other, kills);
  ctx.events.push({ type: 'splash', uid: striker.uid, target: other.uid, damage, kills });
  if (other.count <= 0) killUnit(ctx, other);
}

/** One melee strike (initial attack, retaliation or second strike) with all on-hit abilities. */
function meleeStrike(ctx: Ctx, striker: BattleUnit, victim: BattleUnit, retaliation: boolean): void {
  const { state, rng, events } = ctx;
  const { damage, lucky } = computeStrikeDamage(state, striker, victim, { ranged: false, rng, retaliation });
  const hpBefore = unitTotalHp(victim);
  const kills = applyDamage(victim, damage, creatureHp(victim));
  creditKills(state, striker.side, victim, kills);
  const dealt = hpBefore - unitTotalHp(victim);
  events.push({ type: 'attack', uid: striker.uid, target: victim.uid, damage, kills, retaliation, lucky });
  if (victim.count <= 0) killUnit(ctx, victim);
  if (unitHas(striker, 'breath')) breathSplash(ctx, striker, victim, retaliation, lucky);
  if (unitHas(striker, 'lifeDrain') && dealt > 0 && striker.count > 0) {
    // Heals 50% of the hp actually removed from the victim; may revive up to startCount.
    const r = healUnit(striker, Math.floor((dealt * LIFE_DRAIN_PCT) / 100), creatureHp(striker));
    if (r.healed > 0) events.push({ type: 'drain', uid: striker.uid, amount: r.healed, revived: r.revived });
  }
  tryCurse(ctx, striker, victim);
}

function doMove(ctx: Ctx, unit: BattleUnit, to: Hex): void {
  const path = movePath(ctx.state, unit.uid, to);
  if (!path || path.length < 2) throw new Error('Cannot move there');
  relocate(ctx, unit, path);
  endTurn(ctx, unit, true);
}

/**
 * Melee attack: move to `from` if needed, strike; the target retaliates once if it survives, has
 * retaliations left and the attacker lacks noRetaliation; doubleStrike strikes again afterwards.
 */
function doAttack(ctx: Ctx, unit: BattleUnit, target: BattleUnit, from: Hex): void {
  if (from.c !== unit.c || from.r !== unit.r) {
    const path = movePath(ctx.state, unit.uid, from);
    if (!path) throw new Error('Target is out of reach');
    relocate(ctx, unit, path);
  }
  meleeStrike(ctx, unit, target, false);
  if (target.count > 0 && unit.count > 0 && target.retaliations > 0 && !unitHas(unit, 'noRetaliation')) {
    target.retaliations -= 1;
    meleeStrike(ctx, target, unit, true);
  }
  if (unitHas(unit, 'doubleStrike') && unit.count > 0 && target.count > 0) {
    meleeStrike(ctx, unit, target, false);
  }
  endTurn(ctx, unit, true);
}

function doShoot(ctx: Ctx, unit: BattleUnit, target: BattleUnit): void {
  const { damage, lucky } = computeStrikeDamage(ctx.state, unit, target, { ranged: true, rng: ctx.rng });
  const kills = applyDamage(target, damage, creatureHp(target));
  creditKills(ctx.state, unit.side, target, kills);
  unit.shots -= 1;
  ctx.events.push({ type: 'shoot', uid: unit.uid, target: target.uid, damage, kills, lucky });
  if (target.count <= 0) killUnit(ctx, target);
  tryCurse(ctx, unit, target);
  endTurn(ctx, unit, true);
}

function doWait(ctx: Ctx, unit: BattleUnit): void {
  unit.waited = true;
  ctx.events.push({ type: 'wait', uid: unit.uid });
  ctx.state.active = null;
  beginNextTurn(ctx);
}

function doDefend(ctx: Ctx, unit: BattleUnit): void {
  unit.defending = true; // x1.3 defense until the unit's next turn starts
  ctx.events.push({ type: 'defend', uid: unit.uid });
  endTurn(ctx, unit, false);
}

function spellHit(ctx: Ctx, casterSide: 0 | 1, unit: BattleUnit, damage: number): void {
  const kills = applyDamage(unit, damage, creatureHp(unit));
  creditKills(ctx.state, casterSide, unit, kills);
  ctx.events.push({ type: 'spellDamage', uid: unit.uid, damage, kills });
  if (unit.count <= 0) killUnit(ctx, unit);
}

/** Casting does not end the turn (unless the active unit dies, e.g. caught in its own Starfall). */
function doCast(ctx: Ctx, side: 0 | 1, spell: SpellId, target: Hex): void {
  const { state, events } = ctx;
  const sideState = state.sides[side];
  const hero = sideState.hero as BattleHero;
  hero.mana -= SPELLS[spell].mana;
  sideState.castThisRound = true;
  const at: Hex = { c: target.c, r: target.r };
  const cast = (targets: number[]): void => {
    events.push({ type: 'cast', side, spell, target: at, targets });
  };
  switch (spell) {
    case 'firebolt':
    case 'frost_lance': {
      const u = unitAt(state, target) as BattleUnit;
      cast([u.uid]);
      spellHit(ctx, side, u, spellDamage(hero, spell));
      break;
    }
    case 'storm_chain': {
      const plan = stormChainPlan(state, side, unitAt(state, target) as BattleUnit, spellDamage(hero, spell));
      cast(plan.map((p) => p.unit.uid));
      for (const step of plan) spellHit(ctx, side, step.unit, step.damage);
      break;
    }
    case 'starfall': {
      const hit = state.units.filter((u) => u.count > 0 && hexDistance(u, target) <= STARFALL_RADIUS);
      cast(hit.map((u) => u.uid));
      const damage = spellDamage(hero, spell);
      for (const u of hit) spellHit(ctx, side, u, damage);
      break;
    }
    case 'mending': {
      const u = unitAt(state, target) as BattleUnit;
      cast([u.uid]);
      const r = healUnit(u, spellHealAmount(hero.power), creatureHp(u));
      if (r.healed > 0) events.push({ type: 'heal', uid: u.uid, amount: r.healed, revived: r.revived });
      for (const id of MENDING_CLEARS) {
        if (removeEffect(u, id)) events.push({ type: 'effectEnd', uid: u.uid, effect: id });
      }
      break;
    }
    case 'valor':
    case 'ironhide':
    case 'swiftness':
    case 'fury':
    case 'mire':
    case 'enfeeble': {
      const u = unitAt(state, target) as BattleUnit;
      cast([u.uid]);
      const rounds = spellDuration(hero.power);
      setEffect(u, { id: spell, rounds, value: SPELL_EFFECT_VALUE[spell] ?? 0 });
      events.push({ type: 'effect', uid: u.uid, effect: spell, rounds });
      break;
    }
    default:
      throw new Error('This spell cannot be cast in battle');
  }
  if (checkBattleEnd(ctx)) return;
  if (!activeUnit(state)) {
    state.active = null;
    beginNextTurn(ctx);
    return;
  }
  refreshQueue(state); // speeds may have changed (Swiftness / Mire) and units may have died
}

function doRetreat(ctx: Ctx, side: 0 | 1): void {
  ctx.state.retreated = side;
  ctx.events.push({ type: 'retreat', side });
  finishBattle(ctx, side === 0 ? 1 : 0);
}

/**
 * Validates (throws Error with the validateAction message), applies the action for `side`,
 * and advances to the next turn. Returns the events in order. 'auto' is a no-op returning [].
 */
export function applyAction(state: BattleState, side: 0 | 1, action: BattleAction): BattleEvent[] {
  const error = validateAction(state, side, action);
  if (error) throw new Error(error);
  if (action.type === 'auto') return [];
  const ctx: Ctx = { state, rng: new Rng(state.rng), events: [] };
  const unit = activeUnit(state) as BattleUnit;
  switch (action.type) {
    case 'move':
      doMove(ctx, unit, action.to);
      break;
    case 'attack': {
      const r = resolveAttack(state, unit, action.target, action.from) as { target: BattleUnit; from: Hex };
      doAttack(ctx, unit, r.target, r.from);
      break;
    }
    case 'shoot':
      doShoot(ctx, unit, resolveShot(state, unit, action.target) as BattleUnit);
      break;
    case 'wait':
      doWait(ctx, unit);
      break;
    case 'defend':
      doDefend(ctx, unit);
      break;
    case 'cast':
      doCast(ctx, side, action.spell, action.target as Hex);
      break;
    case 'retreat':
      doRetreat(ctx, side);
      break;
  }
  state.rng = ctx.rng.state;
  return ctx.events;
}

// ----- Battle creation ----------------------------------------------------------------------

function deployUnits(armies: readonly [Army, Army]): BattleUnit[] {
  const units: BattleUnit[] = [];
  let uid = 1;
  for (const side of [0, 1] as const) {
    const army = armies[side] ?? [];
    const stacks: { slot: number; stack: ArmyStack; count: number }[] = [];
    for (let slot = 0; slot < Math.min(ARMY_SLOTS, army.length); slot++) {
      const stack = army[slot];
      const count = stack && Number.isFinite(stack.count) ? Math.floor(stack.count) : 0;
      if (stack && count > 0) stacks.push({ slot, stack, count });
    }
    const rows = DEPLOY_ROWS[stacks.length];
    stacks.forEach(({ slot, stack, count }, i) => {
      const def = getCreature(stack.creature);
      units.push({
        uid: uid++, side, creature: def.id, count, startCount: count, hpTop: def.hp,
        c: DEPLOY_COLUMNS[side], r: rows[i], retaliations: 0, shots: def.shots,
        acted: false, waited: false, defending: false, moraleUsed: false, movedThisTurn: 0, effects: [], slot,
      });
    });
  }
  return units;
}

/** True when every hex of both deployment columns is connected through obstacle-free hexes. */
export function deploymentConnected(obstacles: readonly number[]): boolean {
  const blocked = new Uint8Array(HEX_COUNT);
  for (const o of obstacles) if (o >= 0 && o < HEX_COUNT) blocked[o] = 1;
  const start = hexIndex(DEPLOY_COLUMNS[0], 0);
  if (blocked[start]) return false;
  const seen = new Uint8Array(HEX_COUNT);
  seen[start] = 1;
  const queue = [start];
  for (let qi = 0; qi < queue.length; qi++) {
    for (const n of NEIGHBORS[queue[qi]]) {
      if (!blocked[n] && !seen[n]) {
        seen[n] = 1;
        queue.push(n);
      }
    }
  }
  for (let r = 0; r < BATTLE_ROWS; r++) {
    for (const c of DEPLOY_COLUMNS) if (!seen[hexIndex(c, r)]) return false;
  }
  return true;
}

/** rng.int(3,7) obstacles in columns 2..12, never on units; re-rolled until deployment stays connected. */
function placeObstacles(units: readonly BattleUnit[], rng: Rng): number[] {
  const occupied = new Set(units.map((u) => hexIndex(u.c, u.r)));
  const count = rng.int(OBSTACLE_MIN, OBSTACLE_MAX);
  for (let attempt = 0; attempt < OBSTACLE_ATTEMPTS; attempt++) {
    const chosen = new Set<number>();
    while (chosen.size < count) {
      const idx = hexIndex(rng.int(OBSTACLE_MIN_COL, OBSTACLE_MAX_COL), rng.int(0, BATTLE_ROWS - 1));
      if (!occupied.has(idx)) chosen.add(idx);
    }
    const list = [...chosen].sort((a, b) => a - b);
    if (deploymentConnected(list)) return list;
  }
  return []; // practically unreachable with at most 7 obstacles on an 11-row field
}

function finiteOr(value: unknown, fallback: number): number {
  return typeof value === 'number' && Number.isFinite(value) ? value : fallback;
}

/**
 * The battle's own copy of a hero (spending mana must not touch the caller's record). Hero records come
 * from server code, but a missing or NaN number would silently corrupt the battle (NaN mana passes every
 * "enough mana?" check, NaN attack turns stack counts into NaN), so non-finite numbers become 0.
 */
function copyHero(h: BattleHero): BattleHero {
  return {
    ...h,
    level: finiteOr(h.level, 1),
    attack: finiteOr(h.attack, 0),
    defense: finiteOr(h.defense, 0),
    power: finiteOr(h.power, 0),
    knowledge: finiteOr(h.knowledge, 0),
    mana: Math.max(0, finiteOr(h.mana, 0)),
    morale: finiteOr(h.morale, 0),
    luck: finiteOr(h.luck, 0),
    spellDamagePct: finiteOr(h.spellDamagePct, 0),
    spells: Array.isArray(h.spells) ? [...h.spells] : [],
    skills: Array.isArray(h.skills) ? h.skills.filter((s) => s && typeof s === 'object').map((s) => ({ ...s })) : [],
  };
}

function makeSide(init: SideInit): BattleSide {
  const hero = init.hero ? copyHero(init.hero) : null;
  return {
    playerId: init.playerId,
    name: init.name,
    color: init.color,
    hero,
    castThisRound: false,
    auto: init.auto,
    defenseBonus: Number.isFinite(init.defenseBonus) ? Math.floor(init.defenseBonus as number) : 0,
  };
}

/**
 * Creates a battle: one unit per non-empty army slot (uids 1.., attacker first, slot kept),
 * deployed in columns 0 / 14 by DEPLOY_ROWS, obstacles placed, round 1 started. Returns the
 * opening events ('round', the first 'turn', any regen / bad-morale skips).
 */
export function createBattle(p: CreateBattleParams): { state: BattleState; events: BattleEvent[] } {
  const rng = new Rng(p.seed);
  const units = deployUnits([p.attacker.army, p.defender.army]);
  const state: BattleState = {
    id: p.id,
    kind: p.kind,
    seed: p.seed,
    rng: rng.state,
    round: 0,
    terrain: p.terrain,
    obstacles: [],
    units,
    sides: [makeSide(p.attacker), makeSide(p.defender)],
    queue: [],
    active: null,
    status: 'active',
    winner: null,
    retreated: null,
    turnDeadline: null,
    killedHp: [0, 0],
  };
  state.obstacles = placeObstacles(units, rng);
  const ctx: Ctx = { state, rng, events: [] };
  if (!checkBattleEnd(ctx)) {
    startRound(ctx);
    beginNextTurn(ctx);
  }
  state.rng = rng.state;
  return { state, events: ctx.events };
}

// ----- Outcome & previews -------------------------------------------------------------------

function emptyArmy(): Army {
  return Array.from({ length: ARMY_SLOTS }, () => null);
}

function addStack(list: ArmyStack[], creature: string, count: number): void {
  const existing = list.find((s) => s.creature === creature);
  if (existing) existing.count += count;
  else list.push({ creature, count });
}

/** The engine's running kill totals, if the state carries a well-formed pair. */
function trackedKills(state: BattleState): [number, number] | null {
  const k = state.killedHp;
  if (!Array.isArray(k) || k.length !== 2 || !k.every((v) => Number.isFinite(v))) return null;
  return [k[0], k[1]];
}

/**
 * Result of a finished battle. survivors: living stacks back in their original army slots
 * (length ARMY_SLOTS, null = empty). losses: creatures lost per side, aggregated by creature id
 * (startCount - count, so revived creatures are not losses). killedHp[s]: total hp of the ENEMY
 * creatures side s killed (melee, retaliation, shots, breath splash, spells), as tracked by the
 * engine in state.killedHp: friendly fire is nobody's kill, and kills stay counted when the victims
 * are revived later. States without that running total fall back to the other side's net losses.
 */
export function battleOutcome(state: BattleState): BattleOutcome {
  if (state.status !== 'finished' || state.winner === null) throw new Error('The battle is not finished');
  const survivors: [Army, Army] = [emptyArmy(), emptyArmy()];
  const losses: [ArmyStack[], ArmyStack[]] = [[], []];
  const tracked = trackedKills(state);
  const killedHp: [number, number] = tracked ?? [0, 0];
  for (const u of state.units) {
    if (u.count > 0 && u.slot >= 0 && u.slot < ARMY_SLOTS) {
      const existing = survivors[u.side][u.slot];
      if (existing && existing.creature === u.creature) existing.count += u.count;
      else survivors[u.side][u.slot] = { creature: u.creature, count: u.count };
    }
    const lost = Math.max(0, u.startCount - Math.max(0, u.count));
    if (lost > 0) {
      addStack(losses[u.side], u.creature, lost);
      if (!tracked) killedHp[u.side === 0 ? 1 : 0] += lost * creatureHp(u);
    }
  }
  return { winner: state.winner, retreated: state.retreated, survivors, losses, killedHp };
}

/**
 * Damage preview for the UI (does not consume rng): min/max damage of one strike without luck and
 * the resulting kill range. For melee, `from` (or the auto-chosen attack hex when not adjacent)
 * determines the charge bonus. Retaliation and second strikes are not included.
 */
export function estimateDamage(
  state: BattleState,
  attackerUid: number,
  targetUid: number,
  ranged: boolean,
  from?: Hex,
): { min: number; max: number; kills: [number, number] } {
  const attacker = getUnit(state, attackerUid);
  const target = getUnit(state, targetUid);
  if (!attacker || !target || attacker.count <= 0 || target.count <= 0) return { min: 0, max: 0, kills: [0, 0] };
  const opts: StrikeOptions = { ranged };
  if (!ranged) {
    // A strike from where the unit stands gets no charge bonus. (movedThisTurn may still hold the hexes
    // of an earlier activation; the engine resets it when the unit's turn starts.)
    opts.moved = 0;
    let strikeHex: Hex | null = null;
    if (from && isBattleHex(from)) strikeHex = from;
    else if (!areAdjacent(attacker, target)) {
      const options = attackHexOptions(state, attacker, target);
      if (options.length > 0) strikeHex = hexFromIndex(options[0].idx);
    }
    if (strikeHex && (strikeHex.c !== attacker.c || strikeHex.r !== attacker.r)) {
      const path = movePath(state, attacker.uid, strikeHex);
      if (path) {
        opts.fromHex = strikeHex;
        opts.moved = pathLength(attacker, path);
      }
    }
  }
  const { min, max } = strikeDamageRange(state, attacker, target, opts);
  const hp = creatureHp(target);
  return {
    min,
    max,
    kills: [simulateDamage(target.count, target.hpTop, hp, min).kills, simulateDamage(target.count, target.hpTop, hp, max).kills],
  };
}
