// Battle spells (SPEC 2.8 "Spells"): damage spells, Storm Chain, Starfall friendly fire, buffs and
// debuffs with durations ticking at round end, Mending (revive cap, cleansing), casting rules.
import { describe, expect, it } from 'vitest';
import { effectiveStats } from '../../shared/battle/damage';
import { activeUnit, applyAction, castableSpells, createBattle, validTargets, validateAction } from '../../shared/battle/engine';
import { spellDuration } from '../../shared/data/spells';
import { hexDistance, hexIndex } from '../../shared/hex';
import type { Army, ArmyStack, BattleAction, BattleEvent, BattleHero, BattleState, BattleUnit, SpellId } from '../../shared/types';

// ----- fixtures --------------------------------------------------------------------------

function army(...stacks: (ArmyStack | null)[]): Army {
  const a: Army = [null, null, null, null, null, null, null];
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

function hero(overrides: Partial<BattleHero> = {}): BattleHero {
  return {
    id: 'h', name: 'Test Hero', faction: 'covenant', heroClass: 'ash_sorcerer', portrait: 1, level: 1,
    attack: 0, defense: 0, power: 0, knowledge: 0, mana: 50, spells: [], skills: [], morale: 0, luck: 0,
    spellDamagePct: 0, ...overrides,
  };
}

function caster(spells: SpellId[], overrides: Partial<BattleHero> = {}): BattleHero {
  return hero({ spells, ...overrides });
}

interface SideSpec { army: Army; hero?: BattleHero | null }

function battle(attacker: SideSpec, defender: SideSpec, seed = 3): BattleState {
  const side = (s: SideSpec, name: string, id: string) => ({ playerId: id, name, color: 0, hero: s.hero ?? null, army: s.army, auto: false });
  return createBattle({ id: 'b', kind: 'hero', seed, terrain: 'grass', attacker: side(attacker, 'A', 'p1'), defender: side(defender, 'D', 'p2') }).state;
}

const stack = (creature: string, count: number): ArmyStack => ({ creature, count });

function unit(state: BattleState, uid: number): BattleUnit {
  const u = state.units.find((x) => x.uid === uid);
  if (!u) throw new Error(`no unit ${uid}`);
  return u;
}

function arrange(state: BattleState, positions: Record<number, [number, number]>): void {
  state.obstacles = [];
  for (const [uid, [c, r]] of Object.entries(positions)) {
    unit(state, Number(uid)).c = c;
    unit(state, Number(uid)).r = r;
  }
}

function act(state: BattleState, action: BattleAction): BattleEvent[] {
  const u = activeUnit(state);
  if (!u) throw new Error('no active unit');
  return applyAction(state, u.side, action);
}

function castAt(state: BattleState, spell: SpellId, u: BattleUnit): BattleEvent[] {
  return act(state, { type: 'cast', spell, target: { c: u.c, r: u.r } });
}

function ofType<T extends BattleEvent['type']>(events: BattleEvent[], type: T): Extract<BattleEvent, { type: T }>[] {
  return events.filter((e): e is Extract<BattleEvent, { type: T }> => e.type === type);
}

/** Passes turns (everyone defends) until the battle reaches `round`; returns the events. */
function defendUntilRound(state: BattleState, round: number): BattleEvent[] {
  const all: BattleEvent[] = [];
  let guard = 0;
  while (state.round < round && state.status === 'active' && guard++ < 500) all.push(...act(state, { type: 'defend' }));
  return all;
}

// ----- damage spells -------------------------------------------------------------------------

describe('damage spells', () => {
  it('firebolt deals (15 + 10 x power) x (1 + spell damage %), ignoring defense, without ending the turn', () => {
    const state = battle(
      { army: army(stack('militia', 5)), hero: caster(['firebolt'], { power: 3, spellDamagePct: 20, mana: 20 }) },
      { army: army(stack('militia', 10)), hero: hero({ defense: 40, skills: [{ id: 'armor', level: 3 }] }) },
    );
    expect(state.active).toBe(1);
    unit(state, 2).defending = true;
    const ev = act(state, { type: 'cast', spell: 'firebolt', target: { c: 14, r: 5 } });
    expect(ev).toEqual([
      { type: 'cast', side: 0, spell: 'firebolt', target: { c: 14, r: 5 }, targets: [2] },
      { type: 'spellDamage', uid: 2, damage: 54, kills: 5 },
    ]);
    expect([unit(state, 2).count, unit(state, 2).hpTop]).toEqual([5, 6]);
    expect(state.sides[0].hero?.mana).toBe(15);
    expect(state.sides[0].castThisRound).toBe(true);
    expect(state.active).toBe(1); // still the caster's unit's turn
    expect(state.queue[0]).toBe(1);
    expect(validateAction(state, 0, { type: 'cast', spell: 'firebolt', target: { c: 14, r: 5 } })).toBe('A spell was already cast this round');
    // the next round allows another cast
    defendUntilRound(state, 2);
    while (activeUnit(state)?.side !== 0) act(state, { type: 'defend' });
    expect(validateAction(state, 0, { type: 'cast', spell: 'firebolt', target: { c: 14, r: 5 } })).toBeNull();
  });

  it('frost lance deals 25 + 15 x power', () => {
    const state = battle({ army: army(stack('militia', 5)), hero: caster(['frost_lance'], { power: 2 }) }, { army: army(stack('oakheart', 2)) });
    const ev = act(state, { type: 'cast', spell: 'frost_lance', target: { c: 14, r: 5 } });
    expect(ofType(ev, 'spellDamage')).toEqual([{ type: 'spellDamage', uid: 2, damage: 55, kills: 0 }]);
    expect(unit(state, 2).hpTop).toBe(65);
  });

  it('storm chain arcs to the nearest remaining enemy, halving each jump, never to allies', () => {
    // uids: 1 militia (caster side) | 2..6 oakhearts A..E
    const state = battle(
      { army: army(stack('militia', 5)), hero: caster(['storm_chain'], { power: 1 }) },
      { army: army(stack('oakheart', 3), stack('oakheart', 3), stack('oakheart', 3), stack('oakheart', 3), stack('oakheart', 3)) },
    );
    arrange(state, { 1: [7, 5], 2: [8, 5], 3: [9, 5], 4: [11, 5], 5: [14, 5], 6: [14, 0] });
    expect(hexDistance({ c: 9, r: 5 }, { c: 14, r: 0 })).toBeGreaterThan(2);
    expect(hexDistance({ c: 11, r: 5 }, { c: 14, r: 0 })).toBeGreaterThan(3);
    expect(state.active).toBe(1);
    const ev = castAt(state, 'storm_chain', unit(state, 2));
    expect(ofType(ev, 'cast')[0].targets).toEqual([2, 3, 4, 5]);
    expect(ofType(ev, 'spellDamage').map((e) => [e.uid, e.damage])).toEqual([[2, 50], [3, 25], [4, 12], [5, 6]]);
    expect(unit(state, 6).hpTop).toBe(120);
    expect(unit(state, 1).count).toBe(5);
  });

  it('starfall hits every stack within radius 1 of the target hex, friend or foe', () => {
    // uids: 1, 2 militia (caster side) | 3, 4, 5 militia
    const state = battle(
      { army: army(stack('militia', 10), stack('militia', 10)), hero: caster(['starfall'], { power: 1 }) },
      { army: army(stack('militia', 10), stack('militia', 10), stack('militia', 10)) },
    );
    arrange(state, { 1: [0, 0], 2: [6, 5], 3: [7, 5], 4: [8, 5], 5: [9, 5] });
    const ev = act(state, { type: 'cast', spell: 'starfall', target: { c: 7, r: 5 } });
    expect(ofType(ev, 'cast')[0].targets).toEqual([2, 3, 4]);
    expect(ofType(ev, 'spellDamage').map((e) => [e.uid, e.damage, e.kills])).toEqual([[2, 40, 4], [3, 40, 4], [4, 40, 4]]);
    expect(unit(state, 2).count).toBe(6); // friendly fire
    expect(unit(state, 5).count).toBe(10); // distance 2: untouched
  });

  it('starfall may target an empty hex, and killing the active unit passes the turn', () => {
    const state = battle(
      { army: army(stack('militia', 1), stack('militia', 10)), hero: caster(['starfall'], { power: 1 }) },
      { army: army(stack('militia', 10)) },
    );
    arrange(state, { 1: [6, 5], 2: [0, 0], 3: [14, 10] });
    expect(state.active).toBe(1);
    const ev = act(state, { type: 'cast', spell: 'starfall', target: { c: 7, r: 5 } });
    expect(ev.slice(0, 3)).toEqual([
      { type: 'cast', side: 0, spell: 'starfall', target: { c: 7, r: 5 }, targets: [1] },
      { type: 'spellDamage', uid: 1, damage: 40, kills: 1 },
      { type: 'death', uid: 1 },
    ]);
    expect(ev[3]).toEqual({ type: 'turn', uid: 2 });
    expect(state.active).toBe(2);
  });

  it('a spell that kills the last enemy ends the battle', () => {
    const state = battle({ army: army(stack('militia', 5)), hero: caster(['frost_lance'], { power: 4 }) }, { army: army(stack('militia', 3)) });
    const ev = act(state, { type: 'cast', spell: 'frost_lance', target: { c: 14, r: 5 } });
    expect(ev.slice(-2)).toEqual([{ type: 'death', uid: 2 }, { type: 'end', winner: 0 }]);
    expect(state.status).toBe('finished');
  });
});

// ----- effects --------------------------------------------------------------------------------

describe('buffs and debuffs', () => {
  it('apply their magnitude for spellDuration(power) rounds, ticking down at round end', () => {
    const state = battle({ army: army(stack('militia', 10)), hero: caster(['fury'], { power: 4 }) }, { army: army(stack('militia', 10)) });
    const militia = unit(state, 1);
    const rounds = spellDuration(4);
    expect(rounds).toBe(3);
    const ev = castAt(state, 'fury', militia);
    expect(ev).toEqual([
      { type: 'cast', side: 0, spell: 'fury', target: { c: 0, r: 5 }, targets: [1] },
      { type: 'effect', uid: 1, effect: 'fury', rounds: 3 },
    ]);
    expect(effectiveStats(state, militia).attack).toBe(8);
    defendUntilRound(state, 2);
    expect(militia.effects).toEqual([{ id: 'fury', rounds: 2, value: 4 }]);
    defendUntilRound(state, 3);
    expect(militia.effects[0].rounds).toBe(1);
    const all = defendUntilRound(state, 4);
    expect(ofType(all, 'effectEnd')).toEqual([{ type: 'effectEnd', uid: 1, effect: 'fury' }]);
    expect(all.findIndex((e) => e.type === 'round')).toBe(all.findIndex((e) => e.type === 'effectEnd') + 1);
    expect(militia.effects).toEqual([]);
    expect(effectiveStats(state, militia).attack).toBe(4);
  });

  it('recasting refreshes the duration instead of stacking', () => {
    const state = battle({ army: army(stack('militia', 10)), hero: caster(['ironhide'], { power: 2 }) }, { army: army(stack('militia', 10)) });
    const militia = unit(state, 1);
    castAt(state, 'ironhide', militia);
    defendUntilRound(state, 2);
    expect(militia.effects).toEqual([{ id: 'ironhide', rounds: 1, value: 4 }]);
    castAt(state, 'ironhide', militia);
    expect(militia.effects).toEqual([{ id: 'ironhide', rounds: 2, value: 4 }]);
    expect(effectiveStats(state, militia).defense).toBe(9);
  });

  it('swiftness, mire, enfeeble and valor change the right stats', () => {
    const state = battle(
      { army: army(stack('militia', 10), stack('thornling', 10)), hero: caster(['swiftness', 'mire', 'enfeeble', 'valor'], { power: 0, mana: 99 }) },
      { army: army(stack('thornling', 10), stack('militia', 10)) },
    );
    const [ownMilitia, , enemyThorn, enemyMilitia] = state.units;
    expect(activeUnit(state)?.side).toBe(0);
    castAt(state, 'mire', enemyThorn);
    expect(effectiveStats(state, enemyThorn).speed).toBe(3); // 6 halved
    expect(enemyThorn.effects).toEqual([{ id: 'mire', rounds: 2, value: 50 }]);
    // the other buffs, applied directly (one cast per round)
    ownMilitia.effects.push({ id: 'swiftness', rounds: 2, value: 3 }, { id: 'mire', rounds: 2, value: 50 });
    expect(effectiveStats(state, ownMilitia).speed).toBe(3); // (4 + 3) halved, floored
    enemyMilitia.effects.push({ id: 'enfeeble', rounds: 2, value: 5 });
    expect(effectiveStats(state, enemyMilitia).attack).toBe(0); // 4 - 5, min 0
    enemyMilitia.effects.push({ id: 'mire', rounds: 2, value: 99 });
    expect(effectiveStats(state, enemyMilitia).speed).toBe(1); // min 1
    ownMilitia.effects.push({ id: 'valor', rounds: 2, value: 1 });
    expect(effectiveStats(state, ownMilitia)).toMatchObject({ minDamage: 3, maxDamage: 3 });
  });

  it('mending heals, revives up to startCount and removes mire, enfeeble and curse', () => {
    const state = battle({ army: army(stack('militia', 10)), hero: caster(['mending'], { power: 2 }) }, { army: army(stack('militia', 10)) });
    const militia = unit(state, 1);
    militia.count = 7;
    militia.hpTop = 5; // 65 of 100 hp
    militia.effects.push(
      { id: 'fury', rounds: 2, value: 4 }, { id: 'mire', rounds: 2, value: 50 },
      { id: 'enfeeble', rounds: 3, value: 5 }, { id: 'curse', rounds: 1, value: 30 },
    );
    const ev = castAt(state, 'mending', militia);
    expect(ev).toEqual([
      { type: 'cast', side: 0, spell: 'mending', target: { c: 0, r: 5 }, targets: [1] },
      { type: 'heal', uid: 1, amount: 35, revived: 3 }, // 40 hp, capped at 10 militia
      { type: 'effectEnd', uid: 1, effect: 'mire' },
      { type: 'effectEnd', uid: 1, effect: 'enfeeble' },
      { type: 'effectEnd', uid: 1, effect: 'curse' },
    ]);
    expect([militia.count, militia.hpTop]).toEqual([10, 10]);
    expect(militia.effects).toEqual([{ id: 'fury', rounds: 2, value: 4 }]);
  });
});

// ----- casting rules ---------------------------------------------------------------------------

describe('casting rules', () => {
  const setup = (h: BattleHero | null = caster(['firebolt', 'fury', 'storm_chain', 'farsight'], { mana: 10 })) =>
    battle({ army: army(stack('militia', 10), stack('militia', 10)), hero: h }, { army: army(stack('militia', 10)), hero: caster(['firebolt']) });

  it('validates hero, spell, mana, turn and target', () => {
    const state = setup();
    const t = { c: 14, r: 5 };
    expect(validateAction(state, 1, { type: 'cast', spell: 'firebolt', target: { c: 0, r: 2 } })).toBe('Not your turn');
    expect(validateAction(state, 0, { type: 'cast', spell: 'meteor' as SpellId, target: t })).toBe('Unknown spell');
    expect(validateAction(state, 0, { type: 'cast', spell: '__proto__' as SpellId, target: t })).toBe('Unknown spell');
    expect(validateAction(state, 0, { type: 'cast', spell: 'farsight', target: t })).toBe('This spell cannot be cast in battle');
    expect(validateAction(state, 0, { type: 'cast', spell: 'waygate', target: t })).toBe('This spell cannot be cast in battle');
    expect(validateAction(state, 0, { type: 'cast', spell: 'frost_lance', target: t })).toBe('Your hero does not know this spell');
    expect(validateAction(state, 0, { type: 'cast', spell: 'storm_chain', target: t })).toBe('Not enough mana');
    expect(validateAction(state, 0, { type: 'cast', spell: 'firebolt' })).toBe('Choose a target for the spell');
    expect(validateAction(state, 0, { type: 'cast', spell: 'firebolt', target: { c: 7, r: 7 } })).toBe('Invalid spell target');
    expect(validateAction(state, 0, { type: 'cast', spell: 'firebolt', target: { c: 0, r: 2 } })).toBe('Invalid spell target');
    expect(validateAction(state, 0, { type: 'cast', spell: 'fury', target: t })).toBe('Invalid spell target');
    expect(validateAction(state, 0, { type: 'cast', spell: 'firebolt', target: t })).toBeNull();
    expect(validateAction(state, 0, { type: 'cast', spell: 'fury', target: { c: 0, r: 8 } })).toBeNull();
    const noHero = setup(null);
    expect(validateAction(noHero, 0, { type: 'cast', spell: 'firebolt', target: t })).toBe('No hero to cast spells');
  });

  it('castableSpells lists affordable battle spells on the side\'s own turn only', () => {
    const state = setup();
    expect(castableSpells(state, 0)).toEqual(['firebolt', 'fury']);
    expect(castableSpells(state, 1)).toEqual([]); // not side 1's turn
    act(state, { type: 'cast', spell: 'fury', target: { c: 0, r: 2 } });
    expect(castableSpells(state, 0)).toEqual([]); // once per round
    expect(state.sides[0].hero?.mana).toBe(3);
    act(state, { type: 'defend' });
    act(state, { type: 'defend' });
    expect(activeUnit(state)?.side).toBe(1);
    expect(castableSpells(state, 1)).toEqual(['firebolt']);
  });

  it('validTargets returns unit hexes for unit spells and every hex for starfall', () => {
    const state = setup();
    expect(validTargets(state, 0, 'firebolt')).toEqual([{ c: 14, r: 5 }]);
    expect(validTargets(state, 0, 'fury')).toEqual([{ c: 0, r: 2 }, { c: 0, r: 8 }]);
    expect(validTargets(state, 1, 'mending')).toEqual([{ c: 14, r: 5 }]);
    const all = validTargets(state, 0, 'starfall');
    expect(all).toHaveLength(165);
    expect(all.map((h) => hexIndex(h.c, h.r))).toEqual(Array.from({ length: 165 }, (_, i) => i));
    expect(validTargets(state, 0, 'farsight')).toEqual([]);
  });
});
