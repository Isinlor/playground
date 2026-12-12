// Battle engine rules (SPEC 2.8): deployment, obstacles, movement on the odd-r hex grid, turn
// order, wait/defend, retaliation, abilities, ranged rules, morale, retreat, max rounds, outcome.
import { describe, expect, it } from 'vitest';
import { BATTLE_MAX_ROUNDS } from '../../shared/constants';
import { unitMorale } from '../../shared/battle/damage';
import {
  DEPLOY_ROWS, activeUnit, applyAction, battleOutcome, canShoot, createBattle, deploymentConnected, effectiveStats,
  meleeTargets, movePath, reachableHexes, unitAt, validateAction,
} from '../../shared/battle/engine';
import { areAdjacent, hexDistance, hexIndex } from '../../shared/hex';
import type {
  Army, ArmyStack, BattleAction, BattleEvent, BattleHero, BattleState, BattleUnit, Hex,
} from '../../shared/types';

// ----- fixtures --------------------------------------------------------------------------

function army(...stacks: (ArmyStack | null)[]): Army {
  const a: Army = [null, null, null, null, null, null, null];
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

function hero(overrides: Partial<BattleHero> = {}): BattleHero {
  return {
    id: 'h', name: 'Test Hero', faction: 'dominion', heroClass: 'knight_captain', portrait: 1, level: 1,
    attack: 0, defense: 0, power: 0, knowledge: 0, mana: 0, spells: [], skills: [], morale: 0, luck: 0,
    spellDamagePct: 0, ...overrides,
  };
}

interface SideSpec { army: Army; hero?: BattleHero | null; playerId?: string | null; defenseBonus?: number }

function start(attacker: SideSpec, defender: SideSpec, seed = 7): { state: BattleState; events: BattleEvent[] } {
  const side = (s: SideSpec, name: string, id: string) => ({
    playerId: s.playerId === undefined ? id : s.playerId, name, color: 0, hero: s.hero ?? null,
    army: s.army, auto: false, defenseBonus: s.defenseBonus,
  });
  return createBattle({
    id: 'b', kind: 'hero', seed, terrain: 'grass',
    attacker: side(attacker, 'Attacker', 'p1'), defender: side(defender, 'Defender', 'p2'),
  });
}

function battle(attacker: SideSpec, defender: SideSpec, seed = 7): BattleState {
  return start(attacker, defender, seed).state;
}

function stack(creature: string, count: number): ArmyStack {
  return { creature, count };
}

function unit(state: BattleState, uid: number): BattleUnit {
  const u = state.units.find((x) => x.uid === uid);
  if (!u) throw new Error(`no unit ${uid}`);
  return u;
}

/** Clears obstacles and moves units (uid -> [c, r]). */
function arrange(state: BattleState, positions: Record<number, [number, number]>): void {
  state.obstacles = [];
  for (const [uid, [c, r]] of Object.entries(positions)) {
    const u = unit(state, Number(uid));
    u.c = c;
    u.r = r;
  }
}

/** Forces the active unit (tests only; the engine derives the next turn from unit flags). */
function activate(state: BattleState, uid: number): void {
  state.active = uid;
  state.queue = [uid];
}

function ofType<T extends BattleEvent['type']>(events: BattleEvent[], type: T): Extract<BattleEvent, { type: T }>[] {
  return events.filter((e): e is Extract<BattleEvent, { type: T }> => e.type === type);
}

function act(state: BattleState, action: BattleAction): BattleEvent[] {
  const u = activeUnit(state);
  if (!u) throw new Error('no active unit');
  return applyAction(state, u.side, action);
}

const idx = (h: Hex): number => hexIndex(h.c, h.r);

// ----- deployment & field ---------------------------------------------------------------------

describe('deployment', () => {
  it('deploys N stacks into the SPEC rows, columns 0 and 14, keeping army slots', () => {
    for (let n = 1; n <= 7; n++) {
      // spread the stacks over the slots back to front, leaving gaps
      const slots = [6, 0, 3, 5, 1, 4, 2].slice(0, n).sort((a, b) => a - b);
      const a: Army = [null, null, null, null, null, null, null];
      for (const s of slots) a[s] = stack('militia', 10 + s);
      const state = battle({ army: a }, { army: army(stack('brigand', 3)) });
      const attackers = state.units.filter((u) => u.side === 0);
      expect(attackers.map((u) => u.r)).toEqual(DEPLOY_ROWS[n]);
      expect(attackers.every((u) => u.c === 0)).toBe(true);
      expect(attackers.map((u) => u.slot)).toEqual(slots);
      expect(attackers.map((u) => u.count)).toEqual(slots.map((s) => 10 + s));
      expect(attackers.map((u) => u.uid)).toEqual(attackers.map((_, i) => i + 1));
      const defender = state.units.filter((u) => u.side === 1);
      expect(defender).toHaveLength(1);
      expect([defender[0].c, defender[0].r, defender[0].uid]).toEqual([14, 5, n + 1]);
    }
  });

  it('initializes units from creature data and skips empty or zero-count slots', () => {
    const state = battle({ army: army(stack('longbowman', 12), null, stack('militia', 0)) }, { army: army(stack('cave_troll', 2)) });
    expect(state.units).toHaveLength(2);
    const [bow, troll] = state.units;
    expect(bow).toMatchObject({ uid: 1, side: 0, creature: 'longbowman', count: 12, startCount: 12, hpTop: 10, shots: 12, slot: 0, effects: [] });
    expect(troll).toMatchObject({ uid: 2, side: 1, creature: 'cave_troll', count: 2, hpTop: 60, shots: 0, slot: 0 });
    expect(state.round).toBe(1);
    expect(state.status).toBe('active');
  });

  it('opens with the round and the first turn', () => {
    const { state, events } = start({ army: army(stack('militia', 5)) }, { army: army(stack('wisp', 2)) });
    expect(events).toEqual([{ type: 'round', round: 1 }, { type: 'turn', uid: 2 }]);
    expect(state.active).toBe(2);
    expect(state.queue).toEqual([2, 1]);
  });
});

describe('obstacles', () => {
  it('places 3..7 obstacles in columns 2..12 that keep both deployment columns connected', () => {
    const counts = new Set<number>();
    for (let seed = 1; seed <= 300; seed++) {
      const state = battle({ army: army(stack('militia', 5), stack('militia', 5)) }, { army: army(stack('militia', 5)) }, seed);
      const obs = state.obstacles;
      counts.add(obs.length);
      expect(obs.length).toBeGreaterThanOrEqual(3);
      expect(obs.length).toBeLessThanOrEqual(7);
      expect(new Set(obs).size).toBe(obs.length);
      for (const o of obs) {
        expect(o % 15).toBeGreaterThanOrEqual(2);
        expect(o % 15).toBeLessThanOrEqual(12);
        expect(state.units.some((u) => hexIndex(u.c, u.r) === o)).toBe(false);
      }
      expect(deploymentConnected(obs)).toBe(true);
    }
    expect([...counts].sort()).toEqual([3, 4, 5, 6, 7]);
  });

  it('is deterministic for a seed', () => {
    const a = battle({ army: army(stack('militia', 5)) }, { army: army(stack('militia', 5)) }, 42);
    const b = battle({ army: army(stack('militia', 5)) }, { army: army(stack('militia', 5)) }, 42);
    expect(a.obstacles).toEqual(b.obstacles);
    expect(a.rng).toBe(b.rng);
  });

  it('the connectivity check detects walls', () => {
    const wall = Array.from({ length: 11 }, (_, r) => hexIndex(7, r));
    expect(deploymentConnected(wall)).toBe(false);
    expect(deploymentConnected(wall.slice(1))).toBe(true);
  });
});

// ----- movement & adjacency -----------------------------------------------------------------

describe('movement', () => {
  // A wall at (4,4) (4,5) (4,6): from (3,5) the hex (5,5) is 2 away but 5 steps on foot.
  const wall = [hexIndex(4, 4), hexIndex(4, 5), hexIndex(4, 6)];

  it('ground units walk shortest free paths up to their speed', () => {
    const state = battle({ army: army(stack('lancer', 3), stack('militia', 3)) }, { army: army(stack('militia', 3)) });
    arrange(state, { 1: [3, 5], 2: [0, 0], 3: [14, 10] });
    state.obstacles = wall;
    activate(state, 1);
    const reach = reachableHexes(state, 1);
    expect(reach.has(idx({ c: 3, r: 5 }))).toBe(false); // own hex excluded
    for (const o of wall) expect(reach.has(o)).toBe(false);
    expect(reach.get(idx({ c: 5, r: 5 }))).toBe(5);
    expect(hexDistance({ c: 3, r: 5 }, { c: 5, r: 5 })).toBe(2);
    for (const d of reach.values()) expect(d).toBeLessThanOrEqual(7);

    const path = movePath(state, 1, { c: 5, r: 5 });
    expect(path).not.toBeNull();
    const p = path as Hex[];
    expect(p).toHaveLength(6);
    expect(p[0]).toEqual({ c: 3, r: 5 });
    expect(p[5]).toEqual({ c: 5, r: 5 });
    for (let i = 1; i < p.length; i++) {
      expect(areAdjacent(p[i - 1], p[i])).toBe(true);
      expect(wall.includes(idx(p[i]))).toBe(false);
    }
    const events = act(state, { type: 'move', to: { c: 5, r: 5 } });
    expect(events[0]).toEqual({ type: 'move', uid: 1, path: p });
    expect(unit(state, 1)).toMatchObject({ c: 5, r: 5, movedThisTurn: 5, acted: true });
  });

  it('slower units cannot take the long way round', () => {
    const state = battle({ army: army(stack('militia', 3)) }, { army: army(stack('militia', 3)) });
    arrange(state, { 1: [3, 5], 2: [14, 10] });
    state.obstacles = wall;
    activate(state, 1);
    expect(reachableHexes(state, 1).has(idx({ c: 5, r: 5 }))).toBe(false);
    expect(movePath(state, 1, { c: 5, r: 5 })).toBeNull();
    expect(validateAction(state, 0, { type: 'move', to: { c: 5, r: 5 } })).toBe('Cannot move there');
  });

  it('fliers jump over obstacles and units; their path is [start, end]', () => {
    const state = battle({ army: army(stack('skyguard', 2)) }, { army: army(stack('militia', 3)) });
    arrange(state, { 1: [3, 5], 2: [4, 3] });
    state.obstacles = wall;
    activate(state, 1);
    const reach = reachableHexes(state, 1);
    expect(reach.get(idx({ c: 5, r: 5 }))).toBe(2);
    expect(reach.has(idx({ c: 4, r: 3 }))).toBe(false); // occupied
    expect(reach.has(idx({ c: 13, r: 5 }))).toBe(false); // distance 10 > speed 9
    expect(reach.get(idx({ c: 12, r: 5 }))).toBe(9);
    const events = act(state, { type: 'move', to: { c: 12, r: 5 } });
    expect(events[0]).toEqual({ type: 'move', uid: 1, path: [{ c: 3, r: 5 }, { c: 12, r: 5 }] });
    expect(unit(state, 1).movedThisTurn).toBe(9);
  });

  it('rejects invalid destinations', () => {
    const state = battle({ army: army(stack('militia', 3), stack('militia', 3)) }, { army: army(stack('militia', 3)) });
    arrange(state, { 1: [3, 5], 2: [3, 4], 3: [14, 5] });
    state.obstacles = [hexIndex(4, 5)];
    activate(state, 1);
    expect(validateAction(state, 0, { type: 'move', to: { c: 3, r: 4 } })).toBe('Cannot move there');
    expect(validateAction(state, 0, { type: 'move', to: { c: 4, r: 5 } })).toBe('Cannot move there');
    expect(validateAction(state, 0, { type: 'move', to: { c: 3, r: 5 } })).toBe('The unit is already there');
    expect(validateAction(state, 0, { type: 'move', to: { c: 15, r: 5 } })).toBe('Invalid hex');
    expect(validateAction(state, 0, { type: 'move', to: { c: 2.5, r: 5 } })).toBe('Invalid hex');
    expect(validateAction(state, 0, { type: 'move' } as unknown as BattleAction)).toBe('Invalid hex');
    expect(validateAction(state, 1, { type: 'move', to: { c: 5, r: 5 } })).toBe('Not your turn');
    expect(() => applyAction(state, 0, { type: 'move', to: { c: 3, r: 4 } })).toThrow('Cannot move there');
  });
});

describe('melee targeting on the odd-r grid', () => {
  it('uses odd-row neighbors: (8,4) touches (7,5) but (6,4) does not', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 50)) });
    arrange(state, { 1: [8, 4], 2: [7, 5] });
    activate(state, 1);
    const targets = meleeTargets(state, 1);
    expect(targets).toHaveLength(1);
    expect(targets[0].from[0]).toEqual({ c: 8, r: 4 }); // own hex first (distance 0)
    const events = act(state, { type: 'attack', target: 2 });
    expect(ofType(events, 'move')).toHaveLength(0);
    expect(events[0]).toMatchObject({ type: 'attack', uid: 1, target: 2, retaliation: false });
  });

  it('auto-chooses the nearest adjacent hex (ties: lowest index)', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 50)) });
    arrange(state, { 1: [6, 4], 2: [7, 5] });
    activate(state, 1);
    expect(areAdjacent({ c: 6, r: 4 }, { c: 7, r: 5 })).toBe(false);
    const from = meleeTargets(state, 1)[0].from;
    // (7,4) [index 67] and (6,5) [index 81] are both 1 step away
    expect(from.slice(0, 2)).toEqual([{ c: 7, r: 4 }, { c: 6, r: 5 }]);
    for (const h of from) expect(areAdjacent(h, { c: 7, r: 5 })).toBe(true);
    const events = act(state, { type: 'attack', target: 2 });
    expect(events[0]).toEqual({ type: 'move', uid: 1, path: [{ c: 6, r: 4 }, { c: 7, r: 4 }] });
    expect(events[1]).toMatchObject({ type: 'attack', uid: 1, target: 2 });
  });

  it('honors an explicit from-hex and rejects bad ones', () => {
    const state = battle({ army: army(stack('militia', 10), stack('militia', 5)) }, { army: army(stack('militia', 50), stack('militia', 5)) });
    arrange(state, { 1: [6, 4], 2: [0, 0], 3: [7, 5], 4: [14, 10] });
    activate(state, 1);
    expect(validateAction(state, 0, { type: 'attack', target: 3, from: { c: 9, r: 5 } })).toBe('Cannot attack from there');
    expect(validateAction(state, 0, { type: 'attack', target: 3, from: { c: 6, r: 4 } })).toBe('Cannot attack from there');
    expect(validateAction(state, 0, { type: 'attack', target: 2 })).toBe('Cannot attack your own troops');
    expect(validateAction(state, 0, { type: 'attack', target: 4 })).toBe('Target is out of reach');
    expect(validateAction(state, 0, { type: 'attack', target: 99 })).toBe('Invalid target');
    const events = act(state, { type: 'attack', target: 3, from: { c: 6, r: 5 } });
    expect(events[0]).toEqual({ type: 'move', uid: 1, path: [{ c: 6, r: 4 }, { c: 6, r: 5 }] });
  });
});

// ----- turn order -------------------------------------------------------------------------------

describe('turn order', () => {
  // uids: 1 militia(4), 2 grove_hound(8) | 3 wisp(10), 4 militia(4), 5 thornling(6)
  const setup = () =>
    battle({ army: army(stack('militia', 10), stack('grove_hound', 5)) }, { army: army(stack('wisp', 2), stack('militia', 10), stack('thornling', 10)) });

  it('sorts by speed, then side 0 first, then lower slot, then lower uid', () => {
    const state = setup();
    expect(state.queue).toEqual([3, 2, 5, 1, 4]);
    expect(state.active).toBe(3);

    const s2 = battle({ army: army(stack('grove_hound', 2), stack('militia', 3), stack('militia', 3)) }, { army: army(stack('militia', 3)) });
    expect(s2.queue).toEqual([1, 2, 3, 4]);
    unit(s2, 2).slot = 6; // now slot order disagrees with uid order
    act(s2, { type: 'defend' });
    expect(s2.queue).toEqual([3, 2, 4]);
    unit(s2, 2).slot = 2; // same side, speed and slot: lower uid first
    unit(s2, 3).slot = 2;
    act(s2, { type: 'defend' });
    expect(s2.queue).toEqual([2, 4]);
  });

  it('waiting moves a unit behind all non-waited units, waited units in ascending speed', () => {
    const state = setup();
    let ev = act(state, { type: 'wait' }); // wisp
    expect(ev).toEqual([{ type: 'wait', uid: 3 }, { type: 'turn', uid: 2 }]);
    expect(state.queue).toEqual([2, 5, 1, 4, 3]);
    act(state, { type: 'wait' }); // hound
    expect(state.queue).toEqual([5, 1, 4, 2, 3]);
    act(state, { type: 'defend' });
    act(state, { type: 'defend' });
    ev = act(state, { type: 'defend' });
    expect(ev[ev.length - 1]).toEqual({ type: 'turn', uid: 2 });
    expect(state.queue).toEqual([2, 3]);
    expect(validateAction(state, 0, { type: 'wait' })).toBe('This unit cannot wait again this round');
    act(state, { type: 'defend' });
    expect(state.active).toBe(3);
    ev = act(state, { type: 'defend' });
    expect(ev).toEqual([{ type: 'defend', uid: 3 }, { type: 'round', round: 2 }, { type: 'turn', uid: 3 }]);
    expect(state.queue).toEqual([3, 2, 5, 1, 4]);
    expect(state.units.every((u) => !u.waited && !u.acted)).toBe(true);
  });

  it('a waiting regenerating unit regenerates only once per round', () => {
    const state = battle({ army: army(stack('cave_troll', 3)) }, { army: army(stack('militia', 5)) });
    const troll = unit(state, 1);
    troll.hpTop = 20;
    // force a fresh turn start for the troll by ending the round
    act(state, { type: 'defend' }); // troll
    let ev = act(state, { type: 'defend' }); // militia -> round 2, troll turn starts, regen
    expect(ofType(ev, 'regen')).toEqual([{ type: 'regen', uid: 1, amount: 40 }]);
    troll.hpTop = 30;
    ev = act(state, { type: 'wait' }); // troll waits; militia's turn
    ev = act(state, { type: 'defend' }); // militia; troll resumes - no second regen
    expect(ev).toEqual([{ type: 'defend', uid: 2 }, { type: 'turn', uid: 1 }]);
    expect(troll.hpTop).toBe(30);
  });

  it('defending gives x1.3 defense until the unit next starts a turn, across the round boundary', () => {
    const state = setup();
    act(state, { type: 'defend' }); // wisp
    act(state, { type: 'defend' }); // hound
    act(state, { type: 'defend' }); // thornling
    const militia = unit(state, 1);
    expect(effectiveStats(state, militia).defense).toBe(5);
    const ev = act(state, { type: 'defend' }); // militia (side 0)
    expect(ev[0]).toEqual({ type: 'defend', uid: 1 });
    expect(militia.defending).toBe(true);
    expect(effectiveStats(state, militia).defense).toBe(7);
    act(state, { type: 'defend' }); // militia (side 1) -> round 2, wisp
    expect(state.round).toBe(2);
    expect(militia.defending).toBe(true);
    act(state, { type: 'defend' }); // wisp
    act(state, { type: 'defend' }); // hound
    act(state, { type: 'defend' }); // thornling -> militia's turn starts
    expect(state.active).toBe(1);
    expect(militia.defending).toBe(false);
  });

  it('swiftness and mire re-sort the remaining queue within the round', () => {
    // uids: 1 grove_hound(8), 2 militia(4) | 3 thornling(6)
    const state = battle(
      { army: army(stack('grove_hound', 3), stack('militia', 5)), hero: hero({ spells: ['swiftness'], mana: 20, power: 2 }) },
      { army: army(stack('thornling', 5)) },
    );
    expect(state.queue).toEqual([1, 3, 2]);
    act(state, { type: 'cast', spell: 'swiftness', target: { c: unit(state, 2).c, r: unit(state, 2).r } });
    expect(effectiveStats(state, unit(state, 2)).speed).toBe(7);
    expect(state.queue).toEqual([1, 2, 3]);
    expect(state.active).toBe(1); // casting does not end the turn
  });
});

// ----- combat -----------------------------------------------------------------------------------

describe('retaliation', () => {
  it('a stack retaliates once per round, reset at round start', () => {
    // uids: 1, 2 militia | 3 militia x50
    const state = battle({ army: army(stack('militia', 10), stack('militia', 10)) }, { army: army(stack('militia', 50)) });
    arrange(state, { 1: [6, 5], 2: [8, 5], 3: [7, 5] });
    let ev = act(state, { type: 'attack', target: 3 });
    expect(ofType(ev, 'attack').map((e) => [e.uid, e.target, e.retaliation])).toEqual([[1, 3, false], [3, 1, true]]);
    expect(unit(state, 3).retaliations).toBe(0);
    expect(state.active).toBe(2);
    ev = act(state, { type: 'attack', target: 3 });
    expect(ofType(ev, 'attack').map((e) => [e.uid, e.target, e.retaliation])).toEqual([[2, 3, false]]);
    act(state, { type: 'defend' }); // defender -> round 2
    expect(state.round).toBe(2);
    expect(unit(state, 3).retaliations).toBe(1);
    ev = act(state, { type: 'attack', target: 3 });
    expect(ofType(ev, 'attack').map((e) => e.retaliation)).toEqual([false, true]);
  });

  it('unlimitedRetaliation answers every attack', () => {
    const state = battle({ army: army(stack('militia', 10), stack('militia', 10)) }, { army: army(stack('shieldwarden', 30)) });
    arrange(state, { 1: [6, 5], 2: [8, 5], 3: [7, 5] });
    act(state, { type: 'attack', target: 3 });
    const ev = act(state, { type: 'attack', target: 3 });
    expect(ofType(ev, 'attack').map((e) => e.retaliation)).toEqual([false, true]);
    expect(unit(state, 3).retaliations).toBe(997);
  });

  it('noRetaliation attackers are never answered; dead targets cannot answer', () => {
    const state = battle({ army: army(stack('wisp', 5), stack('militia', 50)) }, { army: army(stack('militia', 50), stack('militia', 1)) });
    arrange(state, { 1: [6, 5], 2: [9, 1], 3: [7, 5], 4: [8, 1] });
    let ev = act(state, { type: 'attack', target: 3 });
    expect(ofType(ev, 'attack')).toHaveLength(1);
    expect(unit(state, 3).retaliations).toBe(1);
    activate(state, 2);
    ev = act(state, { type: 'attack', target: 4 });
    expect(ofType(ev, 'attack')).toHaveLength(1);
    expect(ofType(ev, 'death')).toEqual([{ type: 'death', uid: 4 }]);
  });
});

describe('abilities', () => {
  it('doubleStrike strikes, takes the retaliation, then strikes again', () => {
    const state = battle({ army: army(stack('grove_hound', 10)) }, { army: army(stack('militia', 100)) });
    arrange(state, { 1: [6, 5], 2: [7, 5] });
    const ev = act(state, { type: 'attack', target: 2 });
    expect(ofType(ev, 'attack').map((e) => [e.uid, e.retaliation])).toEqual([[1, false], [2, true], [1, false]]);
  });

  it('regenerate heals the top creature at turn start', () => {
    const state = battle({ army: army(stack('militia', 1)) }, { army: army(stack('cave_troll', 2)) });
    expect(state.active).toBe(2); // troll is faster
    act(state, { type: 'defend' });
    unit(state, 2).hpTop = 10;
    const ev = act(state, { type: 'defend' }); // militia -> round 2 -> troll
    expect(ev).toEqual([
      { type: 'defend', uid: 1 }, { type: 'round', round: 2 }, { type: 'turn', uid: 2 }, { type: 'regen', uid: 2, amount: 50 },
    ]);
    expect(unit(state, 2).hpTop).toBe(60);
  });

  it('lifeDrain heals half the damage dealt and revives up to startCount', () => {
    const state = battle({ army: army(stack('ember_wraith', 10)) }, { army: army(stack('militia', 100)) });
    arrange(state, { 1: [6, 5], 2: [7, 5] });
    const wraith = unit(state, 1);
    wraith.count = 6;
    wraith.effects.push({ id: 'valor', rounds: 2, value: 1 });
    // 6 x 8 (valor) x 1.25 (att 10 vs def 5) = 60 damage -> drains 30 hp = one wraith revived
    const ev = act(state, { type: 'attack', target: 2 });
    expect(ev[0]).toMatchObject({ type: 'attack', uid: 1, damage: 60, kills: 6 });
    expect(ofType(ev, 'drain')).toEqual([{ type: 'drain', uid: 1, amount: 30, revived: 1 }]);
    expect(ev.indexOf(ofType(ev, 'drain')[0])).toBeLessThan(ev.findIndex((e) => e.type === 'attack' && e.retaliation));

    const s2 = battle({ army: army(stack('ember_wraith', 10)) }, { army: army(stack('militia', 100)) });
    arrange(s2, { 1: [6, 5], 2: [7, 5] });
    unit(s2, 1).hpTop = 25; // only 5 hp missing: drain is capped at startCount x hp
    const ev2 = act(s2, { type: 'attack', target: 2 });
    expect(ofType(ev2, 'drain')).toEqual([{ type: 'drain', uid: 1, amount: 5, revived: 0 }]);
  });

  it('breath also hits the unit behind the target, friend or foe', () => {
    // giant at (5,5) hits (6,5); the hex behind is (7,5)
    const state = battle({ army: army(stack('frost_giant', 2), stack('militia', 20)) }, { army: army(stack('militia', 50), stack('militia', 30)) });
    arrange(state, { 1: [5, 5], 2: [0, 0], 3: [6, 5], 4: [7, 5] });
    activate(state, 1);
    let ev = act(state, { type: 'attack', target: 3 });
    const splash = ofType(ev, 'splash');
    expect(splash).toHaveLength(1);
    expect(splash[0]).toMatchObject({ uid: 1, target: 4 });
    expect(unit(state, 4).count).toBe(30 - splash[0].kills);

    const s2 = battle({ army: army(stack('frost_giant', 2), stack('militia', 20)) }, { army: army(stack('militia', 50)) });
    arrange(s2, { 1: [5, 5], 2: [7, 5], 3: [6, 5] });
    activate(s2, 1);
    ev = act(s2, { type: 'attack', target: 3 });
    expect(ofType(ev, 'splash').map((e) => e.target)).toEqual([2]); // own militia scorched
    expect(unit(s2, 2).count).toBeLessThan(20);
  });

  it('breath also fires on the retaliation, into the hex behind the attacker', () => {
    // Militia at (6,5) strike the giants at (7,5); the retaliation's breath hits (5,5) behind them.
    const state = battle({ army: army(stack('militia', 30), stack('militia', 30)) }, { army: army(stack('frost_giant', 2)) });
    arrange(state, { 1: [6, 5], 2: [5, 5], 3: [7, 5] });
    activate(state, 1);
    const ev = act(state, { type: 'attack', target: 3 }).filter(
      (e): e is Extract<BattleEvent, { type: 'attack' | 'splash' }> => e.type === 'attack' || e.type === 'splash',
    );
    expect(ev.map((e) => [e.type, e.uid, e.target])).toEqual([['attack', 1, 3], ['attack', 3, 1], ['splash', 3, 2]]);
    const splash = ofType(ev, 'splash')[0];
    expect(unit(state, 2).count).toBe(30 - splash.kills);
    expect(splash.kills).toBeGreaterThan(0);
  });

  it('charge damage grows with the hexes moved before the attack', () => {
    const state = battle({ army: army(stack('lancer', 5)) }, { army: army(stack('militia', 50)) });
    arrange(state, { 1: [2, 5], 2: [8, 5] });
    activate(state, 1);
    unit(state, 1).effects.push({ id: 'valor', rounds: 2, value: 1 });
    const ev = act(state, { type: 'attack', target: 2, from: { c: 7, r: 5 } });
    expect(ofType(ev, 'move')[0].path).toHaveLength(6);
    expect(unit(state, 1).movedThisTurn).toBe(5);
    expect(ofType(ev, 'attack')[0].damage).toBe(76); // 45 x 1.3 (att) x 1.3 (charge)
  });

  it('undead have morale 0; other units with positive morale get extra actions', () => {
    let thrallMorale = 0;
    let militiaMorale = 0;
    for (let seed = 1; seed <= 300; seed++) {
      const state = battle(
        { army: army(stack('thrall', 10)), hero: hero({ morale: 3 }) },
        { army: army(stack('militia', 10)), hero: hero({ morale: 3 }) },
        seed,
      );
      expect(unitMorale(state, unit(state, 1))).toBe(0);
      expect(unitMorale(state, unit(state, 2))).toBe(3);
      const ev1 = act(state, { type: 'move', to: { c: 1, r: 5 } });
      thrallMorale += ofType(ev1, 'morale').length;
      if (state.active !== 2) continue;
      const ev2 = act(state, { type: 'move', to: { c: 13, r: 5 } });
      militiaMorale += ofType(ev2, 'morale').length;
    }
    expect(thrallMorale).toBe(0);
    expect(militiaMorale).toBeGreaterThan(15); // ~12% of 300
    expect(militiaMorale).toBeLessThan(65);
  });

  it('curse: 30% of hits curse the target (-30% damage) for 2 rounds', () => {
    let cursed = 0;
    for (let seed = 1; seed <= 200; seed++) {
      const state = battle({ army: army(stack('hexcaster', 10)) }, { army: army(stack('militia', 100)) }, seed);
      state.obstacles = [];
      const ev = act(state, { type: 'shoot', target: 2 });
      const effects = ofType(ev, 'effect');
      if (effects.length === 0) continue;
      cursed++;
      expect(effects).toEqual([{ type: 'effect', uid: 2, effect: 'curse', rounds: 2 }]);
      expect(unit(state, 2).effects).toEqual([{ id: 'curse', rounds: 2, value: 30 }]);
      if (cursed === 1) {
        // expires after two round ends
        const all: BattleEvent[] = [];
        while (state.round < 3) all.push(...act(state, { type: 'defend' }));
        expect(ofType(all, 'effectEnd')).toEqual([{ type: 'effectEnd', uid: 2, effect: 'curse' }]);
        const end = all.findIndex((e) => e.type === 'effectEnd');
        expect(all.findIndex((e) => e.type === 'round' && e.round === 3)).toBe(end + 1);
      }
    }
    expect(cursed).toBeGreaterThan(35);
    expect(cursed).toBeLessThan(90);
  });
});

describe('ranged combat', () => {
  it('shoots without retaliation and spends a shot', () => {
    const state = battle({ army: army(stack('longbowman', 10)) }, { army: army(stack('militia', 50)) });
    expect(canShoot(state, 1)).toBe(true);
    const ev = act(state, { type: 'shoot', target: 2 });
    expect(ev[0]).toMatchObject({ type: 'shoot', uid: 1, target: 2 });
    expect(ofType(ev, 'attack')).toHaveLength(0);
    expect(unit(state, 1).shots).toBe(11);
  });

  it('cannot shoot with an enemy adjacent, without shots or without the ability', () => {
    const state = battle({ army: army(stack('longbowman', 10), stack('militia', 5)) }, { army: army(stack('militia', 50), stack('militia', 5)) });
    arrange(state, { 1: [5, 5], 2: [0, 0], 3: [6, 5], 4: [14, 0] });
    activate(state, 1);
    expect(canShoot(state, 1)).toBe(false);
    expect(validateAction(state, 0, { type: 'shoot', target: 4 })).toBe('Cannot shoot while an enemy is adjacent');
    // melee is still possible (at half damage, see damage tests)
    expect(validateAction(state, 0, { type: 'attack', target: 3 })).toBeNull();
    unit(state, 3).c = 9;
    expect(canShoot(state, 1)).toBe(true);
    unit(state, 1).shots = 0;
    expect(canShoot(state, 1)).toBe(false);
    expect(validateAction(state, 0, { type: 'shoot', target: 4 })).toBe('No shots left');
    activate(state, 2);
    expect(validateAction(state, 0, { type: 'shoot', target: 4 })).toBe('This unit cannot shoot');
  });
});

describe('morale', () => {
  it('positive morale grants one extra action per round to the same unit', () => {
    let found = 0;
    for (let seed = 1; seed <= 200 && found < 5; seed++) {
      const state = battle({ army: army(stack('militia', 10)), hero: hero({ morale: 3 }) }, { army: army(stack('militia', 10)) }, seed);
      const ev = act(state, { type: 'move', to: { c: 1, r: 5 } });
      if (!ev.some((e) => e.type === 'morale')) continue;
      found++;
      expect(ev).toEqual([
        { type: 'move', uid: 1, path: [{ c: 0, r: 5 }, { c: 1, r: 5 }] },
        { type: 'morale', uid: 1, good: true },
        { type: 'turn', uid: 1 },
      ]);
      expect(state.active).toBe(1);
      expect(unit(state, 1).movedThisTurn).toBe(0);
      expect(validateAction(state, 0, { type: 'wait' })).toBe('This unit cannot wait again this round');
      const ev2 = act(state, { type: 'move', to: { c: 2, r: 5 } });
      expect(ofType(ev2, 'morale')).toHaveLength(0); // at most one extra action per round
      expect(state.active).toBe(2);
    }
    expect(found).toBe(5);
  });

  it('negative morale may skip a turn at turn start', () => {
    let found = 0;
    for (let seed = 1; seed <= 300 && found < 5; seed++) {
      const { state, events } = start({ army: army(stack('militia', 10), stack('brigand', 5)), hero: hero({ morale: -3 }) }, { army: army(stack('militia', 10)) }, seed);
      const skip = events.find((e) => e.type === 'morale');
      if (!skip || skip.type !== 'morale') continue;
      found++;
      expect(skip.good).toBe(false);
      const skipped = unit(state, skip.uid);
      expect(skipped.acted).toBe(true);
      expect(state.active).not.toBe(skip.uid);
      const at = events.indexOf(skip);
      expect(events[at - 1]).toEqual({ type: 'turn', uid: skip.uid });
      expect(events[at + 1].type).toBe('turn');
    }
    expect(found).toBe(5);
  });
});

// ----- end of battle --------------------------------------------------------------------------

describe('retreat and end of battle', () => {
  it('a side with a hero may retreat on its turn; the other side wins', () => {
    const state = battle({ army: army(stack('militia', 10)), hero: hero() }, { army: army(stack('militia', 3)) });
    expect(validateAction(state, 1, { type: 'retreat' })).toBe('Not your turn');
    const ev = act(state, { type: 'retreat' });
    expect(ev).toEqual([{ type: 'retreat', side: 0 }, { type: 'end', winner: 1 }]);
    expect(state).toMatchObject({ status: 'finished', winner: 1, retreated: 0, active: null, queue: [] });
    expect(validateAction(state, 0, { type: 'defend' })).toBe('The battle is over');
    const outcome = battleOutcome(state);
    expect(outcome.retreated).toBe(0);
    expect(outcome.survivors[0][0]).toEqual({ creature: 'militia', count: 10 });
  });

  it('sides without a hero cannot retreat', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 3)) });
    expect(validateAction(state, 0, { type: 'retreat' })).toBe('Only a side led by a hero can retreat');
    expect(() => act(state, { type: 'retreat' })).toThrow('Only a side led by a hero can retreat');
  });

  it('killing the last enemy stack ends the battle immediately', () => {
    const state = battle({ army: army(stack('colossus', 3)) }, { army: army(stack('militia', 2)) });
    arrange(state, { 1: [6, 5], 2: [7, 5] });
    activate(state, 1);
    const ev = act(state, { type: 'attack', target: 2 });
    expect(ev.slice(-2)).toEqual([{ type: 'death', uid: 2 }, { type: 'end', winner: 0 }]);
    expect(ofType(ev, 'attack')).toHaveLength(1); // no second strike on a corpse
    expect(state.winner).toBe(0);
  });

  it(`the defender wins after ${BATTLE_MAX_ROUNDS} rounds`, () => {
    const { state, events } = start({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 10)) });
    const all = [...events];
    let guard = 0;
    while (state.status === 'active' && guard++ < 1000) all.push(...act(state, { type: 'defend' }));
    expect(state.round).toBe(BATTLE_MAX_ROUNDS);
    expect(state.winner).toBe(1);
    expect(state.retreated).toBeNull();
    expect(ofType(all, 'round')).toHaveLength(BATTLE_MAX_ROUNDS);
    expect(all[all.length - 1]).toEqual({ type: 'end', winner: 1 });
  });

  it('a side without creatures loses at once', () => {
    const { state, events } = start({ army: army() }, { army: army(stack('militia', 3)) });
    expect(events).toEqual([{ type: 'end', winner: 1 }]);
    expect(state).toMatchObject({ status: 'finished', winner: 1, active: null });
    expect(battleOutcome(state).survivors[1][0]).toEqual(stack('militia', 3));
  });

  it('if both sides are wiped out at once the defender wins', () => {
    const state = battle(
      { army: army(stack('militia', 2)), hero: hero({ spells: ['starfall'], mana: 20, power: 5 }) },
      { army: army(stack('militia', 2)) },
    );
    arrange(state, { 1: [6, 5], 2: [7, 5] });
    activate(state, 1);
    const ev = act(state, { type: 'cast', spell: 'starfall', target: { c: 7, r: 5 } });
    expect(ofType(ev, 'death')).toHaveLength(2);
    expect(ev[ev.length - 1]).toEqual({ type: 'end', winner: 1 });
  });

  it('copies the hero: spending mana does not touch the caller\'s object', () => {
    const h = hero({ spells: ['firebolt'], mana: 10, power: 1 });
    const state = battle({ army: army(stack('militia', 5)), hero: h }, { army: army(stack('militia', 30)) });
    act(state, { type: 'cast', spell: 'firebolt', target: { c: 14, r: 5 } });
    expect(state.sides[0].hero?.mana).toBe(5);
    expect(h.mana).toBe(10);
  });

  it("'auto' is ignored by the engine", () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 10)) });
    const before = JSON.stringify(state);
    expect(validateAction(state, 1, { type: 'auto', on: true })).toBeNull();
    expect(applyAction(state, 1, { type: 'auto', on: true })).toEqual([]);
    expect(JSON.stringify(state)).toBe(before);
  });

  it('rejects malformed actions without throwing from validation', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 10)) });
    expect(validateAction(state, 0, null as unknown as BattleAction)).toBe('Invalid action');
    expect(validateAction(state, 0, { type: 'dance' } as unknown as BattleAction)).toBe('Unknown action');
    expect(validateAction(state, 0, { type: 'attack', target: '2' } as unknown as BattleAction)).toBe('Invalid target');
    expect(() => applyAction(state, 0, { type: 'dance' } as unknown as BattleAction)).toThrow('Unknown action');
  });
});

describe('battleOutcome', () => {
  it('maps survivors back to slots, aggregates losses and sums killed hp', () => {
    const state = battle(
      { army: [stack('militia', 10), null, null, stack('militia', 5), null, null, stack('longbowman', 4)], hero: hero() },
      { army: [null, null, stack('colossus', 2), null, null, stack('thrall', 20), null] },
    );
    expect(() => battleOutcome(state)).toThrow('The battle is not finished');
    // Casualties edited by hand (not dealt through the engine), so killedHp uses the net-loss fallback
    // that applies to states without the engine's running total.
    delete state.killedHp;
    // casualties: militia 10 -> 6, militia 5 -> 0 (dead), colossus 2 -> 1, thralls 20 -> 0
    unit(state, 1).count = 6;
    unit(state, 2).count = 0;
    unit(state, 4).count = 1;
    unit(state, 5).count = 0;
    activate(state, 1);
    act(state, { type: 'retreat' });
    const o = battleOutcome(state);
    expect(o.winner).toBe(1);
    expect(o.retreated).toBe(0);
    expect(o.survivors[0]).toEqual([stack('militia', 6), null, null, null, null, null, stack('longbowman', 4)]);
    expect(o.survivors[1]).toEqual([null, null, stack('colossus', 1), null, null, null, null]);
    expect(o.losses[0]).toEqual([stack('militia', 9)]);
    expect(o.losses[1]).toEqual([stack('colossus', 1), stack('thrall', 20)]);
    expect(o.killedHp).toEqual([200 + 20 * 8, 9 * 10]);
  });

  it('counts kills from every source (shots, splash, spells)', () => {
    const state = battle(
      { army: army(stack('longbowman', 30)), hero: hero({ spells: ['firebolt'], mana: 10, power: 10 }) },
      { army: army(stack('militia', 40)) },
    );
    const ev = [
      ...act(state, { type: 'cast', spell: 'firebolt', target: { c: 14, r: 5 } }),
      ...act(state, { type: 'shoot', target: 2 }),
    ];
    const kills = [...ofType(ev, 'spellDamage'), ...ofType(ev, 'shoot')].reduce((n, e) => n + e.kills, 0);
    expect(kills).toBeGreaterThan(0);
    state.sides[0].hero = hero();
    while (activeUnit(state)?.side !== 0) act(state, { type: 'defend' });
    act(state, { type: 'retreat' });
    expect(battleOutcome(state).killedHp[0]).toBe(kills * 10);
  });

  /** Defends with every unit until `side` is to move, then retreats with it (kills nothing). */
  function retreatWith(state: BattleState, side: 0 | 1): void {
    let guard = 0;
    while (activeUnit(state)?.side !== side && guard++ < 100) act(state, { type: 'defend' });
    act(state, { type: 'retreat' });
  }

  it('starts every battle with a zeroed running kill total', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 10)) });
    expect(state.killedHp).toEqual([0, 0]);
  });

  it('does not credit friendly-fire Starfall kills to the opponent', () => {
    // The caster's own Colossus (200 hp) dies in its Starfall; side 1 never acts.
    const state = battle(
      { army: army(stack('militia', 10), stack('colossus', 1)), hero: hero({ spells: ['starfall'], mana: 50, power: 20 }) },
      { army: army(stack('militia', 3)) },
    );
    arrange(state, { 1: [0, 0], 2: [7, 5], 3: [14, 10] });
    activate(state, 1);
    const ev = act(state, { type: 'cast', spell: 'starfall', target: { c: 7, r: 5 } });
    expect(ofType(ev, 'death')).toEqual([{ type: 'death', uid: 2 }]);
    act(state, { type: 'retreat' });
    const o = battleOutcome(state);
    expect(o.losses[0]).toEqual([stack('colossus', 1)]); // still a loss for side 0...
    expect(o.killedHp).toEqual([0, 0]); // ...but nobody killed an enemy
  });

  it('does not credit breath splash on the breather\'s own stack to anyone', () => {
    // Giants at (5,5) strike (6,5); their own Militia stand behind on (7,5).
    const state = battle(
      { army: army(stack('frost_giant', 2), stack('militia', 20)), hero: hero() },
      { army: army(stack('militia', 50)) },
    );
    arrange(state, { 1: [5, 5], 2: [7, 5], 3: [6, 5] });
    activate(state, 1);
    const ev = act(state, { type: 'attack', target: 3 });
    const splash = ofType(ev, 'splash');
    expect(splash).toHaveLength(1);
    expect(splash[0]).toMatchObject({ target: 2 });
    expect(splash[0].kills).toBeGreaterThan(0); // 66+ damage on 10-hp Militia
    const strikes = ofType(ev, 'attack');
    const byGiants = strikes.filter((e) => e.uid === 1).reduce((n, e) => n + e.kills, 0);
    const byMilitia = strikes.filter((e) => e.uid === 3).reduce((n, e) => n + e.kills, 0);
    expect(state.killedHp).toEqual([byGiants * 10, byMilitia * 160]);
    retreatWith(state, 0);
    expect(battleOutcome(state).killedHp).toEqual([byGiants * 10, byMilitia * 160]);
  });

  it('credits kills even when the victims are revived later (Mending)', () => {
    // uids: 1 militia (side 0) | 2 longbowmen. Ten Longbowmen with Valor at distance 5: 30 x 1.05 = 31
    // damage -> 3 Militia die; Mending (40 hp) then revives all of them.
    const state = battle(
      { army: army(stack('militia', 10)), hero: hero({ spells: ['mending'], mana: 20, power: 2 }) },
      { army: army(stack('longbowman', 10)), hero: hero() },
    );
    arrange(state, { 1: [0, 5], 2: [5, 5] });
    unit(state, 2).effects.push({ id: 'valor', rounds: 2, value: 1 });
    activate(state, 2);
    const shot = ofType(act(state, { type: 'shoot', target: 1 }), 'shoot')[0];
    expect(shot).toMatchObject({ damage: 31, kills: 3 });
    activate(state, 1);
    const heal = ofType(act(state, { type: 'cast', spell: 'mending', target: { c: 0, r: 5 } }), 'heal')[0];
    expect(heal).toEqual({ type: 'heal', uid: 1, amount: 31, revived: 3 });
    act(state, { type: 'retreat' });
    const o = battleOutcome(state);
    expect(o.losses[0]).toEqual([]); // nothing lost in the end
    expect(o.killedHp).toEqual([0, 30]); // but the archers did kill three Militia
  });
});

describe('determinism', () => {
  it('the same actions on the same seed replay to identical events and state', () => {
    const run = () => {
      const { state, events } = start(
        { army: army(stack('lancer', 4), stack('longbowman', 12), stack('hexcaster', 8)), hero: hero({ morale: 2, luck: 3 }) },
        { army: army(stack('cave_troll', 3), stack('dire_wolf', 9)), hero: hero({ morale: -2, luck: 1 }) },
        99,
      );
      const log: BattleEvent[] = [...events];
      let guard = 0;
      while (state.status === 'active' && guard++ < 400) {
        const u = activeUnit(state) as BattleUnit;
        const targets = meleeTargets(state, u.uid);
        const enemy = state.units.find((e) => e.count > 0 && e.side !== u.side) as BattleUnit;
        const action: BattleAction = canShoot(state, u.uid)
          ? { type: 'shoot', target: enemy.uid }
          : targets.length > 0
            ? { type: 'attack', target: targets[0].target }
            : { type: 'defend' };
        log.push(...applyAction(state, u.side, action));
      }
      return { log: JSON.stringify(log), state: JSON.stringify(state) };
    };
    const a = run();
    const b = run();
    expect(a.log).toBe(b.log);
    expect(a.state).toBe(b.state);
  });

  it('unitAt finds only living units', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 10)) });
    expect(unitAt(state, { c: 0, r: 5 })?.uid).toBe(1);
    unit(state, 1).count = 0;
    expect(unitAt(state, { c: 0, r: 5 })).toBeNull();
  });
});
