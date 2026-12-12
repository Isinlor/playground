// Battle engine robustness: actions arrive from the network and battle states are persisted as JSON,
// so the engine must reject any malformed input without throwing from validation, keep every number
// finite and integral, replay identically from a JSON copy, and attribute kills exactly as the events
// report them (BattleOutcome.killedHp = hp of ENEMY creatures killed by each side).
import { describe, expect, it } from 'vitest';
import { chooseAIAction } from '../../shared/battle/ai';
import { creatureHp } from '../../shared/battle/damage';
import {
  activeUnit, applyAction, battleOutcome, castableSpells, createBattle, estimateDamage, meleeTargets, reachableHexes,
  validateAction, validTargets,
} from '../../shared/battle/engine';
import { CREATURE_LIST } from '../../shared/data/creatures';
import { SPELL_LIST } from '../../shared/data/spells';
import { Rng } from '../../shared/rng';
import type { Army, ArmyStack, BattleAction, BattleEvent, BattleHero, BattleState, BattleUnit, SpellId } from '../../shared/types';

// ----- fixtures --------------------------------------------------------------------------

function army(...stacks: (ArmyStack | null)[]): Army {
  const a: Army = [null, null, null, null, null, null, null];
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

const stack = (creature: string, count: number): ArmyStack => ({ creature, count });

function hero(overrides: Partial<BattleHero> = {}): BattleHero {
  return {
    id: 'h', name: 'Test Hero', faction: 'covenant', heroClass: 'ash_sorcerer', portrait: 1, level: 1,
    attack: 0, defense: 0, power: 0, knowledge: 0, mana: 50, spells: [], skills: [], morale: 0, luck: 0,
    spellDamagePct: 0, ...overrides,
  };
}

interface SideSpec { army: Army; hero?: BattleHero | null; playerId?: string | null; defenseBonus?: number }

function battle(attacker: SideSpec, defender: SideSpec, seed = 5): BattleState {
  const side = (s: SideSpec, id: string) => ({
    playerId: s.playerId === undefined ? id : s.playerId, name: id, color: 0, hero: s.hero ?? null, army: s.army,
    auto: false, defenseBonus: s.defenseBonus,
  });
  return createBattle({ id: 'b', kind: 'hero', seed, terrain: 'grass', attacker: side(attacker, 'p1'), defender: side(defender, 'p2') }).state;
}

function unit(state: BattleState, uid: number): BattleUnit {
  const u = state.units.find((x) => x.uid === uid);
  if (!u) throw new Error(`no unit ${uid}`);
  return u;
}

function act(state: BattleState, action: BattleAction): BattleEvent[] {
  const u = activeUnit(state);
  if (!u) throw new Error('no active unit');
  return applyAction(state, u.side, action);
}

function randomArmy(rng: Rng, pool = CREATURE_LIST.map((c) => c.id), maxCount = 60): Army {
  const a: Army = [null, null, null, null, null, null, null];
  for (const slot of rng.shuffle([0, 1, 2, 3, 4, 5, 6]).slice(0, rng.int(1, 7))) a[slot] = stack(rng.pick(pool), rng.int(1, maxCount));
  return a;
}

function randomHero(rng: Rng): BattleHero {
  return hero({
    attack: rng.int(0, 10), defense: rng.int(0, 10), power: rng.int(0, 8), knowledge: rng.int(0, 8), mana: rng.int(0, 120),
    spells: SPELL_LIST.map((s) => s.id), morale: rng.int(-3, 3), luck: rng.int(0, 3), spellDamagePct: rng.int(0, 30),
  });
}

/** Structural invariants after every action; returns the first violation. */
function violation(state: BattleState): string | null {
  const taken = new Set<number>();
  for (const u of state.units) {
    if (!Number.isInteger(u.count) || u.count < 0 || u.count > u.startCount) return `unit ${u.uid} count ${u.count}`;
    if (!Number.isInteger(u.hpTop)) return `unit ${u.uid} hpTop ${u.hpTop}`;
    if (u.count === 0) continue;
    if (u.hpTop < 1 || u.hpTop > creatureHp(u)) return `unit ${u.uid} hpTop ${u.hpTop}`;
    const i = u.r * 15 + u.c;
    if (!Number.isInteger(i) || u.c < 0 || u.c > 14 || u.r < 0 || u.r > 10) return `unit ${u.uid} off the field`;
    if (taken.has(i) || state.obstacles.includes(i)) return `unit ${u.uid} on an occupied hex`;
    taken.add(i);
  }
  for (const s of state.sides) if (s.hero && (!Number.isFinite(s.hero.mana) || s.hero.mana < 0)) return `mana ${s.hero.mana}`;
  const k = state.killedHp;
  if (!k || !k.every((v) => Number.isInteger(v) && v >= 0)) return `killedHp ${JSON.stringify(k)}`;
  if (!Number.isInteger(state.rng) || state.rng < 0 || state.rng > 0xffffffff) return `rng ${state.rng}`;
  if (state.status === 'active') {
    const a = activeUnit(state);
    if (!a || a.acted || state.queue[0] !== a.uid) return 'bad active unit';
  } else if (state.winner === null) return 'finished without a winner';
  return null;
}

// ----- hero sanitization ------------------------------------------------------------------------

describe('hero records with broken numbers', () => {
  it('turns non-finite hero numbers into 0: no free spells with NaN mana', () => {
    const state = battle(
      { army: army(stack('militia', 10)), hero: hero({ spells: ['firebolt'], mana: NaN, power: Infinity, attack: undefined as unknown as number }) },
      { army: army(stack('militia', 100)) },
    );
    const h = state.sides[0].hero as BattleHero;
    expect([h.mana, h.power, h.attack]).toEqual([0, 0, 0]);
    expect(castableSpells(state, 0)).toEqual([]);
    expect(validateAction(state, 0, { type: 'cast', spell: 'firebolt', target: { c: 14, r: 5 } })).toBe('Not enough mana');
  });

  it('keeps unit numbers integral when hero stats are missing or NaN', () => {
    const state = battle(
      { army: army(stack('militia', 10)), hero: hero({ spells: ['mending'], mana: 20, power: NaN, defense: undefined as unknown as number }) },
      { army: army(stack('militia', 30)), hero: hero({ attack: NaN }) },
    );
    const militia = unit(state, 1);
    militia.count = 5;
    militia.hpTop = 4;
    const ev = act(state, { type: 'cast', spell: 'mending', target: { c: 0, r: 5 } });
    expect(ev).toContainEqual({ type: 'heal', uid: 1, amount: 20, revived: 2 }); // power 0: 20 hp
    expect([militia.count, militia.hpTop]).toEqual([7, 4]);
    // the NaN-attack side strikes for finite damage
    state.obstacles = [];
    unit(state, 2).c = 1;
    unit(state, 2).r = 5;
    state.active = 2;
    state.queue = [2];
    const strike = applyAction(state, 1, { type: 'attack', target: 1 }).find((e) => e.type === 'attack');
    expect(strike && strike.type === 'attack' && Number.isInteger(strike.damage) && strike.damage >= 1).toBe(true);
    expect(violation(state)).toBeNull();
  });

  it('accepts a hero without spell or skill lists', () => {
    const broken = { ...hero(), spells: undefined, skills: null } as unknown as BattleHero;
    const state = battle({ army: army(stack('militia', 10)), hero: broken }, { army: army(stack('militia', 10)) });
    expect(state.sides[0].hero).toMatchObject({ spells: [], skills: [] });
    expect(castableSpells(state, 0)).toEqual([]);
    expect(chooseAIAction(state, 0).type).not.toBe('cast');
  });
});

// ----- malformed armies -----------------------------------------------------------------------------

describe('malformed armies', () => {
  const side = (a: Army, id: string) => ({ playerId: id, name: id, color: 0, hero: null, army: a, auto: false });

  it('skips junk stacks, ignores slots past the seventh and floors fractional counts', () => {
    const junk = [
      stack('militia', Number.NaN), stack('militia', -3), stack('militia', 2.7), null, stack('militia', Infinity),
      stack('militia', 0), stack('militia', 4), stack('militia', 9), // the 8th entry is not an army slot
    ] as Army;
    const { state } = createBattle({ id: 'm', kind: 'hero', seed: 1, terrain: 'grass', attacker: side(junk, 'a'), defender: side(army(stack('militia', 5)), 'd') });
    expect(state.units.filter((u) => u.side === 0).map((u) => [u.slot, u.count, u.r])).toEqual([[2, 2, 2], [6, 4, 8]]);
    expect(state.status).toBe('active');
  });

  it('a missing army counts as empty; if both are empty the defender wins', () => {
    const missing = undefined as unknown as Army;
    const one = createBattle({ id: 'm1', kind: 'hero', seed: 1, terrain: 'grass', attacker: side(army(stack('militia', 5)), 'a'), defender: side(missing, 'd') });
    expect(one.events).toEqual([{ type: 'end', winner: 0 }]);
    const none = createBattle({ id: 'm2', kind: 'hero', seed: 1, terrain: 'grass', attacker: side(army(), 'a'), defender: side(missing, 'd') });
    expect(none.events).toEqual([{ type: 'end', winner: 1 }]);
    expect(battleOutcome(none.state)).toMatchObject({ winner: 1, killedHp: [0, 0], losses: [[], []] });
  });
});

// ----- network input fuzz -------------------------------------------------------------------------

const JUNK_HEXES: unknown[] = [
  undefined, null, 5, 'a', {}, [], { c: -1, r: 0 }, { c: 15, r: 0 }, { c: 0, r: 11 }, { c: 1.5, r: 2 },
  { c: Number.NaN, r: 1 }, { c: Infinity, r: 1 }, { c: '3', r: '4' },
];
const JUNK_UIDS: unknown[] = [undefined, null, -1, 0, 999, 1.5, '1', Number.NaN, {}];
const JUNK_SPELLS: unknown[] = ['meteor', '__proto__', 'toString', 'constructor', 'hasOwnProperty', undefined, 7, null];
const TYPES = ['move', 'attack', 'shoot', 'wait', 'defend', 'cast', 'retreat', 'auto', 'bogus', '', undefined];

function junkAction(state: BattleState, rng: Rng): BattleAction {
  if (rng.chance(0.03)) return rng.pick([null, undefined, 42, 'defend', []]) as unknown as BattleAction;
  const type = rng.pick(TYPES);
  const hex = rng.chance(0.25) ? rng.pick(JUNK_HEXES) : { c: rng.int(0, 14), r: rng.int(0, 10) };
  const uid = rng.chance(0.25) ? rng.pick(JUNK_UIDS) : rng.pick(state.units).uid;
  const spell = rng.chance(0.25) ? rng.pick(JUNK_SPELLS) : rng.pick(SPELL_LIST).id;
  return { type, to: hex, target: type === 'cast' ? hex : uid, from: rng.chance(0.5) ? undefined : hex, spell, on: rng.chance(0.5) } as unknown as BattleAction;
}

describe('malformed actions', () => {
  it('validation never throws, applyAction throws exactly when validation fails, invariants hold', () => {
    const rng = new Rng(2024);
    let applied = 0;
    let rejected = 0;
    for (let b = 0; b < 60; b++) {
      const { state } = createBattle({
        id: `j${b}`, kind: 'hero', seed: rng.int(0, 1e9), terrain: 'grass',
        attacker: { playerId: 'a', name: 'A', color: 0, hero: rng.chance(0.7) ? randomHero(rng) : null, army: randomArmy(rng), auto: false },
        defender: { playerId: rng.chance(0.5) ? 'd' : null, name: 'D', color: 1, hero: rng.chance(0.5) ? randomHero(rng) : null, army: randomArmy(rng), auto: false, defenseBonus: rng.int(0, 6) },
      });
      for (let step = 0; step < 300 && state.status === 'active'; step++) {
        const active = activeUnit(state) as BattleUnit;
        const action = rng.chance(0.6) ? junkAction(state, rng) : chooseAIAction(state, active.side);
        const side = (rng.chance(0.9) ? active.side : 1 - active.side) as 0 | 1;
        const error = validateAction(state, side, action);
        if (error !== null) {
          expect(typeof error).toBe('string');
          const before = JSON.stringify(state);
          expect(() => applyAction(state, side, action)).toThrow(error);
          expect(JSON.stringify(state)).toBe(before); // rejected actions change nothing
          rejected++;
          continue;
        }
        applyAction(state, side, action);
        applied++;
        const broken = violation(state);
        if (broken) throw new Error(`battle ${b}, step ${step}: ${broken} after ${JSON.stringify(action)}`);
      }
    }
    expect(applied).toBeGreaterThan(1000);
    expect(rejected).toBeGreaterThan(1000);
  }, 60_000);

  it('read-only queries accept any unit, dead or alive, and any spell', () => {
    const state = battle(
      { army: army(stack('ember_wraith', 5), stack('longbowman', 10)), hero: randomHero(new Rng(1)) },
      { army: army(stack('ashwing', 1), stack('thornling', 20)), hero: randomHero(new Rng(2)) },
    );
    unit(state, 2).count = 0; // a dead unit
    for (const a of [...state.units.map((u) => u.uid), 0, 99]) {
      expect(reachableHexes(state, a)).toBeInstanceOf(Map);
      expect(Array.isArray(meleeTargets(state, a))).toBe(true);
      for (const t of [...state.units.map((u) => u.uid), 99]) {
        for (const ranged of [true, false]) {
          const e = estimateDamage(state, a, t, ranged);
          expect(Number.isInteger(e.min) && Number.isInteger(e.max) && e.min <= e.max).toBe(true);
        }
      }
    }
    for (const spell of [...SPELL_LIST.map((s) => s.id), 'meteor' as SpellId, '__proto__' as SpellId]) {
      for (const side of [0, 1] as const) expect(Array.isArray(validTargets(state, side, spell))).toBe(true);
    }
  });
});

// ----- persistence --------------------------------------------------------------------------------

describe('JSON persistence', () => {
  it('a battle continued from a JSON copy replays identically (AI decisions included)', () => {
    const rng = new Rng(77);
    for (let b = 0; b < 12; b++) {
      const { state } = createBattle({
        id: `p${b}`, kind: 'hero', seed: rng.int(0, 1e9), terrain: 'grass',
        attacker: { playerId: 'a', name: 'A', color: 0, hero: randomHero(rng), army: randomArmy(rng), auto: true },
        defender: { playerId: 'd', name: 'D', color: 1, hero: randomHero(rng), army: randomArmy(rng), auto: true },
      });
      let copy = JSON.parse(JSON.stringify(state)) as BattleState;
      let steps = 0;
      while (state.status === 'active' && steps++ < 5000) {
        const side = (activeUnit(state) as BattleUnit).side;
        const action = chooseAIAction(state, side);
        expect(chooseAIAction(copy, side)).toEqual(action);
        expect(applyAction(copy, side, action)).toEqual(applyAction(state, side, action));
        expect(copy).toEqual(state);
        copy = JSON.parse(JSON.stringify(copy)) as BattleState; // persisted again after every action
      }
      expect(state.status).toBe('finished');
      expect(battleOutcome(copy)).toEqual(battleOutcome(state));
    }
  });
});

// ----- kill attribution -----------------------------------------------------------------------------

/**
 * killedHp recomputed from the event stream the clients receive: every kill in an attack, shot, splash or
 * spell is credited to the acting side (spells: the side of the preceding 'cast') unless the victim is
 * on that same side.
 */
function killedHpFromEvents(state: BattleState, events: readonly BattleEvent[]): { killed: [number, number]; friendly: number } {
  const killed: [number, number] = [0, 0];
  let friendly = 0;
  let caster: 0 | 1 = 0;
  for (const e of events) {
    let by: 0 | 1;
    let victim: BattleUnit;
    if (e.type === 'cast') {
      caster = e.side;
      continue;
    } else if (e.type === 'attack' || e.type === 'shoot' || e.type === 'splash') {
      by = unit(state, e.uid).side;
      victim = unit(state, e.target);
    } else if (e.type === 'spellDamage') {
      by = caster;
      victim = unit(state, e.uid);
    } else continue;
    if (e.kills <= 0) continue;
    if (victim.side === by) friendly += e.kills;
    else killed[by] += e.kills * creatureHp(victim);
  }
  return { killed, friendly };
}

describe('kill attribution', () => {
  it('killedHp equals the enemy kills reported by the events, friendly fire excluded', () => {
    // Breathers, Starfall casters and life drainers make friendly fire and revivals common.
    const pool = ['ashwing', 'frost_giant', 'ember_wraith', 'militia', 'thrall', 'longbowman', 'oakheart', 'grove_hound', 'cave_troll'];
    const rng = new Rng(9001);
    let friendly = 0;
    for (let b = 0; b < 40; b++) {
      const caster = (): BattleHero => hero({ spells: ['starfall', 'mending', 'storm_chain'], mana: 200, power: rng.int(1, 8), luck: rng.int(0, 3) });
      const { state, events } = createBattle({
        id: `k${b}`, kind: 'hero', seed: rng.int(0, 1e9), terrain: 'grass',
        attacker: { playerId: 'a', name: 'A', color: 0, hero: caster(), army: randomArmy(rng, pool, 40), auto: true },
        defender: { playerId: 'd', name: 'D', color: 1, hero: caster(), army: randomArmy(rng, pool, 40), auto: true },
      });
      const log = [...events];
      while (state.status === 'active') {
        const side = (activeUnit(state) as BattleUnit).side;
        log.push(...applyAction(state, side, chooseAIAction(state, side)));
      }
      const expected = killedHpFromEvents(state, log);
      friendly += expected.friendly;
      expect(battleOutcome(state).killedHp).toEqual(expected.killed);
    }
    expect(friendly).toBeGreaterThan(0); // the sample really contains friendly-fire kills
  });
});
