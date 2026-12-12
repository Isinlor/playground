// Damage formula (SPEC 2.8): base rolls, attack/defense multiplier and caps, hero skills, penalties,
// curse, charge, luck, defending, damage application and UI estimates.
import { describe, expect, it } from 'vitest';
import {
  applyDamage, attackDefenseMultiplier, computeStrikeDamage, defendedDefense, effectiveStats, floorDamage,
  healUnit, simulateDamage, spellDamage,
} from '../../shared/battle/damage';
import { applyAction, createBattle, estimateDamage } from '../../shared/battle/engine';
import { Rng } from '../../shared/rng';
import type { Army, ArmyStack, BattleHero, BattleState, BattleUnit, SkillEntry } from '../../shared/types';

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

function battle(attacker: SideSpec, defender: SideSpec, seed = 7): BattleState {
  const side = (s: SideSpec, name: string, id: string) => ({
    playerId: s.playerId === undefined ? id : s.playerId, name, color: 0, hero: s.hero ?? null,
    army: s.army, auto: false, defenseBonus: s.defenseBonus,
  });
  return createBattle({
    id: 'b', kind: 'hero', seed, terrain: 'grass',
    attacker: side(attacker, 'Attacker', 'p1'), defender: side(defender, 'Defender', 'p2'),
  }).state;
}

/** One stack per side: returns [state, attackerUnit, defenderUnit]. */
function duel(a: ArmyStack, d: ArmyStack, opts: { aHero?: BattleHero; dHero?: BattleHero; dPlayer?: string | null } = {}): [BattleState, BattleUnit, BattleUnit] {
  const s = battle({ army: army(a), hero: opts.aHero }, { army: army(d), hero: opts.dHero, playerId: opts.dPlayer });
  return [s, s.units[0], s.units[1]];
}

function rolls(n: number, f: (rng: Rng) => number): number[] {
  const out: number[] = [];
  for (let i = 0; i < n; i++) out.push(f(new Rng(1000 + i * 7919)));
  return out;
}

const valor = { id: 'valor' as const, rounds: 3, value: 1 };
const skill = (id: SkillEntry['id'], level: 1 | 2 | 3): SkillEntry => ({ id, level });

// ----- tests ---------------------------------------------------------------------------------

describe('attack/defense multiplier', () => {
  it('adds 5% per point of attack advantage, capped at 3.0', () => {
    expect(attackDefenseMultiplier(10, 10)).toBe(1);
    expect(attackDefenseMultiplier(14, 10)).toBeCloseTo(1.2, 10);
    expect(attackDefenseMultiplier(50, 10)).toBe(3);
    expect(attackDefenseMultiplier(500, 0)).toBe(3);
  });

  it('removes 2.5% per point of defense advantage, floored at 0.3', () => {
    expect(attackDefenseMultiplier(10, 14)).toBeCloseTo(0.9, 10);
    expect(attackDefenseMultiplier(0, 28)).toBeCloseTo(0.3, 10);
    expect(attackDefenseMultiplier(0, 100)).toBe(0.3);
  });

  it('defending raises defense by 30%, rounded up', () => {
    expect(defendedDefense(5)).toBe(7); // 6.5 -> 7
    expect(defendedDefense(10)).toBe(13);
    expect(defendedDefense(0)).toBe(0);
    expect(defendedDefense(7)).toBe(10); // 9.1 -> 10
  });

  it('floors with a guard against floating point error', () => {
    expect(floorDamage(114.99999999999999)).toBe(115);
    expect(floorDamage(29.25)).toBe(29);
  });
});

describe('computeStrikeDamage', () => {
  it('stacks of up to 10 roll once and multiply by count (known stats)', () => {
    // 10 Militia (att 4, 1-3) vs Militia (def 5): A < D -> x0.975. base in {10, 20, 30}.
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 });
    const seen = new Set(rolls(300, (rng) => computeStrikeDamage(s, a, t, { ranged: false, rng }).damage));
    expect([...seen].sort((x, y) => x - y)).toEqual([9, 19, 29]);
  });

  it('stacks above 10 use the average of 10 rolls', () => {
    // 20 Militia: base = 20 * sum(10 rolls)/10 = 2*sum, sum in [10, 30] -> damage = floor(2*sum*0.975)
    const [s, a, t] = duel({ creature: 'militia', count: 20 }, { creature: 'militia', count: 10 });
    const allowed = new Set<number>();
    for (let sum = 10; sum <= 30; sum++) allowed.add(Math.floor(2 * sum * 0.975 + 1e-9));
    const values = rolls(400, (rng) => computeStrikeDamage(s, a, t, { ranged: false, rng }).damage);
    for (const v of values) expect(allowed.has(v)).toBe(true);
    // averaging concentrates the distribution around the mean (39) - extremes are vanishingly rare
    const mean = values.reduce((x, y) => x + y, 0) / values.length;
    expect(mean).toBeGreaterThan(35);
    expect(mean).toBeLessThan(43);
    expect(Math.min(...values)).toBeGreaterThan(19);
    expect(Math.max(...values)).toBeLessThan(58);
  });

  it('stays within [count*min, count*max] x multiplier for every creature pair', () => {
    const [s, a, t] = duel({ creature: 'grove_hound', count: 37 }, { creature: 'oakheart', count: 3 });
    const st = effectiveStats(s, a);
    const mult = attackDefenseMultiplier(st.attack, effectiveStats(s, t).defense);
    for (const v of rolls(300, (rng) => computeStrikeDamage(s, a, t, { ranged: false, rng }).damage)) {
      expect(v).toBeGreaterThanOrEqual(Math.floor(37 * 2 * mult));
      expect(v).toBeLessThanOrEqual(Math.floor(37 * 4 * mult));
    }
  });

  it('Valor always deals maximum damage without consuming rolls', () => {
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 });
    a.effects.push({ ...valor });
    const rng = new Rng(5);
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng }).damage).toBe(29); // 30 * 0.975
    expect(rng.state).toBe(5); // neither base roll nor luck roll (luck 0)
    expect(effectiveStats(s, a).minDamage).toBe(3);
  });

  it('caps the multiplier at 3.0 and 0.3', () => {
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 }, { aHero: hero({ attack: 100 }) });
    a.effects.push({ ...valor });
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(1) }).damage).toBe(90);
    const [s2, a2, t2] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 }, { dHero: hero({ defense: 100 }) });
    a2.effects.push({ ...valor });
    expect(computeStrikeDamage(s2, a2, t2, { ranged: false, rng: new Rng(1) }).damage).toBe(9);
  });

  it('applies archery, armor and the far-shot penalty (full formula)', () => {
    // 10 Longbowmen (2-3) with Valor: base 30. A = 6 + 4 (hero) = 10 vs D = 5 -> x1.25.
    // Archery 25% -> x1.25, target armor 5% -> x0.95, distance 14 > 10 -> x0.5. 22.265625 -> 22.
    const [s, a, t] = duel({ creature: 'longbowman', count: 10 }, { creature: 'militia', count: 10 }, {
      aHero: hero({ attack: 4, skills: [skill('archery', 2), skill('offense', 3)] }),
      dHero: hero({ skills: [skill('armor', 1)] }),
    });
    a.effects.push({ ...valor });
    expect([a.c, a.r, t.c, t.r]).toEqual([0, 5, 14, 5]);
    expect(computeStrikeDamage(s, a, t, { ranged: true, rng: new Rng(3) })).toEqual({ damage: 22, lucky: false });
    // at distance 10 there is no far penalty: 44.53 -> 44
    t.c = 10;
    expect(computeStrikeDamage(s, a, t, { ranged: true, rng: new Rng(3) }).damage).toBe(44);
  });

  it('applies offense to melee strikes only', () => {
    // 10 Militia valor: 30 * 0.975 * 1.3 = 38.025
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 }, {
      aHero: hero({ skills: [skill('offense', 3), skill('archery', 3)] }),
    });
    a.effects.push({ ...valor });
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(1) }).damage).toBe(38);
  });

  it('ranged creatures deal half damage in melee unless noMeleePenalty', () => {
    // 10 Longbowmen valor in melee: 30 * 1.05 * 0.5 = 15.75
    const [s, a, t] = duel({ creature: 'longbowman', count: 10 }, { creature: 'militia', count: 10 });
    a.effects.push({ ...valor });
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(1) }).damage).toBe(15);
    // 10 Sunpriests (9-12, att 12) valor: 120 * 1.35 = 162, no penalty
    const [s2, a2, t2] = duel({ creature: 'sunpriest', count: 10 }, { creature: 'militia', count: 10 });
    a2.effects.push({ ...valor });
    expect(computeStrikeDamage(s2, a2, t2, { ranged: false, rng: new Rng(1) }).damage).toBe(162);
  });

  it('curse reduces damage dealt by 30%', () => {
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 });
    a.effects.push({ ...valor }, { id: 'curse', rounds: 2, value: 30 });
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(1) }).damage).toBe(20); // 20.475
  });

  it('charge adds 6% per hex moved, but not on retaliation', () => {
    // 5 Lancers (6-9, att 11) valor = 45; vs def 5 -> x1.3; moved 5 -> x1.3 => 76.05
    const [s, a, t] = duel({ creature: 'lancer', count: 5 }, { creature: 'militia', count: 50 });
    a.effects.push({ ...valor });
    a.movedThisTurn = 5;
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(1) }).damage).toBe(76);
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(1), retaliation: true }).damage).toBe(58);
  });

  it('defending targets use 1.3x defense (rounded up)', () => {
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 });
    a.effects.push({ ...valor });
    t.defending = true;
    expect(effectiveStats(s, t).defense).toBe(7);
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(1) }).damage).toBe(27); // 30 * 0.925
  });

  it('fortification bonus adds to the defending side', () => {
    const s = battle({ army: army({ creature: 'militia', count: 10 }) }, { army: army({ creature: 'militia', count: 10 }), defenseBonus: 4 });
    expect(effectiveStats(s, s.units[1]).defense).toBe(9);
    expect(effectiveStats(s, s.units[0]).defense).toBe(5);
  });

  it('luck doubles damage with 4% chance per point; neutral sides have no luck', () => {
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 }, { aHero: hero({ luck: 3 }) });
    a.effects.push({ ...valor });
    const results = rolls(1000, (rng) => {
      const r = computeStrikeDamage(s, a, t, { ranged: false, rng });
      expect(r.damage).toBe(r.lucky ? 58 : 29);
      return r.lucky ? 1 : 0;
    });
    const lucky = results.reduce((x, y) => x + y, 0);
    expect(lucky).toBeGreaterThan(70); // ~12%
    expect(lucky).toBeLessThan(180);

    const [s2, a2, t2] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 }, { aHero: hero({ luck: 3 }) });
    s2.sides[0].playerId = null; // neutral side: luck 0
    a2.effects.push({ ...valor });
    expect(rolls(200, (rng) => (computeStrikeDamage(s2, a2, t2, { ranged: false, rng }).lucky ? 1 : 0)).every((x) => x === 0)).toBe(true);
  });

  it('a strike always deals at least 1 damage', () => {
    const [s, a, t] = duel({ creature: 'thrall', count: 1 }, { creature: 'colossus', count: 1 }, { dHero: hero({ defense: 60, skills: [skill('armor', 3)] }) });
    a.effects.push({ id: 'curse', rounds: 2, value: 30 });
    expect(computeStrikeDamage(s, a, t, { ranged: false, rng: new Rng(9) }).damage).toBe(1);
  });
});

describe('applying damage and healing', () => {
  it('kills whole creatures and tracks the top creature', () => {
    const [, , t] = duel({ creature: 'militia', count: 1 }, { creature: 'militia', count: 10 });
    expect(applyDamage(t, 25, 10)).toBe(2);
    expect([t.count, t.hpTop]).toEqual([8, 5]);
    expect(applyDamage(t, 4, 10)).toBe(0);
    expect([t.count, t.hpTop]).toEqual([8, 1]);
    expect(applyDamage(t, 1, 10)).toBe(1);
    expect([t.count, t.hpTop]).toEqual([7, 10]);
    expect(applyDamage(t, 1000, 10)).toBe(7);
    expect([t.count, t.hpTop]).toEqual([0, 0]);
  });

  it('simulateDamage reports hp actually removed', () => {
    expect(simulateDamage(3, 4, 10, 100)).toEqual({ count: 0, hpTop: 0, kills: 3, removed: 24 });
    expect(simulateDamage(3, 4, 10, 5)).toEqual({ count: 2, hpTop: 9, kills: 1, removed: 5 });
  });

  it('healing revives creatures but never beyond startCount', () => {
    const [, , t] = duel({ creature: 'militia', count: 1 }, { creature: 'militia', count: 10 });
    t.count = 6;
    t.hpTop = 3; // total 53 of 100
    expect(healUnit(t, 20, 10)).toEqual({ healed: 20, revived: 2 });
    expect([t.count, t.hpTop]).toEqual([8, 3]);
    expect(healUnit(t, 500, 10)).toEqual({ healed: 27, revived: 2 });
    expect([t.count, t.hpTop]).toEqual([10, 10]);
    expect(healUnit(t, 5, 10)).toEqual({ healed: 0, revived: 0 });
  });

  it('ignores NaN damage, floors fractional damage and survives a zero hp-per-creature', () => {
    const [, , t] = duel({ creature: 'militia', count: 1 }, { creature: 'militia', count: 10 });
    expect(applyDamage(t, NaN, 10)).toBe(0);
    expect([t.count, t.hpTop]).toEqual([10, 10]);
    expect(applyDamage(t, -5, 10)).toBe(0);
    expect([t.count, t.hpTop]).toEqual([10, 10]);
    expect(applyDamage(t, 12.9, 10)).toBe(1); // floored to 12
    expect([t.count, t.hpTop]).toEqual([9, 8]);
    expect(simulateDamage(3, 10, 10, 2.5)).toEqual({ count: 3, hpTop: 8, kills: 0, removed: 2 });
    expect(simulateDamage(2, 1, 0, 1)).toEqual({ count: 1, hpTop: 1, kills: 1, removed: 1 }); // hp clamped to 1
    expect(applyDamage(t, Infinity, 10)).toBe(9);
    expect([t.count, t.hpTop]).toEqual([0, 0]);
  });

  it('ignores NaN or negative healing', () => {
    const [, , t] = duel({ creature: 'militia', count: 1 }, { creature: 'militia', count: 10 });
    t.count = 5;
    t.hpTop = 4;
    expect(healUnit(t, NaN, 10)).toEqual({ healed: 0, revived: 0 });
    expect(healUnit(t, -20, 10)).toEqual({ healed: 0, revived: 0 });
    expect([t.count, t.hpTop]).toEqual([5, 4]);
    expect(healUnit(t, Infinity, 10)).toEqual({ healed: 56, revived: 5 }); // capped at startCount
    expect([t.count, t.hpTop]).toEqual([10, 10]);
  });

  it('spell damage scales with power and spell damage percent', () => {
    expect(spellDamage({ power: 3, spellDamagePct: 20 }, 'firebolt')).toBe(54); // 45 * 1.2
    expect(spellDamage({ power: 2, spellDamagePct: 0 }, 'frost_lance')).toBe(55);
    expect(spellDamage({ power: 0, spellDamagePct: 15 }, 'storm_chain')).toBe(34); // 34.5
    expect(spellDamage({ power: 5, spellDamagePct: 0 }, 'valor')).toBe(0);
  });
});

describe('estimateDamage (UI preview)', () => {
  it('returns min/max without luck and the resulting kill range', () => {
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 }, { aHero: hero({ luck: 3 }) });
    const rngBefore = s.rng;
    expect(estimateDamage(s, a.uid, t.uid, false)).toEqual({ min: 9, max: 29, kills: [0, 2] });
    expect(s.rng).toBe(rngBefore);
  });

  it('includes the far-shot penalty for ranged previews', () => {
    const [s, a, t] = duel({ creature: 'longbowman', count: 10 }, { creature: 'militia', count: 10 });
    // A = 6 >= D = 5 -> x1.05, distance 14 -> x0.5: [20*0.525, 30*0.525] = [10.5, 15.75]
    expect(estimateDamage(s, a.uid, t.uid, true)).toEqual({ min: 10, max: 15, kills: [1, 1] });
  });

  it('accounts for charge when the attacker must move to strike', () => {
    const s = battle({ army: army({ creature: 'lancer', count: 5 }) }, { army: army({ creature: 'militia', count: 50 }) });
    s.obstacles = [];
    const [a, t] = s.units;
    a.c = 2; a.r = 5;
    t.c = 8; t.r = 5;
    s.active = a.uid;
    // auto-chosen approach: from (7,5), 5 hexes -> x1.3 charge on top of the x1.3 attack bonus
    const est = estimateDamage(s, a.uid, t.uid, false);
    expect(est).toEqual({ min: 50, max: 76, kills: [5, 7] }); // [30, 45] * 1.69
    expect(estimateDamage(s, a.uid, t.uid, false, { c: 7, r: 5 })).toEqual(est);
    // striking from (8,4) takes 6 hexes -> x1.36 charge: [30, 45] * 1.3 * 1.36 = [53.04, 79.56]
    expect(estimateDamage(s, a.uid, t.uid, false, { c: 8, r: 4 })).toEqual({ min: 53, max: 79, kills: [5, 7] });
    // and the real attack matches the preview bounds
    const events = applyAction(s, 0, { type: 'attack', target: t.uid, from: { c: 7, r: 5 } });
    const strike = events.find((e) => e.type === 'attack');
    expect(strike && strike.type === 'attack' ? strike.damage : -1).toBeGreaterThanOrEqual(est.min);
    expect(strike && strike.type === 'attack' ? strike.damage : 1e9).toBeLessThanOrEqual(est.max);
  });

  it('never adds charge for a strike without movement, whatever movedThisTurn holds', () => {
    // A Lancer next to its target. movedThisTurn still holds 6 hexes from an earlier activation:
    // a strike without moving gets no charge bonus (the engine resets the counter at turn start).
    const s = battle({ army: army({ creature: 'lancer', count: 5 }) }, { army: army({ creature: 'militia', count: 50 }) });
    s.obstacles = [];
    const [a, t] = s.units;
    a.c = 6; a.r = 5;
    t.c = 7; t.r = 5;
    const fresh = estimateDamage(s, a.uid, t.uid, false);
    expect(fresh).toEqual({ min: 39, max: 58, kills: [3, 5] }); // [30, 45] x 1.3, no charge
    a.movedThisTurn = 6;
    expect(estimateDamage(s, a.uid, t.uid, false)).toEqual(fresh);
    expect(estimateDamage(s, a.uid, t.uid, false, { c: 6, r: 5 })).toEqual(fresh);
    // when the Lancer's turn comes, the real strike lands inside the preview
    s.active = a.uid;
    s.queue = [a.uid];
    a.movedThisTurn = 0;
    const events = applyAction(s, 0, { type: 'attack', target: t.uid });
    const strike = events.find((e) => e.type === 'attack');
    const dealt = strike && strike.type === 'attack' ? strike.damage : -1;
    expect(dealt).toBeGreaterThanOrEqual(fresh.min);
    expect(dealt).toBeLessThanOrEqual(fresh.max);
  });

  it('returns zeros for dead or unknown units', () => {
    const [s, a, t] = duel({ creature: 'militia', count: 10 }, { creature: 'militia', count: 10 });
    expect(estimateDamage(s, a.uid, 999, false)).toEqual({ min: 0, max: 0, kills: [0, 0] });
    t.count = 0;
    expect(estimateDamage(s, a.uid, t.uid, false)).toEqual({ min: 0, max: 0, kills: [0, 0] });
  });
});
