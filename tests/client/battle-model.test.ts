// Battle view display model (client/views/battle/model.ts): rewinding a batch of events from the final
// state must reproduce the state before the batch, and replaying it forward must reach the final state.
import { describe, expect, it } from 'vitest';
import { applyAction, createBattle } from '../../shared/battle/engine';
import { chooseAIAction } from '../../shared/battle/ai';
import type { Army, ArmyStack, BattleHero, BattleState } from '../../shared/types';
import { applyEvent, cloneUnits, rewindUnits, sameLayout, snapshotUnits } from '../../client/views/battle/model';

function army(...stacks: ArmyStack[]): Army {
  const a: Army = [null, null, null, null, null, null, null];
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

function hero(overrides: Partial<BattleHero> = {}): BattleHero {
  return {
    id: 'h', name: 'Test Hero', faction: 'covenant', heroClass: 'x', portrait: 1, level: 5,
    attack: 2, defense: 2, power: 4, knowledge: 4, mana: 60,
    spells: ['firebolt', 'storm_chain', 'starfall', 'mending', 'ironhide', 'mire', 'enfeeble', 'fury', 'valor', 'swiftness', 'frost_lance'],
    skills: [], morale: 2, luck: 2, spellDamagePct: 0, ...overrides,
  };
}

function newBattle(seed: number): BattleState {
  return createBattle({
    id: 'b' + seed, kind: 'hero', seed, terrain: 'grass',
    attacker: { playerId: 'p1', name: 'A', color: 0, hero: hero(), army: army({ creature: 'ember_wraith', count: 9 }, { creature: 'hexcaster', count: 14 }, { creature: 'ashwing', count: 1 }, { creature: 'thrall', count: 40 }), auto: true },
    defender: { playerId: 'p2', name: 'B', color: 1, hero: hero({ id: 'h2', faction: 'sylvan' }), army: army({ creature: 'thornling', count: 30 }, { creature: 'briar_archer', count: 12 }, { creature: 'oakheart', count: 2 }, { creature: 'grove_hound', count: 10 }), auto: true },
  }).state;
}

describe('battle display model', () => {
  it('rewinds and replays every AI action batch exactly', () => {
    let batches = 0;
    for (let seed = 1; seed <= 12; seed++) {
      const state = newBattle(seed);
      for (let guard = 0; guard < 400 && state.status === 'active'; guard++) {
        const before = snapshotUnits(state);
        const side = state.units.find((u) => u.uid === state.active)!.side;
        const events = applyAction(state, side, chooseAIAction(state, side));
        const after = snapshotUnits(state);
        const rewound = rewindUnits(after, events, before);
        expect(sameLayout(rewound, before)).toBe(true);
        const forward = cloneUnits(before);
        for (const ev of events) applyEvent(forward, ev);
        expect(sameLayout(forward, after)).toBe(true);
        for (const [uid, u] of forward) expect([...u.effects].sort()).toEqual([...after.get(uid)!.effects].sort());
        batches++;
      }
    }
    expect(batches).toBeGreaterThan(50);
  });

  it('rewinds several batches at once (first message after a reconnect)', () => {
    const state = newBattle(99);
    const before = snapshotUnits(state);
    const all = [];
    for (let i = 0; i < 25 && state.status === 'active'; i++) {
      const side = state.units.find((u) => u.uid === state.active)!.side;
      all.push(...applyAction(state, side, chooseAIAction(state, side)));
    }
    expect(sameLayout(rewindUnits(snapshotUnits(state), all), before)).toBe(true);
  });
});
