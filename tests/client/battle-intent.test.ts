// Battle view layout + hover intent (client/views/battle/layout.ts, intent.ts).
import { describe, expect, it } from 'vitest';
import { applyAction, createBattle, validateAction, activeUnit } from '../../shared/battle/engine';
import { chooseAIAction } from '../../shared/battle/ai';
import { hexNeighbor, hexToPixel, hexIndex, HEX_COUNT, hexFromIndex } from '../../shared/hex';
import type { Army, ArmyStack, BattleAction, BattleHero, BattleState } from '../../shared/types';
import { computeLayout, defaultInsets, directionAngle, hexAtPoint, hexCenter, sectorDirection } from '../../client/views/battle/layout';
import { actionIntent, chooseStrikeHex, estimateRetaliation, spellIntent, turnInfo } from '../../client/views/battle/intent';
import { nextRoundOrder, turnOrder } from '../../client/views/battle/order';

function army(...stacks: ArmyStack[]): Army {
  const a: Army = [null, null, null, null, null, null, null];
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

function hero(overrides: Partial<BattleHero> = {}): BattleHero {
  return {
    id: 'h', name: 'Hero', faction: 'dominion', heroClass: 'x', portrait: 1, level: 3, attack: 1, defense: 1,
    power: 3, knowledge: 3, mana: 50, spells: ['firebolt', 'storm_chain', 'starfall', 'ironhide'], skills: [],
    morale: 0, luck: 0, spellDamagePct: 0, ...overrides,
  };
}

function battle(seed: number): BattleState {
  return createBattle({
    id: 'b', kind: 'hero', seed, terrain: 'grass',
    attacker: { playerId: 'p1', name: 'A', color: 0, hero: hero(), army: army({ creature: 'militia', count: 20 }, { creature: 'longbowman', count: 10 }, { creature: 'lancer', count: 4 }, { creature: 'skyguard', count: 2 }), auto: false },
    defender: { playerId: null, name: 'Wolves', color: -1, hero: null, army: army({ creature: 'dire_wolf', count: 12 }, { creature: 'brigand', count: 20 }, { creature: 'cave_troll', count: 3 }), auto: true },
  }).state;
}

describe('battle layout', () => {
  it('fits the grid into the viewport above the console', () => {
    const l = computeLayout(1440, 900, defaultInsets(1440, 900, 112));
    expect(l.size).toBeGreaterThan(30);
    expect(l.ox).toBeGreaterThanOrEqual(0);
    expect(l.oy + l.gridH).toBeLessThanOrEqual(900 - 112);
    expect(l.ox + l.gridW).toBeLessThanOrEqual(1440);
  });

  it('round-trips hex centers through hexAtPoint', () => {
    const l = computeLayout(1280, 720, defaultInsets(1280, 720, 100));
    for (let i = 0; i < HEX_COUNT; i++) {
      const h = hexFromIndex(i);
      const p = hexCenter(l, h.c, h.r);
      expect(hexAtPoint(l, p.x, p.y)).toEqual(h);
    }
  });

  it('maps the mouse sector to the neighbor across that hex side', () => {
    for (const c of [3, 4]) {
      for (const r of [4, 5]) {
        const center = hexToPixel(c, r, 1);
        for (let d = 0; d < 6; d++) {
          const n = hexNeighbor({ c, r }, d);
          const p = hexToPixel(n.c, n.r, 1);
          expect(sectorDirection(p.x - center.x, p.y - center.y)).toBe(d);
          const a = directionAngle(d);
          expect(Math.cos(a)).toBeCloseTo((p.x - center.x) / Math.hypot(p.x - center.x, p.y - center.y), 6);
          expect(Math.sin(a)).toBeCloseTo((p.y - center.y) / Math.hypot(p.x - center.x, p.y - center.y), 6);
        }
      }
    }
  });
});

describe('battle intent', () => {
  it('strike hex follows the hovered side, else the angularly closest legal side', () => {
    const target = { c: 5, r: 5 };
    const all = [0, 1, 2, 3, 4, 5].map((d) => hexNeighbor(target, d));
    for (let d = 0; d < 6; d++) expect(chooseStrikeHex(target, all, directionAngle(d))?.dirFromTarget).toBe(d);
    const onlyWest = [hexNeighbor(target, 3)];
    expect(chooseStrikeHex(target, onlyWest, directionAngle(0))?.from).toEqual(onlyWest[0]);
    const eastish = [hexNeighbor(target, 1), hexNeighbor(target, 4)];
    expect(chooseStrikeHex(target, eastish, directionAngle(0) - 0.2)?.dirFromTarget).toBe(1);
  });

  it('every intent the view offers is a legal action for the engine', () => {
    let checked = 0;
    for (let seed = 1; seed <= 8; seed++) {
      const state = battle(seed);
      for (let guard = 0; guard < 120 && state.status === 'active'; guard++) {
        const unit = activeUnit(state)!;
        if (unit.side === 0) {
          const info = turnInfo(state, 0)!;
          expect(info).not.toBeNull();
          for (let i = 0; i < HEX_COUNT; i += 3) {
            const hex = hexFromIndex(i);
            for (const angle of [0, 1, 2.2, -1.4]) {
              const intent = actionIntent(state, info, hex, angle);
              let action: BattleAction | null = null;
              if (intent.kind === 'move') action = { type: 'move', to: intent.to };
              if (intent.kind === 'melee') action = { type: 'attack', target: intent.target, from: intent.from };
              if (intent.kind === 'shoot') action = { type: 'shoot', target: intent.target };
              if (action) {
                expect(validateAction(state, 0, action)).toBeNull();
                checked++;
              }
            }
          }
        }
        applyAction(state, unit.side, chooseAIAction(state, unit.side));
      }
    }
    expect(checked).toBeGreaterThan(200);
  });

  it('spell intents preview targets and damage', () => {
    const state = battle(3);
    const enemy = state.units.find((u) => u.side === 1)!;
    const own = state.units.find((u) => u.side === 0)!;
    const fire = spellIntent(state, 0, 'firebolt', enemy);
    expect(fire.kind).toBe('spell');
    if (fire.kind === 'spell') expect(fire.hits[0].damage).toBe(15 + 10 * 3);
    expect(spellIntent(state, 0, 'firebolt', own).kind).toBe('blocked');
    const chain = spellIntent(state, 0, 'storm_chain', enemy);
    if (chain.kind === 'spell') expect(chain.hits.length).toBe(3);
    const star = spellIntent(state, 0, 'starfall', { c: 7, r: 5 });
    if (star.kind === 'spell') expect(star.area.length).toBe(7);
    expect(spellIntent(state, 0, 'ironhide', own).kind).toBe('spell');
    expect(hexIndex(own.c, own.r)).toBeGreaterThanOrEqual(0);
  });

  it('turn order starts with the active unit and predicts the next round', () => {
    const state = battle(5);
    const entries = turnOrder(state);
    expect(entries[0].uid).toBe(state.active);
    expect(entries[0].active).toBe(true);
    expect(entries.filter((e) => e.round === 0).map((e) => e.uid)).toEqual(state.queue);
    expect(nextRoundOrder(state).length).toBe(state.units.filter((u) => u.count > 0).length);
  });
});

describe('retaliation estimate', () => {
  const st = battle(7);
  const attacker = st.units.find((u) => u.side === 0 && u.creature === 'militia')!;
  const target = st.units.find((u) => u.side === 1 && u.creature === 'brigand')!;
  const est = (min: number, max: number) => ({ min, max, killsMin: 0, killsMax: 0 });

  it('spans the strongest to the weakest hit when the stack always survives', () => {
    const r = estimateRetaliation(st, attacker, target, est(10, 30))!;
    expect(r.maybe).toBe(false);
    expect(r.min).toBeGreaterThan(0);
    expect(r.max).toBeGreaterThanOrEqual(r.min);
  });

  it('marks a retaliation that only follows a weak hit', () => {
    const r = estimateRetaliation(st, attacker, target, est(10, 100000))!;
    expect(r.maybe).toBe(true);
    expect(r.min).toBe(0);
    expect(r.killsMin).toBe(0);
    expect(r.max).toBeGreaterThan(0);
  });

  it('is null when even the weakest hit destroys the stack', () => {
    expect(estimateRetaliation(st, attacker, target, est(100000, 200000))).toBeNull();
  });
});
