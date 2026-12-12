// Battle AI (SPEC 2.8 "AI"): sensible choices in constructed situations, legality, speed,
// determinism, and a fuzz run of hundreds of AI-vs-AI battles with random armies drawn from every
// creature that must all finish with a winner without applyAction ever throwing.
import { describe, expect, it } from 'vitest';
import { chooseAIAction } from '../../shared/battle/ai';
import { creatureHp } from '../../shared/battle/damage';
import {
  activeUnit, applyAction, battleOutcome, createBattle, type CreateBattleParams, meleeTargets, unitAt, validateAction,
} from '../../shared/battle/engine';
import { CREATURE_LIST } from '../../shared/data/creatures';
import { SKILL_LIST } from '../../shared/data/skills';
import { SPELL_LIST } from '../../shared/data/spells';
import { hexBehind, hexIndex } from '../../shared/hex';
import { Rng } from '../../shared/rng';
import type {
  Army, ArmyStack, BattleAction, BattleEvent, BattleHero, BattleKind, BattleState, BattleUnit, Hex, TerrainId,
} from '../../shared/types';
import { TERRAIN_IDS } from '../../shared/types';

// ----- fixtures --------------------------------------------------------------------------

function army(...stacks: (ArmyStack | null)[]): Army {
  const a: Army = [null, null, null, null, null, null, null];
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

function hero(overrides: Partial<BattleHero> = {}): BattleHero {
  return {
    id: 'h', name: 'Test Hero', faction: 'sylvan', heroClass: 'druid', portrait: 1, level: 1,
    attack: 0, defense: 0, power: 0, knowledge: 0, mana: 0, spells: [], skills: [], morale: 0, luck: 0,
    spellDamagePct: 0, ...overrides,
  };
}

const stack = (creature: string, count: number): ArmyStack => ({ creature, count });

interface SideSpec { army: Army; hero?: BattleHero | null; playerId?: string | null }

function battle(attacker: SideSpec, defender: SideSpec, seed = 11): BattleState {
  const side = (s: SideSpec, name: string, id: string) => ({
    playerId: s.playerId === undefined ? id : s.playerId, name, color: 0, hero: s.hero ?? null, army: s.army, auto: true,
  });
  return createBattle({ id: 'b', kind: 'hero', seed, terrain: 'grass', attacker: side(attacker, 'A', 'p1'), defender: side(defender, 'D', 'p2') }).state;
}

function unit(state: BattleState, uid: number): BattleUnit {
  const u = state.units.find((x) => x.uid === uid);
  if (!u) throw new Error(`no unit ${uid}`);
  return u;
}

function arrange(state: BattleState, positions: Record<number, [number, number]>, active?: number): void {
  state.obstacles = [];
  for (const [uid, [c, r]] of Object.entries(positions)) {
    unit(state, Number(uid)).c = c;
    unit(state, Number(uid)).r = r;
  }
  if (active !== undefined) {
    state.active = active;
    state.queue = [active];
  }
}

/** Plays the battle to the end with the AI on both sides. */
function autoplay(state: BattleState, maxSteps = 20_000): { events: BattleEvent[]; decisions: number; maxMs: number } {
  const events: BattleEvent[] = [];
  let decisions = 0;
  let maxMs = 0;
  while (state.status === 'active') {
    const side = (activeUnit(state) as BattleUnit).side;
    const t0 = performance.now();
    const action = chooseAIAction(state, side);
    maxMs = Math.max(maxMs, performance.now() - t0);
    events.push(...applyAction(state, side, action));
    if (++decisions > maxSteps) throw new Error('battle did not finish');
  }
  return { events, decisions, maxMs };
}

// ----- random battles ------------------------------------------------------------------------

const TIER_MAX_COUNT = [0, 150, 90, 60, 35, 20, 10, 6];

function randomArmy(rng: Rng, forced?: string): Army {
  const a: Army = [null, null, null, null, null, null, null];
  const stacks = rng.int(1, 7);
  const slots = rng.shuffle([0, 1, 2, 3, 4, 5, 6]).slice(0, stacks);
  slots.forEach((slot, i) => {
    const def = i === 0 && forced ? CREATURE_LIST.find((c) => c.id === forced) ?? rng.pick(CREATURE_LIST) : rng.pick(CREATURE_LIST);
    a[slot] = stack(def.id, rng.int(1, TIER_MAX_COUNT[def.tier]));
  });
  return a;
}

function randomHero(rng: Rng, id: string): BattleHero | null {
  if (rng.chance(0.4)) return null;
  return hero({
    id, name: `Hero ${id}`, level: rng.int(1, 25),
    attack: rng.int(0, 12), defense: rng.int(0, 12), power: rng.int(0, 10), knowledge: rng.int(0, 10),
    mana: rng.int(0, 80),
    spells: SPELL_LIST.filter(() => rng.chance(0.45)).map((s) => s.id), // includes adventure spells
    skills: SKILL_LIST.filter(() => rng.chance(0.3)).map((s) => ({ id: s.id, level: rng.int(1, 3) as 1 | 2 | 3 })),
    morale: rng.int(-3, 3), luck: rng.int(0, 3), spellDamagePct: rng.int(0, 50),
  });
}

function randomBattle(seed: number): CreateBattleParams {
  const rng = new Rng(seed);
  // cycle through the roster so every creature is guaranteed to take part
  const forcedA = CREATURE_LIST[seed % CREATURE_LIST.length].id;
  const forcedB = CREATURE_LIST[(seed * 7 + 3) % CREATURE_LIST.length].id;
  const kinds: BattleKind[] = ['monster', 'hero', 'town'];
  const kind = rng.pick(kinds);
  return {
    id: `fuzz-${seed}`, kind, seed: rng.int(0, 2 ** 31), terrain: rng.pick(TERRAIN_IDS) as TerrainId,
    attacker: { playerId: 'p1', name: 'A', color: 0, hero: randomHero(rng, 'a'), army: randomArmy(rng, forcedA), auto: true },
    defender: {
      playerId: kind === 'monster' ? null : 'p2', name: 'D', color: 1,
      hero: kind === 'monster' ? null : randomHero(rng, 'd'), army: randomArmy(rng, forcedB), auto: true,
      defenseBonus: kind === 'town' ? rng.int(0, 6) : 0,
    },
  };
}

/** Structural invariants that must hold after every action. Returns a description of the first violation. */
function checkInvariants(state: BattleState): string | null {
  const seen = new Set<number>();
  for (const u of state.units) {
    if (u.count < 0 || u.count > u.startCount) return `unit ${u.uid} count ${u.count}/${u.startCount}`;
    if (u.count === 0) continue;
    const i = hexIndex(u.c, u.r);
    if (u.c < 0 || u.c > 14 || u.r < 0 || u.r > 10) return `unit ${u.uid} out of bounds`;
    if (seen.has(i)) return `two units on hex ${i}`;
    if (state.obstacles.includes(i)) return `unit ${u.uid} on an obstacle`;
    seen.add(i);
    if (u.hpTop < 1 || u.hpTop > creatureHp(u)) return `unit ${u.uid} hpTop ${u.hpTop}`;
    if (u.shots < 0) return `unit ${u.uid} shots ${u.shots}`;
  }
  for (const s of state.sides) if (s.hero && s.hero.mana < 0) return 'negative mana';
  if (state.status === 'active') {
    const a = activeUnit(state);
    if (!a) return 'active battle without an active unit';
    if (state.queue[0] !== a.uid) return 'queue[0] is not the active unit';
    if (a.acted) return 'active unit already acted';
    if (new Set(state.queue).size !== state.queue.length) return 'duplicate uid in queue';
  } else if (state.winner === null) {
    return 'finished without a winner';
  }
  return null;
}

// ----- behavior -------------------------------------------------------------------------------

describe('AI choices', () => {
  it('ranged units shoot, preferring the most valuable kill', () => {
    // 20 Longbowmen; enemies: a nearly dead Radiant Colossus and 50 Cinder Thralls
    const state = battle({ army: army(stack('longbowman', 20)) }, { army: army(stack('colossus', 1), stack('thrall', 50)) });
    arrange(state, { 1: [0, 5], 2: [12, 2], 3: [10, 8] }, 1);
    unit(state, 2).hpTop = 5;
    expect(chooseAIAction(state, 0)).toEqual({ type: 'shoot', target: 2 });
  });

  it('focuses on the stack where it kills the most value', () => {
    // 10 Skyguards can reach both: 30 militia, or 6 wounded Lancers (top lancer at 5 hp)
    const state = battle({ army: army(stack('skyguard', 10)) }, { army: army(stack('militia', 30), stack('lancer', 6)) });
    arrange(state, { 1: [5, 5], 2: [8, 3], 3: [8, 7] }, 1);
    unit(state, 3).hpTop = 5;
    const action = chooseAIAction(state, 0);
    expect(action).toMatchObject({ type: 'attack', target: 3 });
  });

  it('fliers pick off enemy shooters', () => {
    const state = battle({ army: army(stack('skyguard', 4)) }, { army: army(stack('militia', 25), stack('sunpriest', 6)) });
    arrange(state, { 1: [3, 5], 2: [5, 5], 3: [11, 2] }, 1);
    expect(chooseAIAction(state, 0)).toMatchObject({ type: 'attack', target: 3 });
  });

  it('avoids suicidal retaliation trades: waits, then holds', () => {
    // 5 Militia next to 40 Shieldwardens (unlimited retaliation)
    const state = battle({ army: army(stack('shieldwarden', 40)) }, { army: army(stack('militia', 5)) });
    arrange(state, { 1: [6, 5], 2: [7, 5] }, 2);
    expect(chooseAIAction(state, 1)).toEqual({ type: 'wait' });
    unit(state, 2).waited = true;
    expect(chooseAIAction(state, 1)).toEqual({ type: 'defend' });
  });

  it('attacks when the trade is favorable', () => {
    const state = battle({ army: army(stack('militia', 5)) }, { army: army(stack('pyre_knight', 8)) });
    arrange(state, { 1: [9, 5], 2: [13, 5] }, 2);
    expect(chooseAIAction(state, 1)).toMatchObject({ type: 'attack', target: 1 });
  });

  it('does not attack from a hex where the retaliating breath would scorch an ally behind it', () => {
    // 10 Skyguards (no charge/breath: every hex next to the giants scores the same) vs 2 Frost Giants,
    // which survive the strike and retaliate with breath into the hex behind the attacker.
    const state = battle({ army: army(stack('skyguard', 10), stack('militia', 20)) }, { army: army(stack('frost_giant', 2)) });
    arrange(state, { 1: [2, 4], 2: [0, 0], 3: [7, 4] }, 1);
    const giant = { c: 7, r: 4 };
    const option = meleeTargets(state, 1).find((t) => t.target === 3);
    const first = option?.from[0] as Hex;
    expect(first).toEqual({ c: 6, r: 4 }); // the nearest hex: what a breath-blind AI picks
    const behind = hexBehind(giant, first) as Hex;
    unit(state, 2).c = behind.c; // own Militia right behind it
    unit(state, 2).r = behind.r;
    const action = chooseAIAction(state, 0);
    expect(action).toMatchObject({ type: 'attack', target: 3 });
    const from = action.type === 'attack' ? (action.from as Hex) : first;
    expect(unitAt(state, hexBehind(giant, from) as Hex)).toBeNull();
    const events = applyAction(state, 0, action);
    expect(events.some((e) => e.type === 'attack' && e.retaliation)).toBe(true);
    expect(events.filter((e) => e.type === 'splash')).toEqual([]);
  });

  it('advances toward the enemy when nothing is in reach (after waiting once)', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('brigand', 10)) });
    arrange(state, { 1: [0, 5], 2: [14, 5] }, 1);
    expect(chooseAIAction(state, 0)).toEqual({ type: 'wait' }); // the brigands have not moved yet
    unit(state, 1).waited = true;
    const action = chooseAIAction(state, 0);
    expect(action.type).toBe('move');
    expect(action.type === 'move' ? action.to.c : 0).toBe(4); // 4 hexes straight toward the enemy
  });

  it('casts a damage spell that kills, on the most valuable target', () => {
    const state = battle(
      { army: army(stack('militia', 10)), hero: hero({ spells: ['firebolt', 'farsight'], mana: 20, power: 5 }) },
      { army: army(stack('militia', 30), stack('verdant_wyrm', 1)) },
    );
    arrange(state, { 1: [0, 5], 2: [14, 2], 3: [14, 8] }, 1);
    unit(state, 3).hpTop = 60; // firebolt deals 65
    expect(chooseAIAction(state, 0)).toEqual({ type: 'cast', spell: 'firebolt', target: { c: 14, r: 8 } });
  });

  it('prefers the spell with the best value (storm chain over firebolt on a crowd)', () => {
    const state = battle(
      { army: army(stack('militia', 10)), hero: hero({ spells: ['firebolt', 'storm_chain'], mana: 40, power: 4 }) },
      { army: army(stack('thrall', 20), stack('thrall', 20), stack('thrall', 20), stack('thrall', 20)) },
    );
    const action = chooseAIAction(state, 0);
    expect(action).toMatchObject({ type: 'cast', spell: 'storm_chain' });
  });

  it('does not waste damage spells that kill nothing; buffs a high-value stack instead', () => {
    const state = battle(
      { army: army(stack('colossus', 2), stack('militia', 3)), hero: hero({ spells: ['firebolt', 'fury'], mana: 20, power: 0 }) },
      { army: army(stack('oakheart', 3)) },
    );
    expect(activeUnit(state)?.side).toBe(0);
    const action = chooseAIAction(state, 0);
    expect(action).toEqual({ type: 'cast', spell: 'fury', target: { c: unit(state, 1).c, r: unit(state, 1).r } });
  });

  it('after casting it acts with the unit', () => {
    const state = battle(
      { army: army(stack('longbowman', 10)), hero: hero({ spells: ['firebolt'], mana: 20, power: 5 }) },
      { army: army(stack('militia', 30)) },
    );
    const first = chooseAIAction(state, 0);
    expect(first.type).toBe('cast');
    applyAction(state, 0, first);
    expect(chooseAIAction(state, 0)).toEqual({ type: 'shoot', target: 2 });
  });

  it('returns a legal action when boxed in, and defend when it is not its turn', () => {
    const state = battle({ army: army(stack('militia', 10)) }, { army: army(stack('militia', 10)) });
    arrange(state, { 1: [7, 5], 2: [14, 10] }, 1);
    state.obstacles = [hexIndex(8, 5), hexIndex(8, 4), hexIndex(7, 4), hexIndex(6, 5), hexIndex(7, 6), hexIndex(8, 6)];
    unit(state, 1).waited = true;
    const action = chooseAIAction(state, 0);
    expect(action).toEqual({ type: 'defend' });
    expect(chooseAIAction(state, 1)).toEqual({ type: 'defend' });
    expect(validateAction(state, 0, action)).toBeNull();
  });

  it('a clearly stronger army wins', () => {
    const state = battle({ army: army(stack('colossus', 4), stack('skyguard', 5)) }, { army: army(stack('militia', 40), stack('longbowman', 20)) });
    autoplay(state);
    expect(state.winner).toBe(0);
  });

  it('does not mutate the state', () => {
    const state = battle(
      { army: army(stack('lancer', 5), stack('briar_archer', 20)), hero: hero({ spells: ['fury', 'ironhide', 'valor', 'swiftness', 'mending'], mana: 50, power: 3 }) },
      { army: army(stack('cave_troll', 4), stack('hexcaster', 12)), hero: hero({ spells: ['mire', 'enfeeble'], mana: 50 }) },
    );
    const before = JSON.stringify(state);
    chooseAIAction(state, 0);
    chooseAIAction(state, 1);
    expect(JSON.stringify(state)).toBe(before);
  });
});

describe('AI performance and determinism', () => {
  it('decides in well under 20 ms on a full field', () => {
    const all = (offset: number): Army => army(...Array.from({ length: 7 }, (_, i) => {
      const def = CREATURE_LIST[(i * 3 + offset) % CREATURE_LIST.length];
      return stack(def.id, TIER_MAX_COUNT[def.tier]);
    }));
    const caster = (id: string) => hero({ id, spells: SPELL_LIST.map((s) => s.id), mana: 500, power: 6, skills: [{ id: 'sorcery', level: 3 }] });
    const state = battle({ army: all(0), hero: caster('a') }, { army: all(1), hero: caster('b') }, 5);
    expect(state.units).toHaveLength(14);
    for (let i = 0; i < 3; i++) chooseAIAction(state, (activeUnit(state) as BattleUnit).side); // warm up
    let worst = 0;
    let fullFieldDecisions = 0;
    while (state.status === 'active' && fullFieldDecisions < 60) {
      const side = (activeUnit(state) as BattleUnit).side;
      // The AI is pure: time each decision as the best of 3 runs to filter out GC / scheduler noise.
      let dt = Infinity;
      let action: BattleAction = { type: 'defend' };
      for (let rep = 0; rep < 3; rep++) {
        const t0 = performance.now();
        action = chooseAIAction(state, side);
        dt = Math.min(dt, performance.now() - t0);
      }
      if (state.units.filter((u) => u.count > 0).length >= 12) {
        worst = Math.max(worst, dt);
        fullFieldDecisions++;
      }
      applyAction(state, side, action);
    }
    console.log(`[battle-ai] full-field decisions: ${fullFieldDecisions}, worst ${worst.toFixed(2)} ms`);
    expect(fullFieldDecisions).toBeGreaterThan(10);
    expect(worst).toBeLessThan(20);
  });

  it('the same seed produces identical AI battles (event JSON)', () => {
    const params = randomBattle(4242);
    const a = createBattle(params);
    const b = createBattle(params);
    const runA = JSON.stringify([...a.events, ...autoplay(a.state).events]);
    const runB = JSON.stringify([...b.events, ...autoplay(b.state).events]);
    expect(runA).toBe(runB);
    expect(JSON.stringify(a.state)).toBe(JSON.stringify(b.state));
    expect(runA.length).toBeGreaterThan(100);
  });
});

describe('AI-vs-AI fuzz', () => {
  it('320 random battles from the whole roster all finish with a winner', () => {
    const BATTLES = 320;
    const started = performance.now();
    const used = new Set<string>();
    const failures: string[] = [];
    let decisions = 0;
    let worstMs = 0;
    let rounds = 0;
    let timeouts = 0;
    let casts = 0;
    let retreats = 0;
    const wins = [0, 0];
    for (let seed = 1; seed <= BATTLES && failures.length < 5; seed++) {
      const params = randomBattle(seed);
      for (const s of [...params.attacker.army, ...params.defender.army]) if (s) used.add(s.creature);
      const { state } = createBattle(params);
      try {
        let steps = 0;
        while (state.status === 'active') {
          const side = (activeUnit(state) as BattleUnit).side;
          const t0 = performance.now();
          const action: BattleAction = chooseAIAction(state, side);
          worstMs = Math.max(worstMs, performance.now() - t0);
          const events = applyAction(state, side, action); // must never throw for AI actions
          decisions++;
          if (action.type === 'cast') casts++;
          if (events.some((e) => e.type === 'retreat')) retreats++;
          const broken = checkInvariants(state);
          if (broken) throw new Error(broken);
          if (++steps > 20_000) throw new Error('battle did not finish');
        }
        const outcome = battleOutcome(state);
        if (outcome.winner !== 0 && outcome.winner !== 1) throw new Error('no winner');
        if (outcome.survivors[0].length !== 7 || outcome.survivors[1].length !== 7) throw new Error('survivors not 7 slots');
        wins[outcome.winner]++;
        rounds += state.round;
        if (state.round >= 60 && state.units.some((u) => u.side === 0 && u.count > 0) && state.units.some((u) => u.side === 1 && u.count > 0)) timeouts++;
      } catch (err) {
        failures.push(`seed ${seed}: ${(err as Error).message}`);
      }
    }
    const ms = performance.now() - started;
    console.log(
      `[battle-ai] fuzz: ${BATTLES} battles in ${ms.toFixed(0)} ms (${(ms / BATTLES).toFixed(2)} ms/battle), ` +
      `${decisions} AI decisions (worst ${worstMs.toFixed(2)} ms), avg ${(rounds / BATTLES).toFixed(1)} rounds, ` +
      `${casts} casts, ${timeouts} max-round finishes, ${retreats} retreats, wins attacker/defender ${wins[0]}/${wins[1]}`,
    );
    expect(failures).toEqual([]);
    expect(wins[0] + wins[1]).toBe(BATTLES);
    expect(used.size).toBe(CREATURE_LIST.length);
    expect(casts).toBeGreaterThan(50);
    expect(retreats).toBe(0); // the AI never retreats
  }, 120_000);
});
