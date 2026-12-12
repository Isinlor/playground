// Hero / town / economy rules (SPEC 2.1-2.6, API 3.1): armies, xp table, level-up options, derived hero
// stats, movement and step costs, town growth and building checks, resources, trade rates, income,
// score, hero creation, guild spells and tavern offers.
import { describe, expect, it } from 'vitest';
import { MAX_LEVEL, MAX_SKILLS } from '../../shared/constants';
import { armyValue, getCreature } from '../../shared/data/creatures';
import { FACTIONS } from '../../shared/data/factions';
import { NEUTRAL_TOWN_BUILDINGS, START_TOWN_BUILDINGS } from '../../shared/data/buildings';
import { SPELLS, SPELL_LIST } from '../../shared/data/spells';
import { Rng } from '../../shared/rng';
import {
  addResources, addToArmy, applyBuilding, applyLevelUpChoice, applyWeeklyGrowth, armyFactionCount, armyIsEmpty,
  armySlowestSpeed, armyTotal, availableGuildSpells, canBuild, canLearnSpell, computeScore, creatureTier,
  creaturesOfTier, dailyIncome, dayOfWeek, diagonalCost, dwellingBuilding, dwellingTier, emptyArmy,
  factionCreature, growDwelling, growMonster, hasResources, heroArtifactBonus, heroLuck, heroManaRegen, heroMaxMana,
  heroMaxMovement, heroMorale, heroSpellDamagePct, heroToBattleHero, heroTotalStats, heroVision, hireArmy,
  isArtifactId, isBuildingId, isCreatureId, isPassableTile, isResourceId, isSkillId, isSpellId, levelForXp, maxAffordable, newHero, normalizeArmy, npcTradeAmount, npcTradeRate,
  pickHeroName, prepareStartTown, processLevelUps, recruitCost, rollGuildSpells, rollLevelUp, rollTavernOffers,
  scaleCost, skillLevel, splitMonsterStacks, startingArmy, stepCost, subtractResources, terrainStepCost, toRoman,
  townLevel, weekOfDay, weeklyGrowth, xpForLevel, zeroResources,
} from '../../shared/rules';
import type {
  Army, ArmyStack, BuildingId, DecodedMap, DwellingObj, FactionId, Hero, HeroClassId, MineObj, MonsterObj,
  Resources, SkillEntry, SpellId, TerrainId, TownObj,
} from '../../shared/types';
import { FACTION_IDS, OBSTACLE_IDS, TERRAIN_IDS } from '../../shared/types';

// ----- fixtures ------------------------------------------------------------------------------

function army(...stacks: (ArmyStack | null)[]): Army {
  const a = emptyArmy();
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

function hero(heroClass: HeroClassId = 'knight_captain', patch: Partial<Hero> = {}): Hero {
  return { ...newHero({ id: 'h1', owner: 'p1', name: 'Tamsin', heroClass, portrait: 7, x: 3, y: 4 }), ...patch };
}

function town(patch: Partial<TownObj> = {}): TownObj {
  return {
    id: 'o1', kind: 'town', x: 5, y: 5, name: 'Testford', faction: 'dominion', owner: 'p1',
    buildings: [...START_TOWN_BUILDINGS], builtToday: false, garrison: emptyArmy(), available: {},
    guildSpells: [], tavernOffers: [], startSite: false, ...patch,
  };
}

function res(patch: Partial<Resources> = {}): Resources {
  return { ...zeroResources(), ...patch };
}

const T = (t: TerrainId): number => TERRAIN_IDS.indexOf(t);

function blankMap(w: number, h: number): DecodedMap {
  return {
    width: w, height: h,
    terrain: new Uint8Array(w * h).fill(T('grass')),
    obstacles: new Uint8Array(w * h),
    roads: new Uint8Array(w * h),
  };
}

const spellsOfLevel = (level: number): SpellId[] => SPELL_LIST.filter((s) => s.level === level).map((s) => s.id);

// ----- time ------------------------------------------------------------------------------------

describe('time', () => {
  it('computes week and day of week (SPEC 2.1)', () => {
    expect([weekOfDay(1), weekOfDay(7), weekOfDay(8), weekOfDay(15)]).toEqual([1, 1, 2, 3]);
    expect([dayOfWeek(1), dayOfWeek(7), dayOfWeek(8), dayOfWeek(14)]).toEqual([1, 7, 1, 7]);
  });
});

// ----- armies --------------------------------------------------------------------------------------

describe('armies', () => {
  it('emptyArmy has 7 empty slots', () => {
    expect(emptyArmy()).toEqual([null, null, null, null, null, null, null]);
  });

  it('normalizeArmy pads to 7 slots, drops empty stacks and clones', () => {
    const stack = { creature: 'militia' as const, count: 5 };
    const out = normalizeArmy([stack, { creature: 'longbowman', count: 0 }]);
    expect(out).toHaveLength(7);
    expect(out[0]).toEqual(stack);
    expect(out[0]).not.toBe(stack);
    expect(out[1]).toBeNull();
    expect(normalizeArmy([null, null, null, null, null, null, null, { creature: 'militia', count: 1 }])).toHaveLength(7);
  });

  it('addToArmy merges into the same creature, else uses the first empty slot', () => {
    const a = army(null, { creature: 'militia', count: 3 });
    const before = a[1];
    expect(addToArmy(a, 'militia', 4)).toBe(true);
    expect(a[1]).toEqual({ creature: 'militia', count: 7 });
    expect(before).toEqual({ creature: 'militia', count: 3 }); // stack objects are replaced, not mutated
    expect(addToArmy(a, 'longbowman', 2)).toBe(true);
    expect(a[0]).toEqual({ creature: 'longbowman', count: 2 });
    expect(addToArmy(a, 'longbowman', 0)).toBe(false);
    expect(addToArmy(a, 'longbowman', -1)).toBe(false);
  });

  it('addToArmy fails without changes when the army is full', () => {
    const ids = ['militia', 'longbowman', 'shieldwarden', 'lancer', 'sunpriest', 'skyguard', 'colossus'] as const;
    const a = army(...ids.map((creature) => ({ creature, count: 1 })));
    const snapshot = JSON.stringify(a);
    expect(addToArmy(a, 'thornling', 5)).toBe(false);
    expect(JSON.stringify(a)).toBe(snapshot);
    expect(addToArmy(a, 'colossus', 2)).toBe(true);
    expect(a[6]).toEqual({ creature: 'colossus', count: 3 });
  });

  it('counts creatures, slowest speed and factions', () => {
    const a = army({ creature: 'militia', count: 10 }, null, { creature: 'thornling', count: 4 }, { creature: 'colossus', count: 0 });
    expect(armyTotal(a)).toBe(14);
    expect(armySlowestSpeed(a)).toBe(Math.min(getCreature('militia').speed, getCreature('thornling').speed));
    expect(armySlowestSpeed(emptyArmy())).toBeNull();
    expect(armyIsEmpty(emptyArmy())).toBe(true);
    expect(armyIsEmpty(a)).toBe(false);
    expect(armyFactionCount(a)).toBe(2);
    expect(armyFactionCount(army({ creature: 'militia', count: 1 }, { creature: 'brigand', count: 1 }))).toBe(2);
  });

  it('splits monster groups into stacks by the SPEC 2.8 thresholds', () => {
    const counts = (n: number): number[] => splitMonsterStacks('dire_wolf', n).filter((s) => s !== null).map((s) => (s as ArmyStack).count);
    expect(counts(0)).toEqual([]);
    expect(counts(1)).toEqual([1]);
    expect(counts(4)).toEqual([4]);
    expect(counts(5)).toEqual([2, 2, 1]);
    expect(counts(14)).toEqual([5, 5, 4]);
    expect(counts(15)).toEqual([4, 4, 4, 3]);
    expect(counts(39)).toEqual([10, 10, 10, 9]);
    expect(counts(40)).toEqual([8, 8, 8, 8, 8]);
    expect(counts(101)).toEqual([21, 20, 20, 20, 20]);
    const split = splitMonsterStacks('dire_wolf', 23);
    expect(split).toHaveLength(7);
    expect(split.every((s) => s === null || s.creature === 'dire_wolf')).toBe(true);
  });

  it('grows map dwellings and monsters weekly (SPEC 2.1)', () => {
    const d: DwellingObj = { id: 'o2', kind: 'dwelling', x: 1, y: 1, creature: 'militia', available: 0, owner: null };
    const g = getCreature('militia').growth;
    growDwelling(d);
    expect(d.available).toBe(g);
    growDwelling(d);
    expect(d.available).toBe(2 * g);
    growDwelling(d);
    expect(d.available).toBe(2 * g);
    const m: MonsterObj = { id: 'o3', kind: 'monster', x: 1, y: 1, creature: 'brigand', count: 10 };
    growMonster(m);
    expect(m.count).toBe(11);
    m.count = 1;
    growMonster(m);
    expect(m.count).toBe(2);
    m.count = 995;
    growMonster(m);
    expect(m.count).toBe(999);
  });
});

// ----- creature tiers ---------------------------------------------------------------------------

describe('creature tiers', () => {
  it('maps factions and tiers to creatures', () => {
    for (const f of FACTION_IDS) {
      for (let tier = 1; tier <= 7; tier++) {
        const c = factionCreature(f, tier);
        expect(c).toBe(FACTIONS[f].creatures[tier - 1]);
        expect(creatureTier(c)).toBe(tier);
      }
    }
    const tier1 = creaturesOfTier(1).map((c) => c.id);
    expect(tier1).toEqual(expect.arrayContaining(['militia', 'thornling', 'thrall', 'brigand']));
    expect(creaturesOfTier(1, false).map((c) => c.id)).not.toContain('brigand');
  });

  it('knows creature ids and recruitment costs', () => {
    expect(isCreatureId('militia')).toBe(true);
    expect(isCreatureId('toString')).toBe(false);
    expect(isCreatureId('dragon')).toBe(false);
    expect(recruitCost('militia', 10)).toEqual(scaleCost(getCreature('militia').cost, 10));
  });
});

// ----- hero derived stats ----------------------------------------------------------------------------

describe('hero derived stats', () => {
  it('creates a level-1 hero from its class with full mana and movement', () => {
    const h = hero('knight_captain');
    expect(h.level).toBe(1);
    expect(h.faction).toBe('dominion');
    expect([h.attack, h.defense, h.power, h.knowledge]).toEqual([2, 2, 1, 1]);
    expect(h.skills).toEqual([{ id: 'leadership', level: 1 }, { id: 'offense', level: 1 }]);
    expect(h.army).toEqual(emptyArmy());
    expect(h.mana).toBe(10);
    expect(h.movement).toBe(1200 + 60 * 6); // empty army moves at MOVE_DEFAULT_SPEED
    expect(h.levelUps).toEqual([]);
    const withArmy = newHero({ id: 'h2', owner: 'p1', name: 'X', heroClass: 'druid', portrait: 1, x: 0, y: 0, army: army({ creature: 'militia', count: 3 }) });
    expect(withArmy.movement).toBe(1200 + 60 * 4);
    expect(withArmy.spells).toEqual(['mending']);
  });

  it('computes movement points (SPEC 2.3)', () => {
    const h = hero('knight_captain', { army: army({ creature: 'militia', count: 10 }, { creature: 'thornling', count: 2 }) });
    expect(heroMaxMovement(h)).toBe(1440);
    h.skills = [{ id: 'logistics', level: 1 }];
    expect(heroMaxMovement(h)).toBe(Math.round(1440 * 1.1));
    h.artifacts = { boots: 'travelers_boots' };
    h.skills = [{ id: 'logistics', level: 2 }];
    expect(heroMaxMovement(h)).toBe(Math.round(1440 * 1.3));
    h.artifacts = {};
    h.backpack = ['windstrider_boots'];
    expect(heroMaxMovement(h)).toBe(Math.round(1440 * 1.2)); // backpack items give nothing
    h.army = army({ creature: 'verdant_wyrm', count: 1 });
    h.skills = [];
    expect(heroMaxMovement(h)).toBe(1200 + 60 * Math.min(12, getCreature('verdant_wyrm').speed));
  });

  it('computes mana, regeneration, vision, spell damage', () => {
    const h = hero('knight_captain');
    expect(heroMaxMana(h)).toBe(10);
    h.skills = [{ id: 'wisdom', level: 2 }];
    h.artifacts = { helm: 'scholars_cap' };
    expect(heroMaxMana(h)).toBe(24); // round(2 * 10 * 1.2)
    expect(heroManaRegen(h)).toBe(2);
    h.skills = [{ id: 'mysticism', level: 1 }, { id: 'scouting', level: 2 }, { id: 'sorcery', level: 2 }];
    h.artifacts = { amulet: 'heart_of_the_grove', boots: 'rangers_boots', ring: 'stormcalling_band' };
    expect(heroManaRegen(h)).toBe(2 + 3 + 5);
    expect(heroVision(h)).toBe(5 + 2 + 1);
    expect(heroSpellDamagePct(h)).toBe(20 + 15);
  });

  it('computes morale and luck with clamping', () => {
    const h = hero('knight_captain', { army: army({ creature: 'militia', count: 5 }) });
    expect(heroMorale(h)).toBe(1); // leadership 1
    h.army = army({ creature: 'militia', count: 5 }, { creature: 'brigand', count: 2 });
    expect(heroMorale(h)).toBe(0); // mixed factions (neutral counts)
    h.army = army({ creature: 'militia', count: 5 }, { creature: 'brigand', count: 0 });
    expect(heroMorale(h)).toBe(1); // dead stacks do not count
    h.skills = [{ id: 'leadership', level: 3 }];
    h.artifacts = { amulet: 'pendant_of_courage', armor: 'aegis_of_dawn' };
    expect(heroMorale(h)).toBe(3);
    h.skills = [];
    h.artifacts = {};
    h.army = army({ creature: 'militia', count: 1 }, { creature: 'thornling', count: 1 });
    expect(heroMorale(h)).toBe(-1);
    expect(heroLuck(h)).toBe(0);
    h.skills = [{ id: 'fortune', level: 3 }];
    h.artifacts = { amulet: 'charm_of_fortune' };
    expect(heroLuck(h)).toBe(3);
  });

  it('sums only correctly equipped artifacts', () => {
    const h = hero('knight_captain', { artifacts: { weapon: 'ironbound_blade', armor: 'ironbound_blade' }, backpack: ['sunforged_saber'] });
    expect(heroArtifactBonus(h).attack).toBe(1);
    expect(heroTotalStats(h)).toEqual({ attack: 3, defense: 2, power: 1, knowledge: 1 });
    expect(skillLevel(h, 'leadership')).toBe(1);
    expect(skillLevel(h, 'wisdom')).toBe(0);
  });

  it('snapshots a hero for battle', () => {
    const h = hero('sun_cleric', { artifacts: { weapon: 'ironbound_blade', amulet: 'charm_of_fortune' }, mana: 7 });
    const b = heroToBattleHero(h);
    expect(b.attack).toBe(h.attack + 1);
    expect(b.knowledge).toBe(h.knowledge);
    expect(b.mana).toBe(7);
    expect(b.luck).toBe(1);
    expect(b.morale).toBe(heroMorale(h));
    expect(b.spells).toEqual(h.spells);
    expect(b.spells).not.toBe(h.spells);
    expect(b.skills).toEqual(h.skills);
  });
});

// ----- experience and level-ups ---------------------------------------------------------------------

describe('experience', () => {
  it('follows the xp table 600*(L-1) + 200*(L-1)*(L-2)', () => {
    expect([1, 2, 3, 4, 5, 10].map(xpForLevel)).toEqual([0, 600, 1600, 3000, 4800, 19800]);
    for (let l = 2; l <= MAX_LEVEL; l++) expect(xpForLevel(l)).toBe(600 * (l - 1) + 200 * (l - 1) * (l - 2));
  });

  it('maps xp to levels with the cap', () => {
    expect([0, 599, 600, 1599, 1600, 2999, 3000].map(levelForXp)).toEqual([1, 1, 2, 2, 3, 3, 4]);
    expect(levelForXp(xpForLevel(MAX_LEVEL))).toBe(MAX_LEVEL);
    expect(levelForXp(1e12)).toBe(MAX_LEVEL);
  });

  it('offers one owned skill and one new skill', () => {
    const h = hero('knight_captain');
    for (let seed = 1; seed <= 50; seed++) {
      const c = rollLevelUp(h, new Rng(seed));
      expect(c.level).toBe(2);
      expect(['attack', 'defense', 'power', 'knowledge']).toContain(c.stat);
      expect(c.skillOptions).toHaveLength(2);
      expect(['leadership', 'offense']).toContain(c.skillOptions[0]);
      expect(h.skills.some((s) => s.id === c.skillOptions[1])).toBe(false);
    }
    expect(h.level).toBe(1); // rollLevelUp does not mutate
  });

  it('respects class weights and factionOnly skills', () => {
    const weighted = hero('knight_captain');
    const seen = new Set<string>();
    for (let seed = 1; seed <= 300; seed++) seen.add(rollLevelUp(weighted, new Rng(seed)).skillOptions[1]);
    expect(seen.has('soulharvest')).toBe(false); // weight 0 for this class
    // A Reaver-class hero of another faction must never be offered the covenant-only skill.
    const outsider = hero('reaver', { faction: 'dominion', skills: [{ id: 'offense', level: 1 }] });
    const insider = hero('reaver', { skills: [{ id: 'offense', level: 1 }] });
    let insiderSaw = false;
    for (let seed = 1; seed <= 300; seed++) {
      expect(rollLevelUp(outsider, new Rng(seed)).skillOptions).not.toContain('soulharvest');
      if (rollLevelUp(insider, new Rng(seed)).skillOptions.includes('soulharvest')) insiderSaw = true;
    }
    expect(insiderSaw).toBe(true);
  });

  it('fills both options from one category when the other is empty', () => {
    const maxed: SkillEntry[] = [{ id: 'leadership', level: 3 }, { id: 'offense', level: 3 }];
    const c1 = rollLevelUp(hero('knight_captain', { skills: maxed }), new Rng(3));
    expect(c1.skillOptions).toHaveLength(2);
    expect(c1.skillOptions.every((s) => s !== 'leadership' && s !== 'offense')).toBe(true);
    expect(new Set(c1.skillOptions).size).toBe(2);

    const six: SkillEntry[] = [
      { id: 'leadership', level: 1 }, { id: 'offense', level: 2 }, { id: 'armor', level: 3 },
      { id: 'archery', level: 3 }, { id: 'logistics', level: 3 }, { id: 'estates', level: 3 },
    ];
    expect(six).toHaveLength(MAX_SKILLS);
    const c2 = rollLevelUp(hero('knight_captain', { skills: six }), new Rng(4));
    expect([...c2.skillOptions].sort()).toEqual(['leadership', 'offense']);

    const allExpert = six.map((s) => ({ ...s, level: 3 as const }));
    expect(rollLevelUp(hero('knight_captain', { skills: allExpert }), new Rng(5)).skillOptions).toEqual([]);
  });

  it('is deterministic for a seed', () => {
    const h = hero('druid');
    expect(rollLevelUp(h, new Rng(99))).toEqual(rollLevelUp(h, new Rng(99)));
  });

  it('processes several levels at once and queues the choices', () => {
    const h = hero('knight_captain', { xp: 1600 });
    const before = h.attack + h.defense + h.power + h.knowledge;
    const choices = processLevelUps(h, new Rng(11));
    expect(choices.map((c) => c.level)).toEqual([2, 3]);
    expect(h.level).toBe(3);
    expect(h.attack + h.defense + h.power + h.knowledge).toBe(before + 2);
    expect(h.levelUps).toEqual(choices);
    expect(processLevelUps(h, new Rng(12))).toEqual([]);
  });

  it('applies level-up answers (SPEC 2.5)', () => {
    const h = hero('knight_captain');
    expect(applyLevelUpChoice(h, 'logistics')).toBe('No pending level-up');
    h.levelUps = [
      { level: 2, stat: 'attack', skillOptions: ['leadership', 'logistics'] },
      { level: 3, stat: 'defense', skillOptions: ['leadership', 'scouting'] },
      { level: 4, stat: 'power', skillOptions: [] },
    ];
    expect(applyLevelUpChoice(h, 'wisdom')).not.toBeNull();
    expect(applyLevelUpChoice(h, null)).not.toBeNull();
    expect(h.levelUps).toHaveLength(3);
    expect(applyLevelUpChoice(h, 'logistics')).toBeNull();
    expect(h.skills).toContainEqual({ id: 'logistics', level: 1 });
    expect(applyLevelUpChoice(h, 'leadership')).toBeNull();
    expect(h.skills).toContainEqual({ id: 'leadership', level: 2 });
    expect(applyLevelUpChoice(h, null)).toBeNull(); // empty options
    expect(h.levelUps).toEqual([]);
  });
});

// ----- spells --------------------------------------------------------------------------------------

describe('spells', () => {
  it('requires Wisdom for third-circle spells', () => {
    const level3 = spellsOfLevel(3)[0];
    const level1 = spellsOfLevel(1)[0];
    expect(canLearnSpell(hero('knight_captain'), level3)).toBe(false);
    expect(canLearnSpell(hero('knight_captain'), level1)).toBe(true);
    expect(canLearnSpell(hero('sun_cleric'), level3)).toBe(true); // starts with Wisdom
  });

  it('rolls 6 guild spells, 2 distinct per circle, ordered by level', () => {
    for (let seed = 1; seed <= 30; seed++) {
      const spells = rollGuildSpells(new Rng(seed));
      expect(spells).toHaveLength(6);
      expect(new Set(spells).size).toBe(6);
      expect(spells.map((s) => SPELLS[s].level)).toEqual([1, 1, 2, 2, 3, 3]);
    }
    const t = town({ buildings: [...START_TOWN_BUILDINGS, 'guild1', 'guild2'], guildSpells: rollGuildSpells(new Rng(1)) });
    expect(availableGuildSpells(t)).toEqual(t.guildSpells.slice(0, 4));
    expect(availableGuildSpells(town({ guildSpells: t.guildSpells }))).toEqual([]);
  });
});

// ----- movement costs --------------------------------------------------------------------------------

describe('step costs (SPEC 2.3)', () => {
  it('reduces the excess terrain cost by the pathfinding percentage', () => {
    expect(terrainStepCost('grass', 0)).toBe(100);
    expect(terrainStepCost('grass', 75)).toBe(100);
    expect([0, 25, 50, 75].map((pf) => terrainStepCost('sand', pf))).toEqual([150, 138, 125, 113]);
    expect([0, 25, 50, 75].map((pf) => terrainStepCost('swamp', pf))).toEqual([175, 156, 138, 119]);
    expect([0, 25, 50, 75].map((pf) => terrainStepCost('rough', pf))).toEqual([125, 119, 113, 106]);
    expect(terrainStepCost('lava', 100)).toBe(100);
    expect(terrainStepCost('water', 0)).toBe(0);
    expect(diagonalCost(100)).toBe(141);
    expect(diagonalCost(70)).toBe(99);
    expect(diagonalCost(150)).toBe(212);
  });

  it('charges roads, terrain and diagonals', () => {
    const m = blankMap(6, 6);
    const at = (x: number, y: number): number => y * 6 + x;
    m.roads[at(0, 0)] = 1;
    m.roads[at(1, 0)] = 1;
    m.roads[at(1, 1)] = 1;
    m.terrain[at(2, 0)] = T('sand');
    m.terrain[at(3, 3)] = T('swamp');
    expect(stepCost(m, at(0, 0), at(1, 0), 0)).toBe(70);
    expect(stepCost(m, at(0, 0), at(1, 1), 0)).toBe(99);
    expect(stepCost(m, at(1, 0), at(2, 0), 0)).toBe(150); // road only on the source tile
    expect(stepCost(m, at(0, 1), at(0, 0), 0)).toBe(100); // road only on the target tile
    expect(stepCost(m, at(2, 2), at(3, 3), 0)).toBe(diagonalCost(175));
    expect(stepCost(m, at(2, 2), at(3, 3), 50)).toBe(diagonalCost(138));
    expect(stepCost(m, at(4, 4), at(5, 4), 0)).toBe(100);
  });

  it('rejects impossible steps and enforces the corner rule', () => {
    const m = blankMap(5, 5);
    const at = (x: number, y: number): number => y * 5 + x;
    m.obstacles[at(1, 0)] = OBSTACLE_IDS.indexOf('mountain');
    m.obstacles[at(0, 1)] = OBSTACLE_IDS.indexOf('forest');
    m.terrain[at(3, 3)] = T('water');
    expect(stepCost(m, at(0, 0), at(1, 1), 0)).toBe(0); // both orthogonal neighbors blocked
    expect(stepCost(m, at(1, 1), at(0, 0), 0)).toBe(0);
    m.obstacles[at(0, 1)] = 0;
    expect(stepCost(m, at(0, 0), at(1, 1), 0)).toBe(141); // one blocked neighbor is fine
    expect(stepCost(m, at(0, 0), at(1, 0), 0)).toBe(0); // obstacle
    expect(stepCost(m, at(2, 3), at(3, 3), 0)).toBe(0); // water
    expect(stepCost(m, at(0, 0), at(2, 0), 0)).toBe(0); // not adjacent
    expect(stepCost(m, at(4, 0), at(0, 1), 0)).toBe(0); // no wrap-around between rows
    expect(stepCost(m, at(0, 0), at(0, 0), 0)).toBe(0);
    expect(stepCost(m, -1, at(0, 0), 0)).toBe(0);
    expect(stepCost(m, at(4, 4), 25, 0)).toBe(0);
    expect(isPassableTile(m, at(3, 3))).toBe(false);
    expect(isPassableTile(m, at(2, 2))).toBe(true);
  });
});

// ----- towns -------------------------------------------------------------------------------------------

describe('towns', () => {
  it('reports building line levels and dwelling ids', () => {
    const t = town({ buildings: ['hall1', 'hall2', 'fort1', 'tavern'] });
    expect(townLevel(t, 'hall')).toBe(2);
    expect(townLevel(t, 'fort')).toBe(1);
    expect(townLevel(t, 'guild')).toBe(0);
    expect(dwellingBuilding(3)).toBe('dwell3');
    expect(dwellingTier('dwell5')).toBe(5);
    expect(dwellingTier('market')).toBe(0);
  });

  it('computes weekly growth with the fort multiplier', () => {
    const militia = getCreature('militia').growth;
    const bowmen = getCreature('longbowman').growth;
    const t = town();
    expect(weeklyGrowth(t, 1)).toBe(militia);
    expect(weeklyGrowth(t, 2)).toBe(bowmen);
    expect(weeklyGrowth(t, 3)).toBe(0); // not built
    expect(weeklyGrowth(t, 0)).toBe(0);
    t.buildings.push('fort2');
    expect(weeklyGrowth(t, 1)).toBe(Math.floor(militia * 1.5));
    expect(weeklyGrowth(t, 2)).toBe(Math.floor(bowmen * 1.5));
    t.buildings.push('fort3');
    expect(weeklyGrowth(t, 2)).toBe(bowmen * 2);
    applyWeeklyGrowth(t);
    applyWeeklyGrowth(t);
    expect(t.available).toEqual({ militia: militia * 4, longbowman: bowmen * 4 });
  });

  it('checks build requirements, one building per day and resources', () => {
    const rich = res({ gold: 99999, wood: 999, ore: 999, aether: 999, moonstone: 999 });
    const t = town({ buildings: ['hall1', 'fort1'] });
    expect(canBuild(t, 'nonsense' as BuildingId, rich)).toBe('Unknown building');
    expect(canBuild(t, 'fort1', rich)).toBe('Already built');
    expect(canBuild(t, 'hall2', rich)).toMatch(/^Requires /); // needs the tavern
    expect(canBuild(t, 'fort2', res())).toBe('Not enough resources');
    expect(canBuild(t, 'fort2', rich)).toBeNull();
    t.builtToday = true;
    expect(canBuild(t, 'fort2', rich)).toBe('Only one building can be constructed per day');
  });

  it('applies buildings; a new dwelling adds one week of growth at once', () => {
    const t = town();
    applyBuilding(t, 'dwell3');
    expect(t.buildings).toContain('dwell3');
    expect(t.builtToday).toBe(true);
    expect(t.available).toEqual({ shieldwarden: getCreature('shieldwarden').growth });
    applyBuilding(t, 'dwell3');
    expect(t.buildings.filter((b) => b === 'dwell3')).toHaveLength(1);
  });

  it('prepares a start site for a new player (SPEC 2.2)', () => {
    const site = town({
      owner: null, startSite: true, faction: 'covenant', name: 'Elmmoor', buildings: [...NEUTRAL_TOWN_BUILDINGS],
      builtToday: true, garrison: army({ creature: 'brigand', count: 3 }), available: { thrall: 99 },
    });
    prepareStartTown(site, 'sylvan', 'p9', new Rng(5), new Set(['Never Used']));
    expect(site.owner).toBe('p9');
    expect(site.faction).toBe('sylvan');
    expect(site.name).toBe('Elmmoor');
    expect(site.startSite).toBe(true);
    expect(site.buildings).toEqual(START_TOWN_BUILDINGS);
    expect(site.garrison).toEqual(emptyArmy());
    expect(site.builtToday).toBe(false);
    expect(site.available).toEqual({ thornling: getCreature('thornling').growth, briar_archer: getCreature('briar_archer').growth });
    expect(site.guildSpells).toHaveLength(6);
    expect(site.tavernOffers).toHaveLength(2);
    expect(site.tavernOffers[0].faction).toBe('sylvan');
  });
});

// ----- resources, trade, income, score ---------------------------------------------------------------------

describe('resources and economy', () => {
  it('checks, adds, subtracts and scales costs', () => {
    const r = res({ gold: 1000, wood: 10 });
    expect(hasResources(r, { gold: 1000, wood: 10 })).toBe(true);
    expect(hasResources(r, { gold: 1001 })).toBe(false);
    expect(hasResources(r, {})).toBe(true);
    subtractResources(r, { gold: 400, wood: 3 });
    expect(r).toEqual(res({ gold: 600, wood: 7 }));
    addResources(r, { ore: 5, gold: 1 });
    expect(r).toEqual(res({ gold: 601, wood: 7, ore: 5 }));
    expect(scaleCost({ gold: 60, aether: 1 }, 7)).toEqual({ gold: 420, aether: 7 });
    expect(maxAffordable(res({ gold: 1000, wood: 9 }), { gold: 200, wood: 2 })).toBe(4);
    expect(maxAffordable(res(), { gold: 200 })).toBe(0);
    expect(maxAffordable(res(), {})).toBe(Infinity);
  });

  it('computes NPC trade rates and amounts (SPEC 2.6)', () => {
    expect(npcTradeRate('wood', 'gold', 1)).toBeCloseTo(50);
    expect(npcTradeRate('wood', 'gold', 3)).toBeCloseTo(70);
    expect(npcTradeRate('wood', 'gold', 4)).toBeCloseTo(80);
    expect(npcTradeRate('wood', 'gold', 9)).toBeCloseTo(80);
    expect(npcTradeRate('gold', 'wood', 1)).toBeCloseTo(0.005);
    expect(npcTradeRate('aether', 'moonstone', 2)).toBeCloseTo(0.6);
    expect(npcTradeRate('wood', 'gold', 0)).toBe(0);
    expect(npcTradeRate('wood', 'wood', 3)).toBe(0);
    expect(npcTradeAmount('gold', 'wood', 1000, 1)).toBe(5);
    expect(npcTradeAmount('aether', 'wood', 3, 2)).toBe(4); // floor(4.5)
    expect(npcTradeAmount('wood', 'aether', 5, 1)).toBe(1);
    expect(npcTradeAmount('wood', 'aether', 4, 1)).toBe(0);
    expect(npcTradeAmount('wood', 'gold', 10, 0)).toBe(0);
    expect(npcTradeAmount('wood', 'wood', 10, 2)).toBe(0);
  });

  it('computes daily income', () => {
    const objects = [
      town({ owner: 'p1', buildings: ['hall1', 'hall2', 'tavern', 'market', 'treasury'] }),
      town({ id: 'o9', owner: 'p2', buildings: ['hall1', 'hall2', 'hall3'] }),
      { id: 'o2', kind: 'mine', x: 1, y: 1, resource: 'gold', owner: 'p1' } as MineObj,
      { id: 'o3', kind: 'mine', x: 1, y: 1, resource: 'wood', owner: 'p1' } as MineObj,
      { id: 'o4', kind: 'mine', x: 1, y: 1, resource: 'ore', owner: 'p2' } as MineObj,
    ];
    const heroes = [
      hero('knight_captain', { skills: [{ id: 'estates', level: 1 }], artifacts: { ring: 'treasury_signet' } }),
      hero('knight_captain', { owner: 'p2', skills: [{ id: 'estates', level: 3 }] }),
    ];
    expect(dailyIncome('p1', objects, heroes)).toEqual(res({ gold: 1000 + 1000 + 125 + 250, wood: 2, moonstone: 1 }));
    expect(dailyIncome('p2', objects, heroes)).toEqual(res({ gold: 2000 + 500, ore: 2 }));
    expect(dailyIncome('nobody', objects, heroes)).toEqual(res());
  });

  it('computes the leaderboard score', () => {
    const garrison = army({ creature: 'militia', count: 30 });
    const heroArmy = army({ creature: 'longbowman', count: 12 });
    const objects = [
      town({ owner: 'p1', garrison }),
      { id: 'o2', kind: 'mine', x: 1, y: 1, resource: 'gold', owner: 'p1' } as MineObj,
      { id: 'o3', kind: 'mine', x: 1, y: 1, resource: 'ore', owner: 'p1' } as MineObj,
      { id: 'o4', kind: 'mine', x: 1, y: 1, resource: 'ore', owner: null } as MineObj,
    ];
    const heroes = [hero('knight_captain', { level: 4, army: heroArmy }), hero('druid', { owner: 'p2', level: 9 })];
    const expected = 1000 + 250 * 2 + 150 * 4 + Math.floor((armyValue(garrison) + armyValue(heroArmy)) / 200);
    expect(computeScore('p1', objects, heroes)).toBe(expected);
    expect(computeScore('p3', objects, heroes)).toBe(0);
  });
});

// ----- hero creation helpers ----------------------------------------------------------------------------

describe('armies, names and taverns for new heroes', () => {
  it('rolls starting and hire armies in range', () => {
    for (let seed = 1; seed <= 40; seed++) {
      const f: FactionId = FACTION_IDS[seed % 3];
      const a = startingArmy(f, new Rng(seed));
      expect(a).toHaveLength(7);
      expect(a[0]?.creature).toBe(FACTIONS[f].creatures[0]);
      expect(a[0]?.count).toBeGreaterThanOrEqual(10);
      expect(a[0]?.count).toBeLessThanOrEqual(16);
      expect(a[1]?.creature).toBe(FACTIONS[f].creatures[1]);
      expect(a[1]?.count).toBeGreaterThanOrEqual(4);
      expect(a[1]?.count).toBeLessThanOrEqual(7);
      expect(a.slice(2).every((s) => s === null)).toBe(true);
      const hire = hireArmy(f, new Rng(seed));
      expect(hire[0]?.creature).toBe(FACTIONS[f].creatures[0]);
      expect(hire[0]?.count).toBeGreaterThanOrEqual(4);
      expect(hire[0]?.count).toBeLessThanOrEqual(8);
      expect(armyTotal(hire)).toBe(hire[0]?.count);
    }
  });

  it('writes roman numerals', () => {
    expect([1, 2, 4, 9, 14, 40, 90, 1994].map(toRoman)).toEqual(['I', 'II', 'IV', 'IX', 'XIV', 'XL', 'XC', 'MCMXCIV']);
  });

  it('picks unused hero names and falls back to numbered names', () => {
    const names = FACTIONS.sylvan.heroNames;
    const used = new Set<string>(names.slice(1));
    expect(pickHeroName('sylvan', used, new Rng(1))).toBe(names[0]);
    expect(used.size).toBe(names.length - 1); // not mutated
    const all = new Set<string>(names);
    const second = pickHeroName('sylvan', all, new Rng(2));
    expect(second).toMatch(/ II$/);
    expect(names).toContain(second.replace(/ II$/, ''));
    for (const n of names) all.add(`${n} II`);
    expect(pickHeroName('sylvan', all, new Rng(3))).toMatch(/ III$/);
  });

  it('rolls two distinct tavern offers: own faction first', () => {
    for (let seed = 1; seed <= 40; seed++) {
      const used = new Set<string>([FACTIONS.dominion.heroNames[0], FACTIONS.dominion.heroNames[1]]);
      const offers = rollTavernOffers(new Rng(seed), 'dominion', used);
      expect(offers).toHaveLength(2);
      expect(offers[0].faction).toBe('dominion');
      expect(offers[0].name).not.toBe(offers[1].name);
      for (const o of offers) {
        expect(used.has(o.name)).toBe(false);
        expect(FACTIONS[o.faction].heroClasses).toContain(o.heroClass);
        expect(o.portrait).toBeGreaterThanOrEqual(1);
        expect(o.portrait).toBeLessThanOrEqual(999_999);
      }
      expect(used.size).toBe(2);
    }
  });
});

// ----- hostile and degenerate inputs (review hardening) ---------------------------------------------

describe('hostile and degenerate inputs', () => {
  const PROTO_KEYS = ['constructor', 'toString', '__proto__', 'hasOwnProperty', 'valueOf'];
  const rich = (): Resources => res({ gold: 1e9, wood: 1e9, ore: 1e9, aether: 1e9, moonstone: 1e9 });

  it('canBuild rejects prototype-chain ids instead of crashing; applyBuilding ignores them', () => {
    for (const id of PROTO_KEYS) {
      expect(canBuild(town(), id as BuildingId, rich())).toBe('Unknown building');
      const t = town();
      const before = JSON.stringify(t);
      applyBuilding(t, id as BuildingId);
      expect(JSON.stringify(t)).toBe(before);
    }
  });

  it('canLearnSpell rejects unknown and prototype-chain spell ids, even with Wisdom', () => {
    const sage = hero('sun_cleric'); // starts with Wisdom
    for (const id of [...PROTO_KEYS, 'no_such_spell']) expect(canLearnSpell(sage, id as SpellId)).toBe(false);
  });

  it('treats a non-finite pathfinding percentage as 0 and clamps the rest (no NaN costs)', () => {
    expect(terrainStepCost('sand', Number.NaN)).toBe(150);
    expect(terrainStepCost('swamp', Number.NEGATIVE_INFINITY)).toBe(175);
    expect(terrainStepCost('swamp', Number.POSITIVE_INFINITY)).toBe(100);
    expect(terrainStepCost('rough', 250)).toBe(100);
    expect(terrainStepCost('constructor' as TerrainId, 0)).toBe(0);
    const m = blankMap(3, 1);
    m.terrain[1] = T('sand');
    expect(stepCost(m, 0, 1, Number.NaN)).toBe(150);
  });

  it('weeklyGrowth and factionCreature never throw or return garbage for odd tiers', () => {
    const t = town();
    expect(weeklyGrowth(t, 1.5)).toBe(0);
    expect(weeklyGrowth(t, Number.NaN)).toBe(0);
    expect(weeklyGrowth(t, 8)).toBe(0);
    expect(factionCreature('sylvan', Number.NaN)).toBe(FACTIONS.sylvan.creatures[0]);
    expect(factionCreature('sylvan', 99)).toBe(FACTIONS.sylvan.creatures[6]);
    expect(dwellingBuilding(Number.NaN)).toBe('dwell1');
  });

  it('addToArmy only accepts positive whole creature counts', () => {
    for (const bad of [2.5, Number.POSITIVE_INFINITY, Number.NaN, Number.MAX_VALUE]) {
      const a = army({ creature: 'militia', count: 3 });
      expect(addToArmy(a, 'militia', bad)).toBe(false);
      expect(addToArmy(a, 'longbowman', bad)).toBe(false);
      expect(a).toEqual(army({ creature: 'militia', count: 3 }));
    }
  });

  it('splitMonsterStacks returns an empty army for non-finite counts', () => {
    expect(splitMonsterStacks('brigand', Number.POSITIVE_INFINITY)).toEqual(emptyArmy());
    expect(splitMonsterStacks('brigand', Number.NaN)).toEqual(emptyArmy());
    expect(splitMonsterStacks('brigand', -3)).toEqual(emptyArmy());
    expect(splitMonsterStacks('brigand', 7.9).map((s) => s?.count ?? 0)).toEqual([3, 2, 2, 0, 0, 0, 0]);
  });

  it('NPC trade with unknown resource ids yields 0, never NaN', () => {
    for (const id of [...PROTO_KEYS, 'diamonds']) {
      expect(npcTradeRate(id as never, 'gold', 2)).toBe(0);
      expect(npcTradeRate('gold', id as never, 2)).toBe(0);
      expect(npcTradeAmount(id as never, 'gold', 100, 2)).toBe(0);
      expect(npcTradeAmount('wood', id as never, 100, 2)).toBe(0);
    }
  });

  it('resource checks fail closed on corrupt (NaN) amounts', () => {
    const broken = res({ gold: Number.NaN });
    expect(hasResources(broken, { gold: 1 })).toBe(false);
    expect(hasResources(res({ gold: 500 }), { gold: Number.NaN })).toBe(false);
    expect(hasResources(res({ gold: 500 }), { gold: 0, wood: 0 })).toBe(true);
    expect(maxAffordable(broken, { gold: 10 })).toBe(0);
    // A NaN count must not turn into a free recruitment.
    expect(hasResources(res({ gold: 10 }), recruitCost('militia', Number.NaN))).toBe(false);
  });

  it('id guards accept own catalogue keys only', () => {
    expect([isBuildingId('dwell7'), isSpellId('waygate'), isSkillId('soulharvest'), isArtifactId('aegis_of_dawn')]).toEqual([true, true, true, true]);
    expect([isResourceId('moonstone'), isCreatureId('ashwing')]).toEqual([true, true]);
    for (const id of [...PROTO_KEYS, '', 'nope', 42, null, undefined, {}]) {
      expect([isBuildingId(id), isSpellId(id), isSkillId(id), isArtifactId(id), isResourceId(id), isCreatureId(id)])
        .toEqual([false, false, false, false, false, false]);
    }
  });

  it('xp helpers are total functions', () => {
    expect(xpForLevel(Number.NaN)).toBe(0);
    expect(xpForLevel(-4)).toBe(0);
    expect(levelForXp(Number.NaN)).toBe(1);
    expect(levelForXp(-100)).toBe(1);
  });
});
