// =============================================================================
// Banners of Aethra — hero / town / economy rules (agent: world-rules).
//
// Pure functions shared by the client (UI previews) and the server (enforcement).
// Every formula here follows docs/SPEC.md section 2 exactly; integer arithmetic is
// used wherever the spec rounds, so client and server always agree to the point.
// =============================================================================
import type {
  ArmyStack, Army, ArtifactBonus, ArtifactId, BattleHero, BuildingId, CreatureDef, CreatureId, DecodedMap,
  DwellingObj, FactionId, Hero, HeroClassDef, HeroClassId, HeroPublic, LevelUpChoice, MonsterObj,
  PrimaryStat, ResourceCost, ResourceId, Resources, SkillEntry, SkillId, SpellId, TavernOffer,
  TerrainId, TownObj, WorldObject,
} from './types';
import { ARMY_SLOTS, ARTIFACT_SLOTS, FACTION_IDS, PRIMARY_STATS, RESOURCE_IDS, TERRAIN_IDS } from './types';
import {
  BASE_MANA_PER_KNOWLEDGE, BASE_MANA_REGEN, DIAGONAL_NUM, FORT_GROWTH_MULT, HALL_INCOME, MAX_LEVEL,
  MAX_SKILLS, MINE_INCOME, MOVE_BASE, MOVE_DEFAULT_SPEED, MOVE_PER_SPEED, RESOURCE_VALUE, ROAD_COST,
  TERRAIN_COST, VISION_HERO, WEEK_LENGTH,
} from './constants';
import type { Rng } from './rng';
import { CREATURES, CREATURE_LIST, armyValue, getCreature } from './data/creatures';
import { FACTIONS, getHeroClass } from './data/factions';
import { BUILDINGS, START_TOWN_BUILDINGS, buildingName } from './data/buildings';
import { SPELLS, SPELL_LIST } from './data/spells';
import { SKILLS, SKILL_LIST, skillValue } from './data/skills';
import { ARTIFACTS } from './data/artifacts';

// ----- Small utilities -----------------------------------------------------------

/** Clamps v to [lo, hi]. NaN maps to lo, so a corrupt input can never poison later arithmetic. */
function clamp(v: number, lo: number, hi: number): number {
  return v >= lo ? (v > hi ? hi : v) : lo;
}

/** Own-key lookup: data tables are plain objects, so 'constructor', 'toString' & co. must not count as ids. */
function hasOwn(obj: object, key: PropertyKey): boolean {
  return Object.prototype.hasOwnProperty.call(obj, key);
}

/** A Resources record with every resource at 0. */
export function zeroResources(): Resources {
  return { gold: 0, wood: 0, ore: 0, aether: 0, moonstone: 0 };
}

// ----- Id guards (use these on every id that comes from a client message) ----------------------

export function isBuildingId(id: unknown): id is BuildingId {
  return typeof id === 'string' && hasOwn(BUILDINGS, id);
}

export function isSpellId(id: unknown): id is SpellId {
  return typeof id === 'string' && hasOwn(SPELLS, id);
}

export function isSkillId(id: unknown): id is SkillId {
  return typeof id === 'string' && hasOwn(SKILLS, id);
}

export function isArtifactId(id: unknown): id is ArtifactId {
  return typeof id === 'string' && hasOwn(ARTIFACTS, id);
}

export function isResourceId(id: unknown): id is ResourceId {
  return typeof id === 'string' && (RESOURCE_IDS as readonly string[]).includes(id);
}

// ----- Time ------------------------------------------------------------------------

/** Week number (1-based) of an absolute day. */
export function weekOfDay(day: number): number {
  return Math.floor((day - 1) / WEEK_LENGTH) + 1;
}

/** Day of the week (1..7) of an absolute day. */
export function dayOfWeek(day: number): number {
  return ((day - 1) % WEEK_LENGTH) + 1;
}

// ----- Armies ----------------------------------------------------------------------

/** An army with ARMY_SLOTS empty slots. */
export function emptyArmy(): Army {
  return new Array<ArmyStack | null>(ARMY_SLOTS).fill(null);
}

/** Copy of `army` with exactly ARMY_SLOTS entries; stacks with count <= 0 become null. Stacks are cloned. */
export function normalizeArmy(army: Army): Army {
  const out = emptyArmy();
  for (let i = 0; i < ARMY_SLOTS; i++) {
    const s = army[i];
    if (s && s.count > 0) out[i] = { creature: s.creature, count: s.count };
  }
  return out;
}

/** Deep copy of an army (same as normalizeArmy). */
export function cloneArmy(army: Army): Army {
  return normalizeArmy(army);
}

/** Total number of creatures in the army. */
export function armyTotal(army: Army): number {
  let n = 0;
  for (const s of army) if (s && s.count > 0) n += s.count;
  return n;
}

/** True when the army has no living creatures. */
export function armyIsEmpty(army: Army): boolean {
  return armyTotal(army) === 0;
}

/** Speed of the slowest stack, or null for an empty army. */
export function armySlowestSpeed(army: Army): number | null {
  let min: number | null = null;
  for (const s of army) {
    if (!s || s.count <= 0) continue;
    const speed = getCreature(s.creature).speed;
    if (min === null || speed < min) min = speed;
  }
  return min;
}

/**
 * Adds `count` creatures: merges into the first stack of the same creature, else uses the first empty
 * slot. Mutates `army` (stack objects are replaced, never mutated in place). Returns false (and changes
 * nothing) when there is no room or `count` is not a positive whole number (fractions, NaN and Infinity
 * are rejected so a bad message can never create partial or infinite creatures).
 */
export function addToArmy(army: Army, creature: CreatureId, count: number): boolean {
  if (!Number.isSafeInteger(count) || count <= 0) return false;
  for (let i = 0; i < ARMY_SLOTS; i++) {
    const s = army[i];
    if (s && s.count > 0 && s.creature === creature) {
      army[i] = { creature, count: s.count + count };
      return true;
    }
  }
  for (let i = 0; i < ARMY_SLOTS; i++) {
    const s = army[i];
    if (!s || s.count <= 0) {
      army[i] = { creature, count };
      return true;
    }
  }
  return false;
}

/**
 * Splits a neutral monster group into battle stacks (SPEC 2.8): k = 1 if count < 5, 3 if < 15,
 * 4 if < 40, else 5 (never more than count); counts distributed evenly, remainder to the first stacks.
 */
export function splitMonsterStacks(creature: CreatureId, count: number): Army {
  const army = emptyArmy();
  const n = Number.isFinite(count) ? Math.max(0, Math.floor(count)) : 0;
  if (n === 0) return army;
  const k = Math.min(n, n < 5 ? 1 : n < 15 ? 3 : n < 40 ? 4 : 5);
  const base = Math.floor(n / k);
  const rem = n % k;
  for (let i = 0; i < k; i++) army[i] = { creature, count: base + (i < rem ? 1 : 0) };
  return army;
}

/** Number of distinct factions (neutral counts as one) among the living stacks. */
export function armyFactionCount(army: Army): number {
  const seen = new Set<string>();
  for (const s of army) if (s && s.count > 0) seen.add(getCreature(s.creature).faction);
  return seen.size;
}

// ----- Creature tiers -------------------------------------------------------------------

/** The faction's creature of a tier (1..7). */
export function factionCreature(faction: FactionId, tier: number): CreatureId {
  const t = clamp(Math.round(tier), 1, 7);
  return FACTIONS[faction].creatures[t - 1];
}

/** Tier (1..7) of a creature. */
export function creatureTier(id: CreatureId): number {
  return getCreature(id).tier;
}

/** All creature definitions of a tier; faction creatures always, neutral ones when `includeNeutral`. */
export function creaturesOfTier(tier: number, includeNeutral = true): CreatureDef[] {
  return CREATURE_LIST.filter((c) => c.tier === tier && (includeNeutral || c.faction !== 'neutral'));
}

// ----- Heroes: derived stats ---------------------------------------------------------------

const BONUS_KEYS = [
  'attack', 'defense', 'power', 'knowledge', 'movementPct', 'morale', 'luck', 'spellDamagePct',
  'goldPerDay', 'vision', 'manaRegen',
] as const;

/** An ArtifactBonus with every field present and 0. */
export function emptyArtifactBonus(): Required<ArtifactBonus> {
  return {
    attack: 0, defense: 0, power: 0, knowledge: 0, movementPct: 0, morale: 0, luck: 0,
    spellDamagePct: 0, goldPerDay: 0, vision: 0, manaRegen: 0,
  };
}

/** Sum of the bonuses of all EQUIPPED artifacts (backpack items give nothing). */
export function heroArtifactBonus(hero: Pick<Hero, 'artifacts'>): Required<ArtifactBonus> {
  const total = emptyArtifactBonus();
  for (const slot of ARTIFACT_SLOTS) {
    const id = hero.artifacts[slot];
    if (!id) continue;
    const def = ARTIFACTS[id];
    if (!def || def.slot !== slot) continue; // ignore corrupt entries
    for (const k of BONUS_KEYS) total[k] += def.bonus[k] ?? 0;
  }
  return total;
}

type StatHero = Pick<Hero, 'attack' | 'defense' | 'power' | 'knowledge' | 'artifacts'>;

/** Primary stats including artifact bonuses. */
export function heroTotalStats(hero: StatHero): Record<PrimaryStat, number> {
  const b = heroArtifactBonus(hero);
  return {
    attack: hero.attack + b.attack,
    defense: hero.defense + b.defense,
    power: hero.power + b.power,
    knowledge: hero.knowledge + b.knowledge,
  };
}

/** Skill level 0..3 (0 = not learned). */
export function skillLevel(hero: Pick<Hero, 'skills'>, id: SkillId): number {
  const s = hero.skills.find((k) => k.id === id);
  return s ? clamp(s.level, 0, 3) : 0;
}

/** round(totalKnowledge * 10 * (1 + wisdom%/100)). */
export function heroMaxMana(hero: StatHero & Pick<Hero, 'skills'>): number {
  const knowledge = heroTotalStats(hero).knowledge;
  const wisdom = skillValue(hero.skills, 'wisdom');
  return Math.max(0, Math.round((knowledge * BASE_MANA_PER_KNOWLEDGE * (100 + wisdom)) / 100));
}

/** Mana regained per day: BASE_MANA_REGEN + mysticism + artifact manaRegen. */
export function heroManaRegen(hero: Pick<Hero, 'skills' | 'artifacts'>): number {
  return BASE_MANA_REGEN + skillValue(hero.skills, 'mysticism') + heroArtifactBonus(hero).manaRegen;
}

/**
 * Daily movement points: round((MOVE_BASE + MOVE_PER_SPEED * clamp(slowestSpeed, 3, 12)) *
 * (1 + (logistics% + artifact movement%) / 100)). An empty army moves at MOVE_DEFAULT_SPEED.
 */
export function heroMaxMovement(hero: Pick<Hero, 'army' | 'skills' | 'artifacts'>): number {
  const speed = clamp(armySlowestSpeed(hero.army) ?? MOVE_DEFAULT_SPEED, 3, 12);
  const base = MOVE_BASE + MOVE_PER_SPEED * speed;
  const pct = skillValue(hero.skills, 'logistics') + heroArtifactBonus(hero).movementPct;
  return Math.max(0, Math.round((base * (100 + pct)) / 100));
}

/** Vision radius: VISION_HERO + scouting + artifact vision. */
export function heroVision(hero: Pick<Hero, 'skills' | 'artifacts'>): number {
  return VISION_HERO + skillValue(hero.skills, 'scouting') + heroArtifactBonus(hero).vision;
}

/**
 * Army morale: leadership + artifact morale, -1 when the living stacks belong to 2+ different
 * factions (neutral counts as a faction), clamped to -3..3.
 */
export function heroMorale(hero: Pick<Hero, 'army' | 'skills' | 'artifacts'>): number {
  const mixed = armyFactionCount(hero.army) >= 2 ? 1 : 0;
  return clamp(skillValue(hero.skills, 'leadership') + heroArtifactBonus(hero).morale - mixed, -3, 3);
}

/** Luck: fortune + artifact luck, clamped to 0..3. */
export function heroLuck(hero: Pick<Hero, 'skills' | 'artifacts'>): number {
  return clamp(skillValue(hero.skills, 'fortune') + heroArtifactBonus(hero).luck, 0, 3);
}

/** Bonus spell damage in percent: sorcery + artifacts. */
export function heroSpellDamagePct(hero: Pick<Hero, 'skills' | 'artifacts'>): number {
  return skillValue(hero.skills, 'sorcery') + heroArtifactBonus(hero).spellDamagePct;
}

/** Snapshot of a hero for the battle engine (totals include artifacts; arrays are copied). */
export function heroToBattleHero(hero: Hero): BattleHero {
  const t = heroTotalStats(hero);
  return {
    id: hero.id,
    name: hero.name,
    faction: hero.faction,
    heroClass: hero.heroClass,
    portrait: hero.portrait,
    level: hero.level,
    attack: t.attack,
    defense: t.defense,
    power: t.power,
    knowledge: t.knowledge,
    mana: hero.mana,
    spells: [...hero.spells],
    skills: hero.skills.map((s) => ({ id: s.id, level: s.level })),
    morale: heroMorale(hero),
    luck: heroLuck(hero),
    spellDamagePct: heroSpellDamagePct(hero),
  };
}

// ----- Experience & levels ----------------------------------------------------------------

/** Total xp needed to reach `level`: 600*(L-1) + 200*(L-1)*(L-2). Level 1 = 0. */
export function xpForLevel(level: number): number {
  const l = Math.floor(level);
  if (!(l > 1)) return 0; // also NaN

  return 600 * (l - 1) + 200 * (l - 1) * (l - 2);
}

/** Highest level (1..MAX_LEVEL) whose xp requirement is met. */
export function levelForXp(xp: number): number {
  let level = 1;
  while (level < MAX_LEVEL && xpForLevel(level + 1) <= xp) level++;
  return level;
}

/** Skills a hero of this class could be offered as a NEW skill (weights > 0, not owned, faction rules). */
function newSkillCandidates(hero: Pick<Hero, 'skills' | 'faction'>, cls: HeroClassDef): { ids: SkillId[]; weights: number[] } {
  const ids: SkillId[] = [];
  const weights: number[] = [];
  for (const def of SKILL_LIST) {
    const w = cls.skillWeights[def.id] ?? 0;
    if (w <= 0) continue;
    if (hero.skills.some((s) => s.id === def.id)) continue;
    if (def.factionOnly && def.factionOnly !== hero.faction) continue;
    ids.push(def.id);
    weights.push(w);
  }
  return { ids, weights };
}

/**
 * Rolls the level-up for level hero.level + 1 (SPEC 2.5). Does NOT mutate the hero: the caller adds +1
 * to `stat`, sets the level and queues the choice (see processLevelUps).
 * Options: (a) one random owned skill below level 3, (b) one weighted-random new skill if the hero has
 * fewer than MAX_SKILLS skills. If one category is empty, two are taken from the other when possible.
 */
export function rollLevelUp(hero: Hero, rng: Rng): LevelUpChoice {
  const cls = getHeroClass(hero.heroClass);
  const stat = rng.weighted(PRIMARY_STATS, PRIMARY_STATS.map((s) => cls.statWeights[s] ?? 0));
  const owned: SkillId[] = hero.skills.filter((s) => s.level < 3).map((s) => s.id);
  const fresh = hero.skills.length < MAX_SKILLS ? newSkillCandidates(hero, cls) : { ids: [], weights: [] };

  const takeOwned = (): SkillId => owned.splice(rng.int(0, owned.length - 1), 1)[0];
  const takeFresh = (): SkillId => {
    const id = rng.weighted(fresh.ids, fresh.weights);
    const i = fresh.ids.indexOf(id);
    fresh.ids.splice(i, 1);
    fresh.weights.splice(i, 1);
    return id;
  };

  const options: SkillId[] = [];
  if (owned.length > 0) options.push(takeOwned());
  if (fresh.ids.length > 0) options.push(takeFresh());
  // One category was empty: fill up from whichever still has candidates.
  while (options.length < 2 && (owned.length > 0 || fresh.ids.length > 0)) {
    options.push(owned.length > 0 ? takeOwned() : takeFresh());
  }
  return { level: hero.level + 1, stat, skillOptions: options };
}

/** Can this offered option still be applied (owned below Expert, or a free skill slot for a new one)? */
function skillOptionApplicable(hero: Pick<Hero, 'skills'>, id: SkillId): boolean {
  const owned = hero.skills.find((s) => s.id === id);
  if (owned) return owned.level < 3;
  return hero.skills.length < MAX_SKILLS && isSkillId(id);
}

/**
 * Answers the oldest pending level-up (hero.levelUps[0]) with one of its options: a new skill is learned
 * at level 1, an owned skill gains a level. `null` is accepted only when no offered option can be applied
 * (empty options, or options made obsolete by earlier choices). Returns an error message or null.
 */
export function applyLevelUpChoice(hero: Hero, skill: SkillId | null): string | null {
  const choice = hero.levelUps[0];
  if (!choice) return 'No pending level-up';
  if (skill === null) {
    if (choice.skillOptions.some((id) => skillOptionApplicable(hero, id))) return 'Choose one of the offered skills';
    hero.levelUps.shift();
    return null;
  }
  if (!choice.skillOptions.includes(skill)) return 'That skill was not offered';
  if (!isSkillId(skill)) return 'Unknown skill';
  const def = SKILLS[skill];
  const idx = hero.skills.findIndex((s) => s.id === skill);
  if (idx >= 0) {
    const cur = hero.skills[idx];
    if (cur.level >= 3) return `${def.name} is already at Expert level`;
    hero.skills[idx] = { id: skill, level: (cur.level + 1) as SkillEntry['level'] };
  } else {
    if (hero.skills.length >= MAX_SKILLS) return `A hero cannot know more than ${MAX_SKILLS} skills`;
    hero.skills.push({ id: skill, level: 1 });
  }
  hero.levelUps.shift();
  return null;
}

/**
 * Applies every level earned by hero.xp (capped at MAX_LEVEL): for each new level rolls a LevelUpChoice,
 * grants its +1 primary stat, sets hero.level and queues the choice. Returns the new choices (oldest first).
 */
export function processLevelUps(hero: Hero, rng: Rng): LevelUpChoice[] {
  const target = levelForXp(hero.xp);
  const out: LevelUpChoice[] = [];
  while (hero.level < target) {
    const choice = rollLevelUp(hero, rng);
    hero[choice.stat] += 1;
    hero.level = choice.level;
    hero.levelUps.push(choice);
    out.push(choice);
  }
  return out;
}

// ----- Spells ----------------------------------------------------------------------------

/**
 * Whether the hero is able to learn the spell: third-circle spells require the Wisdom skill.
 * (Does not check whether the spell is already known.)
 */
export function canLearnSpell(hero: Pick<Hero, 'skills'>, spell: SpellId): boolean {
  if (!isSpellId(spell)) return false;
  return SPELLS[spell].level < 3 || skillLevel(hero, 'wisdom') >= 1;
}

/** Spells a town's mage guild currently teaches (guildSpells with level <= built guild level). */
export function availableGuildSpells(town: Pick<TownObj, 'buildings' | 'guildSpells'>): SpellId[] {
  const lvl = townLevel(town, 'guild');
  return town.guildSpells.filter((s) => isSpellId(s) && SPELLS[s].level <= lvl);
}

// ----- Adventure movement costs --------------------------------------------------------------

const WATER_INDEX = TERRAIN_IDS.indexOf('water');

/** True if the tile's terrain and obstacle layers allow walking on it (objects not considered). */
export function isPassableTile(map: DecodedMap, idx: number): boolean {
  return map.terrain[idx] !== WATER_INDEX && map.obstacles[idx] === 0 && TERRAIN_COST[TERRAIN_IDS[map.terrain[idx]]] > 0;
}

/**
 * Orthogonal, road-less cost of entering a tile of `terrain` (0 = impassable). A base cost above 100 has
 * its excess reduced by the Pathfinding percentage: 100 + round((base - 100) * (1 - pf/100)).
 */
export function terrainStepCost(terrain: TerrainId, pathfindingPct: number): number {
  const base = hasOwn(TERRAIN_COST, terrain) ? TERRAIN_COST[terrain] : 0;
  if (!(base > 0)) return 0;
  if (base <= 100) return base;
  const pf = clamp(pathfindingPct, 0, 100); // NaN counts as 0 (see clamp)
  // Integer form of round((base-100) * (1 - pf/100)) — identical results, no float drift.
  return 100 + Math.round(((base - 100) * (100 - pf)) / 100);
}

/** Diagonal version of an orthogonal step cost: round(cost * DIAGONAL_NUM / 100). */
export function diagonalCost(orthogonal: number): number {
  return Math.round((orthogonal * DIAGONAL_NUM) / 100);
}

/**
 * Movement points needed to step from tile `fromIdx` onto the 8-adjacent tile `toIdx`; 0 = the step is
 * impossible. Handles roads (both tiles must have one), diagonal cost, and the corner rule (a diagonal
 * step is forbidden when BOTH orthogonal tiles it passes are impassable). Objects are not considered.
 */
export function stepCost(map: DecodedMap, fromIdx: number, toIdx: number, pathfindingPct: number): number {
  const w = map.width;
  const n = w * map.height;
  if (fromIdx < 0 || toIdx < 0 || fromIdx >= n || toIdx >= n || fromIdx === toIdx) return 0;
  const fx = fromIdx % w;
  const fy = (fromIdx - fx) / w;
  const tx = toIdx % w;
  const ty = (toIdx - tx) / w;
  const dx = tx - fx;
  const dy = ty - fy;
  if (dx < -1 || dx > 1 || dy < -1 || dy > 1) return 0;
  if (!isPassableTile(map, toIdx)) return 0;
  const diagonal = dx !== 0 && dy !== 0;
  if (diagonal && !isPassableTile(map, fy * w + tx) && !isPassableTile(map, ty * w + fx)) return 0;
  const cost = map.roads[fromIdx] === 1 && map.roads[toIdx] === 1
    ? ROAD_COST
    : terrainStepCost(TERRAIN_IDS[map.terrain[toIdx]], pathfindingPct);
  if (cost <= 0) return 0;
  return diagonal ? diagonalCost(cost) : cost;
}

// ----- Towns ----------------------------------------------------------------------------------

/** Highest built level of a building line (0 = none built). */
export function townLevel(town: Pick<TownObj, 'buildings'>, kind: 'hall' | 'fort' | 'guild'): number {
  let level = 0;
  for (const b of town.buildings) {
    const def = BUILDINGS[b];
    if (def && def.kind === kind && def.level > level) level = def.level;
  }
  return level;
}

/** Dwelling building id of a tier (1..7). */
export function dwellingBuilding(tier: number): BuildingId {
  return `dwell${clamp(Math.round(tier), 1, 7)}` as BuildingId;
}

/** Tier of a dwelling building id, or 0 for other buildings. */
export function dwellingTier(building: BuildingId): number {
  const m = /^dwell([1-7])$/.exec(building);
  return m ? Number(m[1]) : 0;
}

/** Weekly growth of the town's tier-N creature: floor(growth * FORT_GROWTH_MULT[fort]); 0 if not built. */
export function weeklyGrowth(town: Pick<TownObj, 'buildings' | 'faction'>, tier: number): number {
  if (!Number.isInteger(tier) || tier < 1 || tier > 7) return 0;
  if (!town.buildings.includes(dwellingBuilding(tier))) return 0;
  const creature = getCreature(FACTIONS[town.faction].creatures[tier - 1]);
  const mult = FORT_GROWTH_MULT[townLevel(town, 'fort')] ?? 1;
  return Math.floor(creature.growth * mult);
}

/** Adds one week of growth for every built dwelling to town.available (SPEC 2.1 new week). */
export function applyWeeklyGrowth(town: TownObj): void {
  for (let tier = 1; tier <= 7; tier++) {
    const g = weeklyGrowth(town, tier);
    if (g <= 0) continue;
    const c = FACTIONS[town.faction].creatures[tier - 1];
    town.available[c] = (town.available[c] ?? 0) + g;
  }
}

/** Map dwelling weekly growth: available = min(available + growth, 2 * growth). */
export function growDwelling(d: DwellingObj): void {
  const g = getCreature(d.creature).growth;
  d.available = Math.min(d.available + g, 2 * g);
}

/** Map monster weekly growth: count += ceil(count * 0.1), max 999. */
export function growMonster(m: MonsterObj): void {
  m.count = Math.min(999, m.count + Math.ceil(m.count * 0.1));
}

/**
 * Why the building cannot be built right now (null = it can). Checks: known id, not built yet, nothing
 * built today, requirements, resources. Ownership is the caller's business.
 */
export function canBuild(town: Pick<TownObj, 'buildings' | 'builtToday' | 'faction'>, building: BuildingId, resources: Resources): string | null {
  if (!isBuildingId(building)) return 'Unknown building';
  const def = BUILDINGS[building];
  if (town.buildings.includes(building)) return 'Already built';
  if (town.builtToday) return 'Only one building can be constructed per day';
  const missing = def.requires.filter((r) => !town.buildings.includes(r));
  if (missing.length > 0) return `Requires ${missing.map((r) => buildingName(town.faction, r)).join(', ')}`;
  if (!hasResources(resources, def.cost)) return 'Not enough resources';
  return null;
}

/**
 * Adds a building to the town (resources are NOT touched): sets builtToday and, for a dwelling, adds one
 * week of that tier's growth to `available` immediately (SPEC 2.6). Unknown ids are ignored.
 */
export function applyBuilding(town: TownObj, building: BuildingId): void {
  if (!isBuildingId(building) || town.buildings.includes(building)) return;
  town.buildings.push(building);
  town.builtToday = true;
  const tier = dwellingTier(building);
  if (tier > 0) {
    const g = weeklyGrowth(town, tier);
    const c = FACTIONS[town.faction].creatures[tier - 1];
    if (g > 0) town.available[c] = (town.available[c] ?? 0) + g;
  }
}

/**
 * Claims a start-site town for a new player (SPEC 2.2): owner, faction, START_TOWN_BUILDINGS, empty
 * garrison, `available` = one week of growth of its dwellings, builtToday = false, freshly rolled guild
 * spells and tavern offers. `usedNames` (hero names already taken) keeps tavern names unique.
 * The town name and startSite flag are kept.
 */
export function prepareStartTown(town: TownObj, faction: FactionId, ownerId: string, rng: Rng, usedNames: Set<string> = new Set()): void {
  town.owner = ownerId;
  town.faction = faction;
  town.buildings = [...START_TOWN_BUILDINGS];
  town.garrison = emptyArmy();
  town.available = {};
  applyWeeklyGrowth(town);
  town.builtToday = false;
  town.guildSpells = rollGuildSpells(rng);
  town.tavernOffers = rollTavernOffers(rng, faction, usedNames);
}

// ----- Resources ----------------------------------------------------------------------------

/**
 * Whether `res` covers `cost`. Fails closed on corrupt numbers: a NaN cost (e.g. from a NaN count) or a
 * NaN balance never counts as affordable.
 */
export function hasResources(res: Resources, cost: ResourceCost): boolean {
  for (const r of RESOURCE_IDS) {
    const c = cost[r];
    if (c === undefined) continue;
    if (Number.isNaN(c)) return false;
    if (c > 0 && !((res[r] ?? 0) >= c)) return false;
  }
  return true;
}

/** res -= cost (mutates). */
export function subtractResources(res: Resources, cost: ResourceCost): void {
  for (const r of RESOURCE_IDS) {
    const c = cost[r];
    if (c) res[r] = (res[r] ?? 0) - c;
  }
}

/** res += gain (mutates). */
export function addResources(res: Resources, gain: ResourceCost): void {
  for (const r of RESOURCE_IDS) {
    const g = gain[r];
    if (g) res[r] = (res[r] ?? 0) + g;
  }
}

/** cost * n (only resources present in `cost`). */
export function scaleCost(cost: ResourceCost, n: number): ResourceCost {
  const out: ResourceCost = {};
  for (const r of RESOURCE_IDS) {
    const c = cost[r];
    if (c !== undefined) out[r] = c * n;
  }
  return out;
}

/** Largest n with hasResources(res, cost * n). Infinity if the cost is free (callers must cap it). */
export function maxAffordable(res: Resources, cost: ResourceCost): number {
  let best = Infinity;
  for (const r of RESOURCE_IDS) {
    const c = cost[r] ?? 0;
    if (Number.isNaN(c)) return 0;
    if (c <= 0) continue;
    const have = res[r] ?? 0;
    best = Math.min(best, have >= 0 ? Math.floor(have / c) : 0); // negative or NaN balance: 0
  }
  return best;
}

/** Percentage of the fair value paid by the NPC market: min(50 + 10*(markets-1), 80); 0 without market. */
function marketPct(markets: number): number {
  if (!(markets >= 1)) return 0;
  return Math.min(50 + 10 * (Math.floor(markets) - 1), 80);
}

/**
 * NPC market rate (units of `get` per unit of `give`):
 * RESOURCE_VALUE[give] / RESOURCE_VALUE[get] * min(0.5 + 0.1*(markets-1), 0.8). 0 if no market, give===get
 * or an unknown resource id.
 */
export function npcTradeRate(give: ResourceId, get: ResourceId, markets: number): number {
  if (give === get || !isResourceId(give) || !isResourceId(get)) return 0;
  return (RESOURCE_VALUE[give] * marketPct(markets)) / (RESOURCE_VALUE[get] * 100);
}

/**
 * Units of `get` received for `amount` units of `give`: floor(amount * rate), computed with exact integer
 * arithmetic (use this rather than multiplying npcTradeRate yourself). Must be >= 1 for a valid trade.
 */
export function npcTradeAmount(give: ResourceId, get: ResourceId, amount: number, markets: number): number {
  if (give === get || !(amount > 0) || !isResourceId(give) || !isResourceId(get)) return 0;
  const num = Math.floor(amount) * RESOURCE_VALUE[give] * marketPct(markets);
  const den = RESOURCE_VALUE[get] * 100;
  return Math.floor(num / den);
}

// ----- Income & score ----------------------------------------------------------------------------

/**
 * A player's daily income: hall gold + treasury rare resource per owned town, MINE_INCOME per owned mine,
 * Estates skill + artifact goldPerDay per owned hero.
 */
export function dailyIncome(playerId: string, objects: Iterable<WorldObject>, heroes: Iterable<Pick<Hero, 'owner' | 'skills' | 'artifacts'>>): Resources {
  const inc = zeroResources();
  for (const o of objects) {
    if (o.kind === 'town' && o.owner === playerId) {
      inc.gold += HALL_INCOME[townLevel(o, 'hall')] ?? 0;
      if (o.buildings.includes('treasury')) inc[FACTIONS[o.faction].treasuryResource] += 1;
    } else if (o.kind === 'mine' && o.owner === playerId) {
      inc[o.resource] += MINE_INCOME[o.resource];
    }
  }
  for (const h of heroes) {
    if (h.owner !== playerId) continue;
    inc.gold += skillValue(h.skills, 'estates') + heroArtifactBonus(h).goldPerDay;
  }
  return inc;
}

/**
 * Leaderboard score: 1000 x towns + 250 x mines + sum(150 x hero level) +
 * floor(sum(armyValue of heroes and owned garrisons) / 200).
 */
export function computeScore(playerId: string, objects: Iterable<WorldObject>, heroes: Iterable<Pick<HeroPublic, 'owner' | 'level' | 'army'>>): number {
  let towns = 0;
  let mines = 0;
  let levels = 0;
  let value = 0;
  for (const o of objects) {
    if (o.kind === 'town' && o.owner === playerId) {
      towns++;
      value += armyValue(o.garrison);
    } else if (o.kind === 'mine' && o.owner === playerId) {
      mines++;
    }
  }
  for (const h of heroes) {
    if (h.owner !== playerId) continue;
    levels += h.level;
    value += armyValue(h.army);
  }
  return 1000 * towns + 250 * mines + 150 * levels + Math.floor(value / 200);
}

// ----- Hero creation, armies, guilds, taverns -------------------------------------------------------

/**
 * A fresh level-1 hero of a class: class start stats/skills/spells, full mana, and full movement for
 * `p.army` (optional; empty army if omitted — recompute movement if you assign an army later).
 */
export function newHero(p: {
  id: string; owner: string; name: string; heroClass: HeroClassId; portrait: number; x: number; y: number; army?: Army;
}): Hero {
  const cls = getHeroClass(p.heroClass);
  const hero: Hero = {
    id: p.id,
    owner: p.owner,
    name: p.name,
    faction: cls.faction,
    heroClass: cls.id,
    portrait: p.portrait,
    x: p.x,
    y: p.y,
    level: 1,
    army: p.army ? normalizeArmy(p.army) : emptyArmy(),
    inBattle: null,
    facing: 1,
    xp: 0,
    attack: cls.start.attack,
    defense: cls.start.defense,
    power: cls.start.power,
    knowledge: cls.start.knowledge,
    mana: 0,
    movement: 0,
    skills: cls.startSkills.map((s) => ({ id: s.id, level: s.level })),
    spells: [...cls.startSpells],
    artifacts: {},
    backpack: [],
    levelUps: [],
  };
  hero.mana = heroMaxMana(hero);
  hero.movement = heroMaxMovement(hero);
  return hero;
}

/** Starting army: tier-1 x rng(10,16) and tier-2 x rng(4,7) of the faction. */
export function startingArmy(faction: FactionId, rng: Rng): Army {
  const army = emptyArmy();
  army[0] = { creature: factionCreature(faction, 1), count: rng.int(10, 16) };
  army[1] = { creature: factionCreature(faction, 2), count: rng.int(4, 7) };
  return army;
}

/** Army of a hero hired in a tavern: tier-1 x rng(4,8). */
export function hireArmy(faction: FactionId, rng: Rng): Army {
  const army = emptyArmy();
  army[0] = { creature: factionCreature(faction, 1), count: rng.int(4, 8) };
  return army;
}

const SPELL_ORDER = new Map<SpellId, number>(SPELL_LIST.map((s, i) => [s.id, i]));

/** 6 guild spells: 2 distinct per circle (1, 2, 3), ordered by level (then catalogue order). */
export function rollGuildSpells(rng: Rng): SpellId[] {
  const out: SpellId[] = [];
  for (const level of [1, 2, 3] as const) {
    const pool = SPELL_LIST.filter((s) => s.level === level).map((s) => s.id);
    rng.shuffle(pool);
    const chosen = pool.slice(0, 2).sort((a, b) => (SPELL_ORDER.get(a) ?? 0) - (SPELL_ORDER.get(b) ?? 0));
    out.push(...chosen);
  }
  return out;
}

const ROMAN: [number, string][] = [
  [1000, 'M'], [900, 'CM'], [500, 'D'], [400, 'CD'], [100, 'C'], [90, 'XC'],
  [50, 'L'], [40, 'XL'], [10, 'X'], [9, 'IX'], [5, 'V'], [4, 'IV'], [1, 'I'],
];

/** Roman numeral of a positive integer (e.g. 4 -> "IV"). */
export function toRoman(n: number): string {
  let v = Math.max(1, Math.floor(n));
  let s = '';
  for (const [value, sym] of ROMAN) {
    while (v >= value) {
      s += sym;
      v -= value;
    }
  }
  return s;
}

/**
 * A random faction hero name not in `usedNames` (not mutated). When every name is taken, falls back to
 * "<name> II", "<name> III", ... (lowest free numeral).
 */
export function pickHeroName(faction: FactionId, usedNames: Set<string>, rng: Rng): string {
  const names = FACTIONS[faction].heroNames;
  const free = names.filter((n) => !usedNames.has(n));
  if (free.length > 0) return rng.pick(free);
  const bases = rng.shuffle([...names]);
  for (let i = 2; i < 4000; i++) {
    for (const base of bases) {
      const candidate = `${base} ${toRoman(i)}`;
      if (!usedNames.has(candidate)) return candidate;
    }
  }
  return `${bases[0]} ${rng.int(4000, 999_999)}`;
}

/**
 * Two tavern offers: [one of `faction`, one of any faction]. Each has a random class of its faction, an
 * unused hero name (distinct from each other; `usedNames` is not mutated) and a random portrait seed.
 */
export function rollTavernOffers(rng: Rng, faction: FactionId, usedNames: Set<string>): TavernOffer[] {
  const used = new Set(usedNames);
  const offers: TavernOffer[] = [];
  for (const f of [faction, rng.pick(FACTION_IDS)]) {
    const heroClass = rng.pick(FACTIONS[f].heroClasses);
    const name = pickHeroName(f, used, rng);
    used.add(name);
    offers.push({ name, heroClass, faction: f, portrait: rng.int(1, 999_999) });
  }
  return offers;
}

/** Recruitment cost of `count` creatures. */
export function recruitCost(creature: CreatureId, count: number): ResourceCost {
  return scaleCost(getCreature(creature).cost, count);
}

/** True if `id` is a known creature id. */
export function isCreatureId(id: unknown): id is CreatureId {
  return typeof id === 'string' && hasOwn(CREATURES, id);
}
