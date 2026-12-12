// =============================================================================
// Banners of Aethra — core shared types (CONTRACT FILE, owned by the lead).
// Pure data types only. No DOM / Node APIs anywhere in /shared.
// Additive changes only (new optional fields / union members); record them in
// docs/CONTRACT_CHANGES.md.
// =============================================================================

// ----- Identifiers -----------------------------------------------------------

export type ResourceId = 'gold' | 'wood' | 'ore' | 'aether' | 'moonstone';
export const RESOURCE_IDS: readonly ResourceId[] = ['gold', 'wood', 'ore', 'aether', 'moonstone'];
export type Resources = Record<ResourceId, number>;
export type ResourceCost = Partial<Record<ResourceId, number>>;

export type FactionId = 'dominion' | 'sylvan' | 'covenant';
export const FACTION_IDS: readonly FactionId[] = ['dominion', 'sylvan', 'covenant'];

export type CreatureId = string; // keys of CREATURES in shared/data/creatures.ts
export type ArtifactId = string; // keys of ARTIFACTS in shared/data/artifacts.ts
export type HeroClassId = string; // keys of HERO_CLASSES in shared/data/factions.ts

/** Terrain index = position in TERRAIN_IDS; encoded as one digit char in MapStatic.terrain. */
export type TerrainId = 'grass' | 'dirt' | 'sand' | 'snow' | 'swamp' | 'rough' | 'lava' | 'water';
export const TERRAIN_IDS: readonly TerrainId[] = ['grass', 'dirt', 'sand', 'snow', 'swamp', 'rough', 'lava', 'water'];

/** Obstacle index = position in OBSTACLE_IDS; encoded as one digit char in MapStatic.obstacles. */
export type ObstacleId = 'none' | 'forest' | 'mountain' | 'rocks';
export const OBSTACLE_IDS: readonly ObstacleId[] = ['none', 'forest', 'mountain', 'rocks'];

export type PrimaryStat = 'attack' | 'defense' | 'power' | 'knowledge';
export const PRIMARY_STATS: readonly PrimaryStat[] = ['attack', 'defense', 'power', 'knowledge'];

export type SkillId =
  | 'logistics' | 'pathfinding' | 'scouting' | 'archery' | 'offense' | 'armor'
  | 'leadership' | 'fortune' | 'wisdom' | 'sorcery' | 'mysticism' | 'estates' | 'soulharvest';

export type SpellId =
  | 'firebolt' | 'valor' | 'ironhide' | 'swiftness' | 'farsight'
  | 'frost_lance' | 'mire' | 'enfeeble' | 'fury' | 'mending'
  | 'storm_chain' | 'starfall' | 'waygate';

export type AbilityId =
  | 'ranged'               // can shoot (has shots)
  | 'flying'               // moves to any free hex within speed, ignoring obstacles/units
  | 'noRetaliation'        // enemies cannot retaliate against this unit's melee attacks
  | 'doubleStrike'         // melee attacks strike twice (retaliation happens after the 1st strike)
  | 'unlimitedRetaliation' // retaliates against every melee attack
  | 'regenerate'           // top creature heals to full at the start of its turn
  | 'lifeDrain'            // heals itself by 50% of melee damage dealt; may revive own dead up to startCount
  | 'breath'               // melee attack also hits the unit on the hex directly behind the target
  | 'charge'               // +6% melee damage per hex moved this turn before attacking
  | 'undead'               // morale always 0
  | 'noMeleePenalty'       // ranged unit that does not suffer the 50% melee penalty
  | 'curse';               // 30% chance per attack: target deals -30% damage for 2 rounds

export type ArtifactSlot = 'weapon' | 'armor' | 'helm' | 'amulet' | 'ring' | 'boots';
export const ARTIFACT_SLOTS: readonly ArtifactSlot[] = ['weapon', 'armor', 'helm', 'amulet', 'ring', 'boots'];

/** Common building ids (same ids for all factions; display names differ per faction). */
export type BuildingId =
  | 'hall1' | 'hall2' | 'hall3' | 'hall4'
  | 'fort1' | 'fort2' | 'fort3'
  | 'tavern' | 'market' | 'treasury'
  | 'guild1' | 'guild2' | 'guild3'
  | 'dwell1' | 'dwell2' | 'dwell3' | 'dwell4' | 'dwell5' | 'dwell6' | 'dwell7';

// ----- Static data definitions --------------------------------------------------

export type CreatureBody =
  | 'humanoid' | 'beast' | 'dragon' | 'spirit' | 'tree' | 'plant' | 'golem' | 'brute';
export type CreatureMount = 'none' | 'horse' | 'elk' | 'hawk';
export type CreatureWeapon =
  | 'none' | 'spear' | 'bow' | 'sword' | 'staff' | 'axe' | 'lance' | 'club' | 'scythe' | 'claws';
export type CreatureTrait =
  | 'shield' | 'robe' | 'skeletal' | 'flaming' | 'glowing' | 'hood' | 'heavy' | 'horns' | 'wings' | 'vines' | 'crystal';

/** Rendering hints for the procedural creature painter. Colors are CSS hex strings. */
export interface CreatureArt {
  body: CreatureBody;
  mount: CreatureMount;
  weapon: CreatureWeapon;
  traits: CreatureTrait[];
  primary: string;   // main body / armor / bark color
  secondary: string; // cloth / fur / leaves color
  accent: string;    // trim / glow / eyes color
  scale: number;     // 0.6 .. 1.5 relative drawing size
}

export interface CreatureDef {
  id: CreatureId;
  name: string;
  plural: string;
  faction: FactionId | 'neutral';
  tier: 1 | 2 | 3 | 4 | 5 | 6 | 7;
  attack: number;
  defense: number;
  minDamage: number;
  maxDamage: number;
  hp: number;
  speed: number;
  shots: number; // 0 for non-ranged
  growth: number; // creatures per week in a basic dwelling
  cost: ResourceCost;
  abilities: AbilityId[];
  art: CreatureArt;
  description: string;
}

export interface HeroClassDef {
  id: HeroClassId;
  name: string;
  faction: FactionId;
  kind: 'might' | 'magic';
  start: Record<PrimaryStat, number>;
  /** Level-up weights per primary stat (sum 100). */
  statWeights: Record<PrimaryStat, number>;
  /** Relative weights for being offered a new secondary skill. Missing = 0 (never offered). */
  skillWeights: Partial<Record<SkillId, number>>;
  startSkills: SkillEntry[];
  startSpells: SpellId[];
}

export interface FactionDef {
  id: FactionId;
  name: string;           // e.g. "Dominion of the Sun"
  short: string;          // e.g. "Dominion"
  description: string;
  colors: { primary: string; secondary: string; accent: string };
  creatures: [CreatureId, CreatureId, CreatureId, CreatureId, CreatureId, CreatureId, CreatureId]; // tier 1..7
  heroClasses: [HeroClassId, HeroClassId]; // [might, magic]
  /** Rare resource this faction's treasury produces. */
  treasuryResource: 'aether' | 'moonstone';
  townNames: string[];
  heroNames: string[];
  buildingNames: Partial<Record<BuildingId, string>>; // overrides for faction flavor (dwellings always overridden)
}

export type BuildingKind = 'hall' | 'fort' | 'tavern' | 'market' | 'treasury' | 'guild' | 'dwelling';

export interface BuildingDef {
  id: BuildingId;
  kind: BuildingKind;
  name: string; // generic name (faction overrides in FactionDef.buildingNames)
  level: number; // hall 1-4, fort 1-3, guild 1-3, dwelling tier 1-7, others 1
  cost: ResourceCost;
  requires: BuildingId[];
  description: string;
}

export type SpellTarget = 'enemy' | 'ally' | 'hex' | 'adventure';

export interface SpellDef {
  id: SpellId;
  name: string;
  level: 1 | 2 | 3;
  mana: number;
  target: SpellTarget;
  description: string;
  /** Icon hints for the procedural icon painter. */
  icon: { color: string; glyph: 'bolt' | 'flame' | 'shield' | 'wing' | 'eye' | 'ice' | 'chain' | 'star' | 'heart' | 'swirl' | 'sword' | 'skull' | 'gate' };
}

export interface SkillDef {
  id: SkillId;
  name: string;
  /** Effect magnitude at levels 1 (Basic), 2 (Advanced), 3 (Expert). Units given in description. */
  values: [number, number, number];
  description: string;
  factionOnly?: FactionId;
}

export interface ArtifactBonus {
  attack?: number;
  defense?: number;
  power?: number;
  knowledge?: number;
  movementPct?: number;   // +% max movement points
  morale?: number;
  luck?: number;
  spellDamagePct?: number;
  goldPerDay?: number;
  vision?: number;
  manaRegen?: number;
}

export interface ArtifactDef {
  id: ArtifactId;
  name: string;
  slot: ArtifactSlot;
  rarity: 'minor' | 'major' | 'relic';
  bonus: ArtifactBonus;
  description: string;
  icon: { color: string; shape: 'blade' | 'mail' | 'helm' | 'amulet' | 'ring' | 'boots' | 'crown' | 'shield' | 'orb' };
}

// ----- World map -------------------------------------------------------------------

export interface MapStatic {
  name: string;
  seed: number;
  width: number;
  height: number;
  /** length width*height; char = digit index into TERRAIN_IDS. Row-major (index = y*width + x). */
  terrain: string;
  /** length width*height; char = digit index into OBSTACLE_IDS. */
  obstacles: string;
  /** length width*height; '1' = road, '0' = none. */
  roads: string;
}

/** Decoded, typed-array form of MapStatic (see shared/grid.ts decodeMap). */
export interface DecodedMap {
  width: number;
  height: number;
  terrain: Uint8Array;
  obstacles: Uint8Array;
  roads: Uint8Array;
}

export type ObjKind =
  | 'town' | 'mine' | 'resource' | 'chest' | 'artifact' | 'monster'
  | 'dwelling' | 'shrine' | 'statue' | 'well' | 'portal';

interface ObjBase {
  id: string;
  kind: ObjKind;
  /** The object's visit tile. Footprint tiles (blocked) are given by OBJECT_FOOTPRINTS in shared/grid.ts. */
  x: number;
  y: number;
}

export interface TavernOffer {
  name: string;
  heroClass: HeroClassId;
  faction: FactionId;
  portrait: number;
}

export interface TownObj extends ObjBase {
  kind: 'town';
  name: string;
  faction: FactionId;
  owner: string | null; // player id
  buildings: BuildingId[];
  builtToday: boolean;
  garrison: Army;
  /** Creatures available for recruitment now, by creature id. Hidden (empty) for non-owners. */
  available: Record<CreatureId, number>;
  /** Spells taught by this town's mage guild (level <= built guild level). Hidden for non-owners. */
  guildSpells: SpellId[];
  /** Heroes for hire in the tavern. Hidden for non-owners. */
  tavernOffers: TavernOffer[];
  /** True for towns that new players can be assigned to when unowned. */
  startSite: boolean;
}

export interface MineObj extends ObjBase { kind: 'mine'; resource: ResourceId; owner: string | null; }
export interface ResourceObj extends ObjBase { kind: 'resource'; resource: ResourceId; amount: number; }
export interface ChestObj extends ObjBase { kind: 'chest'; gold: number; xp: number; }
export interface ArtifactObj extends ObjBase { kind: 'artifact'; artifact: ArtifactId; }
export interface MonsterObj extends ObjBase { kind: 'monster'; creature: CreatureId; count: number; }
export interface DwellingObj extends ObjBase { kind: 'dwelling'; creature: CreatureId; available: number; owner: string | null; }
export interface ShrineObj extends ObjBase { kind: 'shrine'; spell: SpellId; }
export interface StatueObj extends ObjBase { kind: 'statue'; stat: PrimaryStat; visitedBy: string[]; /* hero ids */ }
export interface WellObj extends ObjBase { kind: 'well'; visitedToday: string[]; /* hero ids */ }
export interface PortalObj extends ObjBase { kind: 'portal'; target: string; /* id of the paired portal */ }

export type WorldObject =
  | TownObj | MineObj | ResourceObj | ChestObj | ArtifactObj | MonsterObj
  | DwellingObj | ShrineObj | StatueObj | WellObj | PortalObj;

// ----- Armies & heroes ---------------------------------------------------------------

export const ARMY_SLOTS = 7;
export interface ArmyStack { creature: CreatureId; count: number; }
/** Always exactly ARMY_SLOTS entries; null = empty slot. */
export type Army = (ArmyStack | null)[];

export interface SkillEntry { id: SkillId; level: 1 | 2 | 3; }

export interface LevelUpChoice {
  level: number;          // the level reached
  stat: PrimaryStat;      // primary stat already granted (+1)
  skillOptions: SkillId[]; // 0-2 options; player picks one (new skill at level 1, or +1 level to an owned skill)
}

/** What other (non-allied) players can see about a hero. */
export interface HeroPublic {
  id: string;
  owner: string;
  name: string;
  faction: FactionId;
  heroClass: HeroClassId;
  portrait: number; // seed for the procedural portrait
  x: number;
  y: number;
  level: number;
  army: Army;
  inBattle: string | null; // battle id
  /** Last movement direction for sprite facing: 1 = right, -1 = left. */
  facing: 1 | -1;
}

/** Full hero record (sent only to the owner). */
export interface Hero extends HeroPublic {
  xp: number;
  attack: number;
  defense: number;
  power: number;
  knowledge: number;
  mana: number;
  movement: number; // remaining movement points today
  skills: SkillEntry[];
  spells: SpellId[];
  artifacts: Partial<Record<ArtifactSlot, ArtifactId>>;
  backpack: ArtifactId[];
  levelUps: LevelUpChoice[]; // pending level-up choices (oldest first)
}

// ----- Players & social ------------------------------------------------------------------

export interface PlayerPublic {
  id: string;
  name: string;
  faction: FactionId;
  color: number; // index into PLAYER_COLORS
  allianceId: string | null;
  online: boolean;
  score: number;
}

export interface PlayerPrivate extends PlayerPublic {
  resources: Resources;
}

export interface Alliance {
  id: string;
  name: string;
  tag: string; // 2-4 uppercase letters/digits
  leader: string; // player id
  members: string[]; // player ids (leader included)
  invites: string[]; // invited player ids
  createdAt: number;
}

export interface TradeOrder {
  id: string;
  seller: string; // player id
  sellerName: string;
  give: { res: ResourceId; amount: number };
  want: { res: ResourceId; amount: number };
  createdAt: number;
}

export type ChatChannel = 'global' | 'alliance' | 'whisper' | 'system';

export interface ChatMessage {
  id: number;
  channel: ChatChannel;
  from: string | null; // player id; null for system
  fromName: string;
  to?: string; // whisper target player id
  toName?: string;
  text: string;
  ts: number;
}

export interface LeaderboardEntry {
  rank: number;
  playerId: string;
  name: string;
  faction: FactionId;
  color: number;
  allianceTag: string | null;
  score: number;
  towns: number;
  heroes: number;
  topHeroLevel: number;
}

export interface TimeInfo {
  day: number;         // absolute day, starting at 1. week = floor((day-1)/7)+1, dayOfWeek = (day-1)%7+1
  dayLengthMs: number;
  dayStartedAt: number; // server epoch ms
  serverNow: number;    // server epoch ms when this was sent
}

// ----- Battle ------------------------------------------------------------------------------

export const BATTLE_COLS = 15;
export const BATTLE_ROWS = 11;

/** Battle hex in "odd-r" offset coordinates: c = column 0..14, r = row 0..10. Index = r*15 + c. */
export interface Hex { c: number; r: number; }

export type BattleKind = 'monster' | 'hero' | 'town';

export interface BattleEffect {
  id: SpellId | 'curse';
  rounds: number; // remaining rounds (decremented at the end of each round; removed at 0)
  value: number;  // magnitude (meaning depends on id)
}

export interface BattleUnit {
  uid: number;
  side: 0 | 1; // 0 = attacker (left), 1 = defender (right)
  creature: CreatureId;
  count: number;      // living creatures (0 = dead)
  startCount: number; // count at battle start (cap for revives)
  hpTop: number;      // remaining hp of the top creature (1..hp)
  c: number;
  r: number;
  retaliations: number; // remaining retaliations this round
  shots: number;
  acted: boolean;
  waited: boolean;
  defending: boolean;
  moraleUsed: boolean; // extra morale action already granted this round
  movedThisTurn: number; // hexes moved during current activation (for 'charge')
  effects: BattleEffect[];
  slot: number; // army slot it came from (-1 for summoned/raised)
}

export interface BattleHero {
  id: string;
  name: string;
  faction: FactionId;
  heroClass: HeroClassId;
  portrait: number;
  level: number;
  attack: number;    // totals including artifacts
  defense: number;
  power: number;
  knowledge: number;
  mana: number;
  spells: SpellId[];
  skills: SkillEntry[];
  morale: number;
  luck: number;
  spellDamagePct: number; // sorcery + artifacts
}

export interface BattleSide {
  playerId: string | null; // null = neutral monsters / unowned garrison
  name: string;
  color: number; // PLAYER_COLORS index, -1 for neutral
  hero: BattleHero | null;
  castThisRound: boolean;
  auto: boolean; // controlled by AI
  defenseBonus: number; // flat defense bonus for all units (town fortifications)
}

export interface BattleState {
  id: string;
  kind: BattleKind;
  seed: number;
  rng: number; // current PRNG state (see shared/rng.ts)
  round: number; // starts at 1
  terrain: TerrainId;
  obstacles: number[]; // hex indices
  units: BattleUnit[];
  sides: [BattleSide, BattleSide];
  /** Units still to act this round, in order. queue[0] is the active unit. */
  queue: number[];
  active: number | null; // uid of the unit whose turn it is
  status: 'active' | 'finished';
  winner: 0 | 1 | null;
  retreated: 0 | 1 | null;
  /** Server-filled: epoch ms when the current human turn times out (null = no timer). */
  turnDeadline: number | null;
  /** Engine-maintained running total of the hp of ENEMY creatures killed by each side (melee, retaliation,
   *  shots, breath splash, spells; friendly fire is not credited). Basis of BattleOutcome.killedHp. */
  killedHp?: [number, number];
}

export type BattleAction =
  | { type: 'move'; to: Hex }
  | { type: 'attack'; target: number; from?: Hex } // melee; from = hex to strike from (auto-chosen if omitted)
  | { type: 'shoot'; target: number }
  | { type: 'wait' }
  | { type: 'defend' }
  | { type: 'cast'; spell: SpellId; target?: Hex } // unit-target spells: hex of the target unit
  | { type: 'retreat' }
  | { type: 'auto'; on: boolean }; // handled by the server battle manager (engine ignores)

export type BattleEvent =
  | { type: 'round'; round: number }
  | { type: 'turn'; uid: number }
  | { type: 'move'; uid: number; path: Hex[] }
  | { type: 'attack'; uid: number; target: number; damage: number; kills: number; retaliation: boolean; lucky: boolean }
  | { type: 'shoot'; uid: number; target: number; damage: number; kills: number; lucky: boolean }
  | { type: 'splash'; uid: number; target: number; damage: number; kills: number }
  | { type: 'death'; uid: number }
  | { type: 'wait'; uid: number }
  | { type: 'defend'; uid: number }
  | { type: 'morale'; uid: number; good: boolean }
  | { type: 'regen'; uid: number; amount: number }
  | { type: 'drain'; uid: number; amount: number; revived: number }
  | { type: 'cast'; side: 0 | 1; spell: SpellId; target: Hex | null; targets: number[] }
  | { type: 'spellDamage'; uid: number; damage: number; kills: number }
  | { type: 'heal'; uid: number; amount: number; revived: number }
  | { type: 'effect'; uid: number; effect: SpellId | 'curse'; rounds: number }
  | { type: 'effectEnd'; uid: number; effect: SpellId | 'curse' }
  | { type: 'retreat'; side: 0 | 1 }
  | { type: 'end'; winner: 0 | 1 };

export interface BattleOutcome {
  winner: 0 | 1;
  retreated: 0 | 1 | null;
  /** Surviving armies mapped back to original army slots (length ARMY_SLOTS each). */
  survivors: [Army, Army];
  /** Creatures lost per side (aggregated by creature). */
  losses: [ArmyStack[], ArmyStack[]];
  /** Total hp of enemy creatures killed by each side (basis for xp). */
  killedHp: [number, number];
}

/** Summary sent to participants when a battle ends. */
export interface BattleSummary {
  battleId: string;
  kind: BattleKind;
  winner: 0 | 1;
  retreated: 0 | 1 | null;
  yourSide: 0 | 1 | null;
  sides: [
    { name: string; heroName: string | null; losses: ArmyStack[] },
    { name: string; heroName: string | null; losses: ArmyStack[] },
  ];
  xpGained: number; // by the receiving player's hero (0 if none)
  raised: ArmyStack | null; // soulharvest result for the receiving player
  text: string; // human-readable result line
}

/** Structured game events for toasts and the event log. `text` is always present. */
export type GameEvent =
  | { type: 'pickup'; text: string; heroId: string; resources?: ResourceCost; artifact?: ArtifactId; xp?: number }
  | { type: 'visit'; text: string; heroId: string; objId: string }
  | { type: 'levelUp'; text: string; heroId: string }
  | { type: 'newDay'; text: string; day: number; income: ResourceCost }
  | { type: 'newWeek'; text: string; week: number }
  | { type: 'townCaptured'; text: string; townId: string; by: string; from: string | null }
  | { type: 'mineCaptured'; text: string; mineId: string; by: string }
  | { type: 'attacked'; text: string; by: string }
  | { type: 'heroDefeated'; text: string; heroId: string }
  | { type: 'dwelling'; text: string; heroId: string; objId: string } // client opens recruit dialog
  | { type: 'townEntered'; text: string; heroId: string; townId: string } // client may open town screen
  | { type: 'meet'; text: string; heroId: string; otherHeroId: string } // client opens exchange dialog
  | { type: 'world'; text: string }; // world-wide announcement
