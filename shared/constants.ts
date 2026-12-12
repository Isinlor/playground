// Game-wide constants and tunables (CONTRACT FILE).
import type { ResourceId, Resources, TerrainId } from './types';

export const GAME_NAME = 'Banners of Aethra';

export interface PlayerColor { name: string; main: string; dark: string; light: string; }

/** Banner colors assigned to players (index stored in PlayerPublic.color). */
export const PLAYER_COLORS: readonly PlayerColor[] = [
  { name: 'Crimson', main: '#c0392b', dark: '#7b1f16', light: '#ec7063' },
  { name: 'Azure', main: '#2e6fd8', dark: '#173f80', light: '#7fb0ff' },
  { name: 'Emerald', main: '#25a35a', dark: '#135c31', light: '#7ddc9f' },
  { name: 'Amber', main: '#e0a526', dark: '#8a6110', light: '#ffd56e' },
  { name: 'Violet', main: '#8e44ad', dark: '#512566', light: '#c39bd3' },
  { name: 'Teal', main: '#17a2a2', dark: '#0b5c5c', light: '#76e0e0' },
  { name: 'Tangerine', main: '#e8672a', dark: '#8c3a12', light: '#ffa978' },
  { name: 'Rose', main: '#d6417f', dark: '#7d1f47', light: '#f59bc0' },
  { name: 'Slate', main: '#5d6d7e', dark: '#2e3842', light: '#a9b7c6' },
  { name: 'Lime', main: '#8bc34a', dark: '#4f7426', light: '#c5e99b' },
  { name: 'Bronze', main: '#a0522d', dark: '#5c2e17', light: '#d79a76' },
  { name: 'Ivory', main: '#d8d2bd', dark: '#8a8470', light: '#fffaf0' },
];
export const NEUTRAL_COLOR: PlayerColor = { name: 'Neutral', main: '#8c8c8c', dark: '#4a4a4a', light: '#cfcfcf' };

export function playerColor(index: number | null | undefined): PlayerColor {
  if (index == null || index < 0) return NEUTRAL_COLOR;
  return PLAYER_COLORS[index % PLAYER_COLORS.length];
}

export const RESOURCE_NAMES: Record<ResourceId, string> = {
  gold: 'Gold', wood: 'Wood', ore: 'Ore', aether: 'Aether', moonstone: 'Moonstone',
};

/** Value of one unit of each resource in gold (used by NPC market, AI, score). */
export const RESOURCE_VALUE: Record<ResourceId, number> = {
  gold: 1, wood: 100, ore: 100, aether: 250, moonstone: 250,
};

export const START_RESOURCES: Resources = { gold: 7500, wood: 20, ore: 20, aether: 5, moonstone: 5 };

export const MINE_INCOME: Record<ResourceId, number> = { gold: 1000, wood: 2, ore: 2, aether: 1, moonstone: 1 };

export const MINE_NAMES: Record<ResourceId, string> = {
  gold: 'Gold Mine', wood: 'Lumber Camp', ore: 'Ore Pit', aether: 'Aether Spring', moonstone: 'Moonstone Quarry',
};

// ----- Time -----
export const DEFAULT_DAY_LENGTH_MS = 180_000; // 3 minutes per game day (env DAY_MS overrides)
export const WEEK_LENGTH = 7;

// ----- Heroes -----
export const MAX_HEROES = 4;
export const HERO_COST = 2500;
export const MAX_SKILLS = 6;
export const BACKPACK_MAX = 16;
export const MAX_LEVEL = 30;
export const BASE_MANA_PER_KNOWLEDGE = 10;
export const BASE_MANA_REGEN = 2;

// ----- Adventure movement -----
/** Max movement points per day = MOVE_BASE + MOVE_PER_SPEED * slowestCreatureSpeed (clamped to 3..12),
 *  then multiplied by (1 + logistics% + artifact movement%). Empty army counts as speed MOVE_DEFAULT_SPEED. */
export const MOVE_BASE = 1200;
export const MOVE_PER_SPEED = 60;
export const MOVE_DEFAULT_SPEED = 6;

/** Orthogonal step cost when entering a tile of this terrain (0 = impassable). */
export const TERRAIN_COST: Record<TerrainId, number> = {
  grass: 100, dirt: 100, sand: 150, snow: 150, swamp: 175, rough: 125, lava: 125, water: 0,
};
/** Step cost when both tiles have a road (replaces terrain cost). */
export const ROAD_COST = 70;
/** Diagonal step cost = round(orthogonal * 141 / 100). */
export const DIAGONAL_NUM = 141;

// ----- Vision radii (Euclidean, in tiles) -----
export const VISION_HERO = 5;
export const VISION_TOWN = 6;
export const VISION_MINE = 2;
export const VISION_DWELLING = 2;

// ----- Battle -----
export const PVP_TURN_MS = 45_000;
export const PVE_IDLE_AUTO_MS = 10 * 60_000; // PvE battle with no input for this long gets auto-played
export const BATTLE_MAX_ROUNDS = 60; // after this the defender wins
export const DEFEND_BONUS_PCT = 30; // defending unit: defense * 1.3 (rounded up)
export const RANGED_FAR_DISTANCE = 10; // shots at targets farther than this deal 50%
export const LUCK_CHANCE_PER_POINT = 0.04; // max 3 points
export const MORALE_CHANCE_PER_POINT = 0.04; // max 3 points (negative morale: skip-turn chance)

// ----- Town defense -----
/** Flat defense bonus for defending units by fort level (0 = no fort). */
export const FORT_DEFENSE_BONUS = [0, 2, 4, 6];
/** Weekly growth multiplier by fort level. */
export const FORT_GROWTH_MULT = [1, 1, 1.5, 2];
export const HALL_INCOME = [0, 500, 1000, 2000, 4000];

// ----- Online -----
export const MAX_OPEN_ORDERS = 10;
export const ORDER_TTL_MS = 3 * 24 * 3600 * 1000;
export const CHAT_HISTORY = 100;
export const LEADERBOARD_SIZE = 25;
export const NEWCOMER_PROTECTION_DAYS = 3;
