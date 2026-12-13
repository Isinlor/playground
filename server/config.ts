// =============================================================================
// Server configuration (agent: server-core).
//
// loadConfig() reads the environment (see ServerConfig in server/types.ts), applies defaults and then
// the explicit overrides (tests pass overrides; `undefined` override values are ignored). Every value
// is validated and clamped to a sane range, so a typo in an env variable can never produce NaN timers
// or a negative map size.
//
//   PORT        HTTP/WebSocket port (default 8080, 0 = ephemeral)
//   DATA_DIR    directory for world.json / accounts.json (default ./data)
//   DAY_MS      length of one game day in ms (default DEFAULT_DAY_LENGTH_MS)
//   MAP_SIZE    width = height of a newly generated world (default 96, 64..192)
//   SEED        world seed for a NEW world (number or any text; default random)
//   MAX_HEROES  heroes per player (default MAX_HEROES)
//   TURN_MS     PvP battle turn timer (default PVP_TURN_MS)
//   DORMANT_DAYS  when the world is full, a new player takes over the start site of a realm whose owner
//              has been away this many days (default 14; 0 = never)
//   STATIC_DIR  directory with the built client (default: none; main.ts detects dist/client when run directly)
//   DEV         1/true = development mode (Vite serves the client)
// =============================================================================
import path from 'node:path';
import { randomBytes } from 'node:crypto';
import type { ServerConfig } from './types';
import {
  DEFAULT_DAY_LENGTH_MS, HERO_COST, MAX_HEROES, PVE_IDLE_AUTO_MS, PVP_TURN_MS,
} from '../shared/constants';
import { hashSeed } from '../shared/rng';

export const DEFAULT_PORT = 8080;
export const DEFAULT_MAP_SIZE = 96;
export const MIN_MAP_SIZE = 64;
export const MAX_MAP_SIZE = 192;
export const DEFAULT_SAVE_INTERVAL_MS = 30_000;
export const DEFAULT_DORMANT_DAYS = 14;
/** Shortest accepted day (tests use very short days; anything below is clamped). */
export const MIN_DAY_MS = 10;
export const MAX_DAY_MS = 7 * 24 * 3600 * 1000;

type Env = Record<string, string | undefined>;

function clampInt(v: number, min: number, max: number): number {
  return Math.min(max, Math.max(min, Math.round(v)));
}

/** Integer env value clamped to [min, max]; missing or malformed values fall back to the default. */
function envInt(env: Env, name: string, fallback: number, min: number, max: number): number {
  const raw = env[name];
  if (raw === undefined || raw.trim() === '') return fallback;
  const n = Number(raw.trim());
  if (!Number.isFinite(n)) {
    console.warn(`[config] ignoring invalid ${name}=${JSON.stringify(raw)}`);
    return fallback;
  }
  return clampInt(n, min, max);
}

/** A uint32 seed: numeric strings are used as-is, any other text is hashed. */
export function parseSeed(raw: string | undefined): number | null {
  if (raw === undefined || raw.trim() === '') return null;
  const s = raw.trim();
  const n = Number(s);
  if (Number.isFinite(n) && Number.isInteger(n)) return n >>> 0;
  return hashSeed('seed', s);
}

export function randomSeed(): number {
  return randomBytes(4).readUInt32LE(0);
}

function envFlag(env: Env, name: string): boolean {
  const v = (env[name] ?? '').trim().toLowerCase();
  return v === '1' || v === 'true' || v === 'yes' || v === 'on';
}

/** Validates/clamps a complete config (used after merging overrides, which may come from tests). */
export function sanitizeConfig(c: ServerConfig): ServerConfig {
  const num = (v: unknown, fallback: number): number => (typeof v === 'number' && Number.isFinite(v) ? v : fallback);
  return {
    port: clampInt(num(c.port, DEFAULT_PORT), 0, 65535),
    dataDir: path.resolve(typeof c.dataDir === 'string' && c.dataDir.trim() !== '' ? c.dataDir : './data'),
    dayLengthMs: clampInt(num(c.dayLengthMs, DEFAULT_DAY_LENGTH_MS), MIN_DAY_MS, MAX_DAY_MS),
    mapSize: clampInt(num(c.mapSize, DEFAULT_MAP_SIZE), MIN_MAP_SIZE, MAX_MAP_SIZE),
    seed: num(c.seed, 0) >>> 0,
    maxHeroes: clampInt(num(c.maxHeroes, MAX_HEROES), 1, 32),
    heroCost: clampInt(num(c.heroCost, HERO_COST), 0, 1_000_000_000),
    turnTimeMs: clampInt(num(c.turnTimeMs, PVP_TURN_MS), 1000, 24 * 3600 * 1000),
    pveIdleAutoMs: clampInt(num(c.pveIdleAutoMs, PVE_IDLE_AUTO_MS), 1000, 7 * 24 * 3600 * 1000),
    saveIntervalMs: clampInt(num(c.saveIntervalMs, DEFAULT_SAVE_INTERVAL_MS), 100, 24 * 3600 * 1000),
    dormantDays: clampInt(num(c.dormantDays, DEFAULT_DORMANT_DAYS), 0, 3650),
    staticDir: typeof c.staticDir === 'string' && c.staticDir.trim() !== '' ? path.resolve(c.staticDir) : null,
    dev: c.dev === true,
  };
}

/**
 * Builds the server configuration from the environment plus explicit overrides (overrides win;
 * properties whose value is `undefined` are ignored).
 */
export function loadConfig(overrides: Partial<ServerConfig> = {}, env: Env = process.env): ServerConfig {
  const staticEnv = env.STATIC_DIR?.trim();
  const base: ServerConfig = {
    port: envInt(env, 'PORT', DEFAULT_PORT, 0, 65535),
    dataDir: env.DATA_DIR?.trim() || './data',
    dayLengthMs: envInt(env, 'DAY_MS', DEFAULT_DAY_LENGTH_MS, MIN_DAY_MS, MAX_DAY_MS),
    mapSize: envInt(env, 'MAP_SIZE', DEFAULT_MAP_SIZE, MIN_MAP_SIZE, MAX_MAP_SIZE),
    seed: parseSeed(env.SEED) ?? randomSeed(),
    maxHeroes: envInt(env, 'MAX_HEROES', MAX_HEROES, 1, 32),
    heroCost: HERO_COST,
    turnTimeMs: envInt(env, 'TURN_MS', PVP_TURN_MS, 1000, 24 * 3600 * 1000),
    pveIdleAutoMs: PVE_IDLE_AUTO_MS,
    saveIntervalMs: DEFAULT_SAVE_INTERVAL_MS,
    dormantDays: envInt(env, 'DORMANT_DAYS', DEFAULT_DORMANT_DAYS, 0, 3650),
    staticDir: staticEnv ? staticEnv : null,
    dev: envFlag(env, 'DEV'),
  };
  const merged: ServerConfig = { ...base };
  for (const key of Object.keys(overrides) as (keyof ServerConfig)[]) {
    const v = overrides[key];
    if (v !== undefined) (merged as unknown as Record<string, unknown>)[key] = v;
  }
  return sanitizeConfig(merged);
}
