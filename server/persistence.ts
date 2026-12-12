// =============================================================================
// Persistence (agent: server-core): data/world.json and data/accounts.json.
//
//  - Files are written atomically: the JSON goes to a temporary file in the same directory, is fsynced
//    and then renamed over the target, so a crash mid-write never leaves a truncated save.
//  - Both files are versioned (WorldState.version, AccountsFile.version). A file that cannot be parsed
//    or has an unknown version is moved aside (`world.json.corrupt-<timestamp>`) instead of being
//    overwritten, and the server starts with a fresh world / empty account list.
//  - Loaded data is normalized: missing collections are filled in, heroes pointing at battles that no
//    longer exist are released, accounts whose player vanished are detached (they get a new player on
//    their next login).
//  - Saver.save() snapshots (serializes) synchronously and writes asynchronously; writes are chained so
//    two saves never overlap, and unchanged content is not rewritten.
// =============================================================================
import fsp from 'node:fs/promises';
import type { FileHandle } from 'node:fs/promises';
import path from 'node:path';
import type { Account, PlayerState, ServerConfig, WorldState } from './types';
import type { WorldObject } from '../shared/types';
import { RESOURCE_IDS } from '../shared/types';
import { hashSeed } from '../shared/rng';
import { generateWorld } from '../shared/worldgen';
import { emptyArmy, normalizeArmy } from '../shared/rules';

export const WORLD_FILE = 'world.json';
export const ACCOUNTS_FILE = 'accounts.json';
export const WORLD_VERSION = 1;
export const ACCOUNTS_VERSION = 1;

/** On-disk format of accounts.json. */
export interface AccountsFile {
  version: typeof ACCOUNTS_VERSION;
  accounts: Record<string, Account>;
}

export interface LoadedState {
  world: WorldState | null;
  accounts: Record<string, Account>;
  /** Human-readable notes about repairs or files moved aside (for the start-up log). */
  notes: string[];
}

function isRecord(v: unknown): v is Record<string, unknown> {
  return typeof v === 'object' && v !== null && !Array.isArray(v);
}

function hasOwn(obj: object, key: PropertyKey): boolean {
  return Object.prototype.hasOwnProperty.call(obj, key);
}

/** A record (plain object without prototype tricks) or an empty one. */
function recordOr<T>(v: unknown): Record<string, T> {
  if (!isRecord(v)) return {};
  const out: Record<string, T> = {};
  for (const k of Object.keys(v)) out[k] = v[k] as T;
  return out;
}

/**
 * A collection of entities keyed by id: entries that are not objects are dropped (with a note), so a
 * damaged entry cannot make every later tick or sync throw.
 */
function entitiesOr<T>(v: unknown, what: string, notes: string[]): Record<string, T> {
  const out: Record<string, T> = {};
  for (const [k, e] of Object.entries(recordOr<unknown>(v))) {
    if (isRecord(e)) out[k] = e as T;
    else notes.push(`dropped malformed ${what} ${k}`);
  }
  return out;
}

// ----- World creation --------------------------------------------------------------------------

/** Generates a brand-new world for the configured size and seed. */
export function createWorldState(config: Pick<ServerConfig, 'seed' | 'mapSize'>, now: number): WorldState {
  const seed = config.seed >>> 0;
  const gen = generateWorld({ seed, size: config.mapSize });
  const objects: Record<string, WorldObject> = {};
  let maxNum = 0;
  for (const o of gen.objects) {
    objects[o.id] = o;
    const m = /(\d+)$/.exec(o.id);
    if (m) maxNum = Math.max(maxNum, Number(m[1]));
  }
  return {
    version: WORLD_VERSION,
    seed,
    createdAt: now,
    day: 1,
    dayStartedAt: now,
    rngState: hashSeed('aethra-world-rng', seed),
    nextId: Math.max(gen.objects.length, maxNum) + 1,
    map: gen.map,
    objects,
    heroes: {},
    players: {},
    alliances: {},
    orders: {},
    battles: {},
    battleMeta: {},
    chat: [],
    nextChatId: 1,
  };
}

// ----- Normalization -----------------------------------------------------------------------------

/**
 * Validates the structure of a parsed world.json and fills in anything missing. Throws a descriptive
 * Error when the data is not a usable world (wrong version, missing map).
 */
export function normalizeWorld(raw: unknown, notes: string[] = []): WorldState {
  if (!isRecord(raw)) throw new Error('world file is not a JSON object');
  if (raw.version !== WORLD_VERSION) throw new Error(`unsupported world version ${String(raw.version)}`);
  const map = raw.map;
  if (!isRecord(map) || typeof map.width !== 'number' || typeof map.height !== 'number'
    || typeof map.terrain !== 'string' || typeof map.obstacles !== 'string' || typeof map.roads !== 'string') {
    throw new Error('world file has no valid map');
  }
  const n = map.width * map.height;
  if (!(n > 0) || map.terrain.length !== n || map.obstacles.length !== n || map.roads.length !== n) {
    throw new Error('world map layers have the wrong size');
  }
  const num = (v: unknown, fallback: number): number => (typeof v === 'number' && Number.isFinite(v) ? v : fallback);
  const world: WorldState = {
    version: WORLD_VERSION,
    seed: num(raw.seed, 0) >>> 0,
    createdAt: num(raw.createdAt, Date.now()),
    day: Math.max(1, Math.floor(num(raw.day, 1))),
    dayStartedAt: num(raw.dayStartedAt, Date.now()),
    rngState: num(raw.rngState, 1) >>> 0,
    nextId: Math.max(1, Math.floor(num(raw.nextId, 1))),
    map: map as unknown as WorldState['map'],
    objects: entitiesOr(raw.objects, 'object', notes),
    heroes: entitiesOr(raw.heroes, 'hero', notes),
    players: entitiesOr(raw.players, 'player', notes),
    alliances: entitiesOr(raw.alliances, 'alliance', notes),
    orders: entitiesOr(raw.orders, 'order', notes),
    battles: entitiesOr(raw.battles, 'battle', notes),
    battleMeta: entitiesOr(raw.battleMeta, 'battle record', notes),
    chat: Array.isArray(raw.chat) ? (raw.chat.filter(isRecord) as unknown as WorldState['chat']) : [],
    nextChatId: Math.max(1, Math.floor(num(raw.nextChatId, 1))),
  };
  // Ids must never collide with existing ones, whatever nextId says.
  let maxNum = 0;
  for (const coll of [world.objects, world.heroes, world.players, world.alliances, world.orders, world.battles]) {
    for (const id of Object.keys(coll)) {
      const m = /(\d+)$/.exec(id);
      if (m) maxNum = Math.max(maxNum, Number(m[1]));
    }
  }
  if (world.nextId <= maxNum) world.nextId = maxNum + 1;
  // Battles that did not survive (or whose bookkeeping is gone) release their heroes.
  for (const id of Object.keys(world.battles)) {
    if (!hasOwn(world.battleMeta, id)) {
      delete world.battles[id];
      notes.push(`dropped battle ${id} without metadata`);
    }
  }
  for (const id of Object.keys(world.battleMeta)) {
    if (!hasOwn(world.battles, id)) delete world.battleMeta[id];
  }
  for (const hero of Object.values(world.heroes)) {
    if (!isRecord(hero)) continue;
    if (hero.inBattle !== null && !(typeof hero.inBattle === 'string' && hasOwn(world.battles, hero.inBattle))) {
      hero.inBattle = null;
    }
    hero.army = Array.isArray(hero.army) ? normalizeArmy(hero.army) : emptyArmy();
    if (!Array.isArray(hero.levelUps)) hero.levelUps = [];
    if (!Array.isArray(hero.backpack)) hero.backpack = [];
    if (!isRecord(hero.artifacts)) hero.artifacts = {};
  }
  for (const p of Object.values(world.players) as PlayerState[]) {
    // Every resource is a non-negative integer (also fills in resources added by a newer version).
    const res: Record<string, unknown> = isRecord(p.resources) ? p.resources : {};
    const resources = {} as PlayerState['resources'];
    for (const r of RESOURCE_IDS) {
      const v = res[r];
      resources[r] = typeof v === 'number' && Number.isFinite(v) && v > 0 ? Math.floor(v) : 0;
    }
    p.resources = resources;
    if (typeof p.explored !== 'string') p.explored = '';
    if (!isRecord(p.stats)) p.stats = { battlesWon: 0, battlesLost: 0, townsCaptured: 0, monstersSlain: 0 };
    if (p.allianceId !== null && !(typeof p.allianceId === 'string' && hasOwn(world.alliances, p.allianceId))) p.allianceId = null;
  }
  // Heroes of players that no longer exist are removed.
  for (const [id, hero] of Object.entries(world.heroes)) {
    if (!hasOwn(world.players, hero.owner)) {
      delete world.heroes[id];
      notes.push(`removed orphan hero ${id}`);
    }
  }
  return world;
}

/** Validates accounts.json content (raw = the parsed file). */
export function normalizeAccounts(raw: unknown, world: WorldState | null, notes: string[] = []): Record<string, Account> {
  if (!isRecord(raw)) throw new Error('accounts file is not a JSON object');
  if (raw.version !== ACCOUNTS_VERSION) throw new Error(`unsupported accounts version ${String(raw.version)}`);
  const accounts: Record<string, Account> = {};
  const src = recordOr<Record<string, unknown>>(raw.accounts);
  const names = new Set<string>();
  for (const [id, a] of Object.entries(src)) {
    if (!isRecord(a) || typeof a.name !== 'string' || typeof a.salt !== 'string' || typeof a.hash !== 'string') {
      notes.push(`skipped malformed account ${id}`);
      continue;
    }
    const nameLower = a.name.toLowerCase();
    if (names.has(nameLower)) {
      notes.push(`skipped duplicate account name ${a.name}`);
      continue;
    }
    names.add(nameLower);
    const tokens = Array.isArray(a.tokens) ? a.tokens.filter((t): t is string => typeof t === 'string').slice(-5) : [];
    let playerId = typeof a.playerId === 'string' ? a.playerId : null;
    if (playerId !== null && world && !hasOwn(world.players, playerId)) {
      notes.push(`account ${a.name} lost its player ${playerId}; a new one is created at next login`);
      playerId = null;
    }
    accounts[id] = {
      id,
      name: a.name,
      nameLower,
      salt: a.salt,
      hash: a.hash,
      tokens,
      playerId,
      createdAt: typeof a.createdAt === 'number' ? a.createdAt : Date.now(),
    };
  }
  return accounts;
}

// ----- Files -----------------------------------------------------------------------------------------

let tmpCounter = 0;

/**
 * Writes `data` to `file` atomically: a temporary file in the same directory is written and fsynced,
 * then renamed over the target (the temporary file is removed if anything fails).
 */
export async function writeFileAtomic(file: string, data: string): Promise<void> {
  const dir = path.dirname(file);
  await fsp.mkdir(dir, { recursive: true });
  const tmp = `${file}.tmp-${process.pid}-${++tmpCounter}`;
  try {
    const fh = await fsp.open(tmp, 'w', 0o600);
    try {
      await fh.writeFile(data, 'utf8');
      await fh.sync();
    } finally {
      await fh.close();
    }
    await fsp.rename(tmp, file);
  } catch (e) {
    await fsp.rm(tmp, { force: true }).catch(() => undefined);
    throw e;
  }
  await syncDir(dir);
}

/** Best effort: makes the rename itself durable (directories cannot be synced on every platform). */
async function syncDir(dir: string): Promise<void> {
  let fh: FileHandle | undefined;
  try {
    fh = await fsp.open(dir, 'r');
    await fh.sync();
  } catch {
    // Not supported here (e.g. Windows); the file content itself was synced before the rename.
  } finally {
    await fh?.close().catch(() => undefined);
  }
}

async function readJson(file: string): Promise<{ found: false } | { found: true; data: unknown }> {
  let text: string;
  try {
    text = await fsp.readFile(file, 'utf8');
  } catch (e) {
    if ((e as NodeJS.ErrnoException).code === 'ENOENT') return { found: false };
    throw e;
  }
  return { found: true, data: JSON.parse(text) };
}

/** Moves an unusable file out of the way so it is never overwritten. Returns the new name. */
async function moveAside(file: string, why: string): Promise<string> {
  const stamp = new Date().toISOString().replace(/[:.]/g, '-');
  const target = `${file}.${why}-${stamp}`;
  try {
    await fsp.rename(file, target);
  } catch (e) {
    // Refuse to start rather than overwrite a file that could not be preserved.
    throw new Error(`cannot move unusable ${path.basename(file)} aside: ${(e as Error).message}`);
  }
  return target;
}

/**
 * Loads world.json and accounts.json from `dataDir` (a missing directory or file is fine: world = null
 * means "generate a new world"). Unusable files are moved aside, never deleted.
 */
export async function loadState(dataDir: string): Promise<LoadedState> {
  const notes: string[] = [];
  const worldFile = path.join(dataDir, WORLD_FILE);
  const accountsFile = path.join(dataDir, ACCOUNTS_FILE);
  let world: WorldState | null = null;
  try {
    const r = await readJson(worldFile);
    if (r.found) world = normalizeWorld(r.data, notes);
  } catch (e) {
    const moved = await moveAside(worldFile, 'corrupt');
    notes.push(`world file unusable (${(e as Error).message}); moved to ${path.basename(moved)}`);
    world = null;
  }
  let accounts: Record<string, Account> = {};
  try {
    const r = await readJson(accountsFile);
    if (r.found) accounts = normalizeAccounts(r.data, world, notes);
  } catch (e) {
    const moved = await moveAside(accountsFile, 'corrupt');
    notes.push(`accounts file unusable (${(e as Error).message}); moved to ${path.basename(moved)}`);
    accounts = {};
  }
  if (!world) {
    // A fresh world: no account owns a player in it yet.
    for (const a of Object.values(accounts)) a.playerId = null;
  } else {
    // Players whose account vanished keep their state but can no longer log in; log it for operators.
    const owned = new Set(Object.values(accounts).map((a) => a.playerId).filter((p): p is string => p !== null));
    for (const p of Object.values(world.players)) {
      if (!owned.has(p.id)) notes.push(`player ${p.name} (${p.id}) has no account`);
    }
  }
  return { world, accounts, notes };
}

/**
 * Serializes and writes the world and the accounts when their content changed since the last write.
 * Concurrent calls are chained (never two writes of the same file at once).
 */
export class Saver {
  private lastWorld: string | null = null;
  private lastAccounts: string | null = null;
  private chain: Promise<unknown> = Promise.resolve();

  constructor(readonly dataDir: string) {}

  get worldFile(): string {
    return path.join(this.dataDir, WORLD_FILE);
  }

  get accountsFile(): string {
    return path.join(this.dataDir, ACCOUNTS_FILE);
  }

  /** Remember already-persisted content (after loading) so an unchanged world is not rewritten. */
  markSaved(world: WorldState | null, accounts: Record<string, Account> | null): void {
    if (world) this.lastWorld = JSON.stringify(world);
    if (accounts) this.lastAccounts = JSON.stringify(accountsFile(accounts));
  }

  /**
   * Snapshot now, write in the background. Resolves to true if anything was written. Rejects only if
   * a write failed (the caller logs it; the next save retries because the cache was not updated).
   */
  save(world: WorldState, accounts: Record<string, Account>, force = false): Promise<boolean> {
    const worldJson = JSON.stringify(world);
    const accountsJson = JSON.stringify(accountsFile(accounts));
    const writeWorld = force || worldJson !== this.lastWorld;
    const writeAccounts = force || accountsJson !== this.lastAccounts;
    if (!writeWorld && !writeAccounts) return this.chain.then(() => false, () => false);
    const run = async (): Promise<boolean> => {
      if (writeWorld) {
        await writeFileAtomic(this.worldFile, worldJson);
        this.lastWorld = worldJson;
      }
      if (writeAccounts) {
        await writeFileAtomic(this.accountsFile, accountsJson);
        this.lastAccounts = accountsJson;
      }
      return true;
    };
    const p = this.chain.then(run, run);
    this.chain = p.catch(() => undefined);
    return p;
  }

  /** Waits for every pending write. */
  async idle(): Promise<void> {
    await this.chain.catch(() => undefined);
  }
}

function accountsFile(accounts: Record<string, Account>): AccountsFile {
  return { version: ACCOUNTS_VERSION, accounts };
}
