// =============================================================================
// Server context assembly (agent: server-core). SPEC 4 "Module factories".
//
// createContext() builds the base fields first (config, world, accounts, rng, clock, markDirty,
// markPlayerDirty, newId), then the core services (explored store, account registry, sync engine, hub)
// and finally the modules: game, battles, social, market, leaderboard. Modules only reach other
// modules lazily inside their methods, so the creation order does not matter to them.
//
// `ctx.core` holds server-core internals (hub implementation, sync engine, ...). Other modules should
// only use the ServerContext interface.
// =============================================================================
import type { DecodedMap } from '../shared/types';
import { decodeMap } from '../shared/grid';
import { Rng } from '../shared/rng';
import type { Account, ServerConfig, ServerContext, WorldState } from './types';
import { AccountRegistry } from './auth';
import { ExploredStore } from './game/vision';
import { createHub, type HubImpl } from './session';
import { createSync, type SyncEngine } from './sync';
import { createGame } from './game';
import { createBattles } from './battles';
import { createSocial } from './social';
import { createMarket } from './market';
import { createLeaderboard } from './leaderboard';

export interface Logger {
  info(msg: string, ...rest: unknown[]): void;
  warn(msg: string, ...rest: unknown[]): void;
  error(msg: string, ...rest: unknown[]): void;
}

/** Console logger with timestamps; info lines are suppressed when `quiet` (e.g. under vitest). */
export function consoleLogger(quiet = false): Logger {
  const stamp = (): string => new Date().toISOString();
  return {
    info: (msg, ...rest) => {
      if (!quiet) console.log(`${stamp()} ${msg}`, ...rest);
    },
    warn: (msg, ...rest) => {
      if (!quiet) console.warn(`${stamp()} WARN ${msg}`, ...rest);
    },
    error: (msg, ...rest) => console.error(`${stamp()} ERROR ${msg}`, ...rest),
  };
}

export interface CoreServices {
  hub: HubImpl;
  sync: SyncEngine;
  explored: ExploredStore;
  accounts: AccountRegistry;
  /** Decoded (typed-array) form of the static map. */
  map: DecodedMap;
  log: Logger;
  /** Writes runtime caches back into the persisted state (rng state, explored bitsets). */
  beforeSave(): void;
}

export interface CoreContext extends ServerContext {
  core: CoreServices;
}

export interface ContextOptions {
  /** Clock override (tests). Defaults to Date.now. */
  now?: () => number;
  log?: Logger;
}

export function createContext(
  config: ServerConfig,
  world: WorldState,
  accounts: Record<string, Account>,
  opts: ContextOptions = {},
): CoreContext {
  const rng = new Rng(world.rngState);
  // Modules are attached below; until then the placeholders are never touched (factories are lazy).
  const ctx = {
    config,
    world,
    accounts,
    rng,
    now: opts.now ?? ((): number => Date.now()),
    markDirty(): void {
      ctx.core.sync.markDirty();
    },
    markPlayerDirty(playerId: string): void {
      ctx.core.sync.markPlayerDirty(playerId);
    },
    newId(prefix: string): string {
      const id = `${prefix}${world.nextId}`;
      world.nextId += 1;
      return id;
    },
  } as CoreContext;

  const explored = new ExploredStore(world);
  ctx.core = {
    hub: null as unknown as HubImpl,
    sync: null as unknown as SyncEngine,
    explored,
    accounts: new AccountRegistry(accounts, () => undefined),
    map: decodeMap(world.map),
    log: opts.log ?? consoleLogger(),
    beforeSave(): void {
      world.rngState = rng.state >>> 0;
      explored.writeBack();
    },
  };
  ctx.core.sync = createSync(ctx);
  ctx.core.hub = createHub(ctx);
  ctx.hub = ctx.core.hub;
  ctx.game = createGame(ctx);
  ctx.battles = createBattles(ctx);
  ctx.social = createSocial(ctx);
  ctx.market = createMarket(ctx);
  ctx.leaderboard = createLeaderboard(ctx);
  return ctx;
}
