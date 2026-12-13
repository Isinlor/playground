// Server-only types and module interfaces (CONTRACT FILE).
import type { C2S, S2C } from '../shared/protocol';
import type {
  Alliance, BattleKind, BattleOutcome, BattleState, ChatMessage, FactionId, GameEvent, Hero,
  LeaderboardEntry, MapStatic, Resources, TradeOrder, WorldObject,
} from '../shared/types';
import type { Rng } from '../shared/rng';

export interface ServerConfig {
  port: number;            // env PORT (default 8080)
  dataDir: string;         // env DATA_DIR (default ./data)
  dayLengthMs: number;     // env DAY_MS (default DEFAULT_DAY_LENGTH_MS)
  mapSize: number;         // env MAP_SIZE (default 96) — width = height
  seed: number;            // env SEED (default random) — only used when creating a new world
  maxHeroes: number;       // env MAX_HEROES (default MAX_HEROES)
  heroCost: number;
  turnTimeMs: number;      // env TURN_MS (default PVP_TURN_MS)
  pveIdleAutoMs: number;
  saveIntervalMs: number;  // default 30000
  dormantDays: number;     // env DORMANT_DAYS (default 14): a full world retires realms away this long; 0 = never
  staticDir: string | null; // directory with the built client (dist/client) or null in dev
  dev: boolean;            // env DEV=1
}

/** Persisted per-player state. */
export interface PlayerState {
  id: string;
  accountId: string;
  name: string;
  faction: FactionId;
  color: number;
  allianceId: string | null;
  resources: Resources;
  /** base64 bitset of explored tiles (bit i = tile i). The runtime may cache a Uint8Array. */
  explored: string;
  score: number;
  createdAt: number;
  lastSeen: number;
  /** Town the player started in (used for respawns while still owned). */
  homeTownId: string | null;
  stats: { battlesWon: number; battlesLost: number; townsCaptured: number; monstersSlain: number };
}

export interface Account {
  id: string;
  name: string;
  nameLower: string;
  salt: string; // hex
  hash: string; // hex scrypt(password, salt)
  tokens: string[]; // active session tokens (max 5, newest last)
  playerId: string | null;
  createdAt: number;
}

export type BattleDefender =
  | { type: 'monster'; objId: string }
  | { type: 'hero'; heroId: string; playerId: string }
  | { type: 'garrison'; townId: string; playerId: string | null };

/** Server-side bookkeeping for an ongoing battle. */
export interface BattleMeta {
  battleId: string;
  kind: BattleKind;
  attackerHeroId: string;
  attackerPlayerId: string;
  defender: BattleDefender;
  /** Map tile where the battle happens (the attacker's tile). */
  x: number;
  y: number;
  startedAt: number;
  lastActionAt: number;
}

/** Everything persisted in data/world.json. */
export interface WorldState {
  version: 1;
  seed: number;
  createdAt: number;
  day: number;
  dayStartedAt: number;
  rngState: number;
  nextId: number;
  map: MapStatic;
  objects: Record<string, WorldObject>;
  heroes: Record<string, Hero>;
  players: Record<string, PlayerState>;
  alliances: Record<string, Alliance>;
  orders: Record<string, TradeOrder>;
  battles: Record<string, BattleState>;
  battleMeta: Record<string, BattleMeta>;
  chat: ChatMessage[];
  nextChatId: number;
}

/** Connection registry (implemented by server/session.ts). */
export interface Hub {
  sendTo(playerId: string, msg: S2C): void;
  broadcast(msg: S2C): void;
  isOnline(playerId: string): boolean;
  onlinePlayerIds(): string[];
}

export interface StartBattleParams {
  attackerHeroId: string;
  defender: BattleDefender;
}

/** Adventure-map / town / hero logic (server/game.ts). */
export interface GameApi {
  /** Handle an authenticated adventure/town/hero intent. Invalid requests -> hub.sendTo(playerId, {t:'error'}). */
  handle(playerId: string, msg: C2S): void;
  /** Called ~4x per second: day rollover (income, movement, growth on week start), etc. */
  tick(now: number): void;
  /** Create the player for a new account: claim a free start site. Returns null + reason if the world is full. */
  createPlayer(accountId: string, name: string, faction: FactionId): { player: PlayerState } | { error: string };
  /** Abandon everything and start again at a free start site (only when the player owns no towns). */
  restartPlayer(playerId: string, faction: FactionId): string | null; // error or null
  /** Send init + current state to a freshly authenticated connection. */
  sendInitialState(playerId: string): void;
  // ---- helpers used by the battle manager ----
  grantXp(heroId: string, xp: number): void; // handles level-ups (queues LevelUpChoice, emits event)
  /** Defeated hero: army emptied, moved to the owner's nearest owned town (or a free safe tile), inBattle cleared.
   *  keepArmy = true is the retreat variant (same move, movement 0, army kept). */
  respawnDefeatedHero(heroId: string, keepArmy?: boolean): void;
  /** Transfer town ownership (garrison must already be resolved). heroId = capturing hero (moves into the town). */
  captureTown(townId: string, playerId: string, heroId: string | null): void;
  removeObject(objId: string): void;
  emitEvent(playerId: string, event: GameEvent): void;
  /** Announce to everyone (chat 'system' line + world event). */
  announce(text: string): void;
  /** Run the interaction of the object whose visit tile the hero stands on (no-op if none), e.g. after the
   *  hero won a fight against the guard of that tile. */
  interact(heroId: string): void;
}

/** Battle lifecycle (server/battles.ts). */
export interface BattleApi {
  /** Start a battle; returns battle id, or null if it cannot start (e.g. target already in battle). */
  start(p: StartBattleParams): string | null;
  handle(playerId: string, msg: Extract<C2S, { t: 'battleAction' }>): void;
  tick(now: number): void;
  /** Re-send the ongoing battle (if any) to a (re)connected player. */
  sendStateTo(playerId: string): void;
  /** Battle id a player currently participates in, if any. */
  battleOf(playerId: string): string | null;
}

/** Applies a finished battle's results to the world (server/battleResults.ts, used by BattleApi). */
export type ApplyOutcomeFn = (ctx: ServerContext, meta: BattleMeta, state: BattleState, outcome: BattleOutcome) => void;

/** Chat + alliances (server/social.ts). */
export interface SocialApi {
  handle(playerId: string, msg: C2S): void; // chat, allianceCreate, allianceInvite, allianceJoin, allianceLeave
  sendInitial(playerId: string): void; // recent chat history + alliances list
  systemMessage(text: string): void;
  /** Called when a player connects/disconnects (presence announcements are optional). */
  onPresence(playerId: string, online: boolean): void;
}

/** Player-to-player trading post (server/market.ts). */
export interface MarketApi {
  handle(playerId: string, msg: C2S): void; // orderPost, orderAccept, orderCancel
  sendInitial(playerId: string): void;
  tick(now: number): void; // expire old orders (refund)
}

/** Leaderboard (server/leaderboard.ts). */
export interface LeaderboardApi {
  compute(): LeaderboardEntry[];
  sendTo(playerId: string): void;
  tick(now: number): void; // recompute + broadcast every 30s, update PlayerState.score
}

export interface ServerContext {
  config: ServerConfig;
  world: WorldState;
  accounts: Record<string, Account>; // by account id
  game: GameApi;
  battles: BattleApi;
  social: SocialApi;
  market: MarketApi;
  leaderboard: LeaderboardApi;
  hub: Hub;
  rng: Rng; // world RNG; its state is written back to world.rngState on save
  now(): number;
  /** Request a view-sync flush (batched, ~10 Hz max). Call after ANY world mutation. */
  markDirty(): void;
  /** Push the private player record (resources) to that player soon. */
  markPlayerDirty(playerId: string): void;
  newId(prefix: string): string; // e.g. newId('h') -> 'h123'
}
