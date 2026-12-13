// Test fixtures for the server-social modules (chat + alliances, trading post, leaderboard): a hand-built
// ServerContext with a minimal world, a recording fake Hub, spies for markDirty / markPlayerDirty and a
// controllable clock. Nothing from server-core (context/session/main) is imported.
import { vi, type Mock } from 'vitest';
import type { S2C } from '../../shared/protocol';
import { START_RESOURCES } from '../../shared/constants';
import { START_TOWN_BUILDINGS } from '../../shared/data/buildings';
import { Rng } from '../../shared/rng';
import { emptyArmy, newHero } from '../../shared/rules';
import type {
  Alliance, Army, ArmyStack, FactionId, Hero, MineObj, ResourceId, Resources, TownObj,
} from '../../shared/types';
import type {
  BattleApi, GameApi, Hub, LeaderboardApi, MarketApi, PlayerState, ServerConfig, ServerContext, SocialApi, WorldState,
} from '../../server/types';
import { createSocial } from '../../server/social';
import { createMarket } from '../../server/market';
import { createLeaderboard } from '../../server/leaderboard';

export type S2COf<T extends S2C['t']> = Extract<S2C, { t: T }>;

/** JSON round trip: what a client would actually receive (also detaches recorded messages from live state). */
function wire<T>(value: T): T {
  return JSON.parse(JSON.stringify(value)) as T;
}

/** Records what every player received. Like the real hub, messages to offline players are dropped. */
export class FakeHub implements Hub {
  readonly online = new Set<string>();
  readonly inbox = new Map<string, S2C[]>();
  readonly broadcasts: S2C[] = [];
  readonly dropped: { playerId: string; msg: S2C }[] = [];

  sendTo(playerId: string, msg: S2C): void {
    const copy = wire(msg);
    if (!this.online.has(playerId)) {
      this.dropped.push({ playerId, msg: copy });
      return;
    }
    this.deliver(playerId, copy);
  }

  broadcast(msg: S2C): void {
    const copy = wire(msg);
    this.broadcasts.push(copy);
    for (const id of this.online) this.deliver(id, copy);
  }

  isOnline(playerId: string): boolean {
    return this.online.has(playerId);
  }

  onlinePlayerIds(): string[] {
    return [...this.online];
  }

  /** Every message `playerId` received, optionally only those of type `t`. */
  received(playerId: string): S2C[];
  received<T extends S2C['t']>(playerId: string, t: T): S2COf<T>[];
  received(playerId: string, t?: S2C['t']): S2C[] {
    const all = this.inbox.get(playerId) ?? [];
    return t === undefined ? [...all] : all.filter((m) => m.t === t);
  }

  last<T extends S2C['t']>(playerId: string, t: T): S2COf<T> | undefined {
    const list = this.received(playerId, t);
    return list[list.length - 1];
  }

  errors(playerId: string): string[] {
    return this.received(playerId, 'error').map((m) => m.error);
  }

  notices(playerId: string): { text: string; kind: string }[] {
    return this.received(playerId, 'notice').map((m) => ({ text: m.text, kind: m.kind }));
  }

  broadcastsOf<T extends S2C['t']>(t: T): S2COf<T>[] {
    return this.broadcasts.filter((m): m is S2COf<T> => m.t === t);
  }

  clear(): void {
    this.inbox.clear();
    this.broadcasts.length = 0;
    this.dropped.length = 0;
  }

  private deliver(playerId: string, msg: S2C): void {
    const box = this.inbox.get(playerId);
    if (box) box.push(msg);
    else this.inbox.set(playerId, [msg]);
  }
}

/** A module the social code must never touch: any use throws. */
function unavailable<T extends object>(name: string): T {
  return new Proxy({} as T, {
    get(_target, prop) {
      if (prop === 'then' || typeof prop === 'symbol') return undefined;
      return () => {
        throw new Error(`${name}.${String(prop)}() must not be used by the social modules`);
      };
    },
  });
}

export const START_TIME = 1_700_000_000_000;

export interface PlayerOptions {
  online?: boolean;
  resources?: Partial<Resources>;
  faction?: FactionId;
}

export interface TestBed {
  ctx: ServerContext;
  world: WorldState;
  hub: FakeHub;
  markDirty: Mock<() => void>;
  markPlayerDirty: Mock<(playerId: string) => void>;
  now(): number;
  setNow(ms: number): void;
  advance(ms: number): void;
  addPlayer(name: string, opts?: PlayerOptions): PlayerState;
  setOnline(player: PlayerState, online: boolean): void;
  /** Writes a consistent alliance straight into the world (members in join order, first = leader). */
  addAlliance(name: string, tag: string, members: PlayerState[], invites?: PlayerState[]): Alliance;
  addTown(owner: PlayerState | null, garrison?: Army): TownObj;
  addMine(owner: PlayerState | null, resource?: ResourceId): MineObj;
  addHero(owner: PlayerState, opts?: { level?: number; army?: Army }): Hero;
  /** Forgets recorded messages and spy calls (keeps the world). */
  reset(): void;
}

export function army(...stacks: (ArmyStack | null)[]): Army {
  const a = emptyArmy();
  stacks.forEach((s, i) => (a[i] = s));
  return a;
}

export function makeTestBed(): TestBed {
  let clock = START_TIME;
  let playerCount = 0;
  const hub = new FakeHub();
  const world: WorldState = {
    version: 1,
    seed: 1,
    createdAt: START_TIME,
    day: 1,
    dayStartedAt: START_TIME,
    rngState: 1,
    nextId: 1,
    map: { name: 'Test Vale', seed: 1, width: 8, height: 8, terrain: '0'.repeat(64), obstacles: '0'.repeat(64), roads: '0'.repeat(64) },
    objects: {},
    heroes: {},
    players: {},
    alliances: {},
    orders: {},
    battles: {},
    battleMeta: {},
    chat: [],
    nextChatId: 1,
  };
  const config: ServerConfig = {
    port: 0, dataDir: '/nonexistent', dayLengthMs: 180_000, mapSize: 64, seed: 1, maxHeroes: 4, heroCost: 2500,
    turnTimeMs: 45_000, pveIdleAutoMs: 600_000, saveIntervalMs: 30_000, dormantDays: 14, staticDir: null, dev: false,
  };
  const markDirty = vi.fn<() => void>();
  const markPlayerDirty = vi.fn<(playerId: string) => void>();
  const ctx: ServerContext = {
    config,
    world,
    accounts: {},
    game: unavailable<GameApi>('game'),
    battles: unavailable<BattleApi>('battles'),
    social: unavailable<SocialApi>('social'),
    market: unavailable<MarketApi>('market'),
    leaderboard: unavailable<LeaderboardApi>('leaderboard'),
    hub,
    rng: new Rng(42),
    now: () => clock,
    markDirty,
    markPlayerDirty,
    newId: (prefix: string) => `${prefix}${world.nextId++}`,
  };
  // Same order as server/context.ts: base fields first, then the modules.
  ctx.social = createSocial(ctx);
  ctx.market = createMarket(ctx);
  ctx.leaderboard = createLeaderboard(ctx);

  return {
    ctx,
    world,
    hub,
    markDirty,
    markPlayerDirty,
    now: () => clock,
    setNow(ms) {
      clock = ms;
    },
    advance(ms) {
      clock += ms;
    },
    addPlayer(name, opts = {}) {
      playerCount++;
      const player: PlayerState = {
        id: `p${playerCount}`,
        accountId: `acc${playerCount}`,
        name,
        faction: opts.faction ?? 'dominion',
        color: (playerCount - 1) % 12,
        allianceId: null,
        resources: { ...START_RESOURCES, ...opts.resources },
        explored: '',
        score: 0,
        createdAt: clock,
        lastSeen: clock,
        homeTownId: null,
        stats: { battlesWon: 0, battlesLost: 0, townsCaptured: 0, monstersSlain: 0 },
      };
      world.players[player.id] = player;
      if (opts.online !== false) hub.online.add(player.id);
      return player;
    },
    setOnline(player, online) {
      if (online) hub.online.add(player.id);
      else hub.online.delete(player.id);
    },
    addAlliance(name, tag, members, invites = []) {
      const alliance: Alliance = {
        id: `al${world.nextId++}`,
        name,
        tag,
        leader: members[0].id,
        members: members.map((m) => m.id),
        invites: invites.map((p) => p.id),
        createdAt: clock,
      };
      world.alliances[alliance.id] = alliance;
      for (const m of members) m.allianceId = alliance.id;
      return alliance;
    },
    addTown(owner, garrison = emptyArmy()) {
      const town: TownObj = {
        id: `o${world.nextId++}`, kind: 'town', x: 1, y: 1, name: 'Testford', faction: 'dominion',
        owner: owner ? owner.id : null, buildings: [...START_TOWN_BUILDINGS], builtToday: false, garrison,
        available: {}, guildSpells: [], tavernOffers: [], startSite: false,
      };
      world.objects[town.id] = town;
      return town;
    },
    addMine(owner, resource = 'ore') {
      const mine: MineObj = { id: `o${world.nextId++}`, kind: 'mine', x: 5, y: 5, resource, owner: owner ? owner.id : null };
      world.objects[mine.id] = mine;
      return mine;
    },
    addHero(owner, opts = {}) {
      const id = `h${world.nextId++}`;
      const hero = newHero({ id, owner: owner.id, name: `Hero ${id}`, heroClass: 'knight_captain', portrait: 1, x: 2, y: 2, army: opts.army });
      hero.level = opts.level ?? 1;
      world.heroes[id] = hero;
      return hero;
    },
    reset() {
      hub.clear();
      markDirty.mockClear();
      markPlayerDirty.mockClear();
    },
  };
}
