// Client-side game state store (CONTRACT FILE).
// Applies server messages, keeps indexes, and emits change events. Views subscribe with store.on(...).
import type { ClientConfig, S2C } from '../shared/protocol';
import type {
  Alliance, BattleEvent, BattleState, BattleSummary, ChatMessage, DecodedMap, GameEvent, Hero,
  HeroPublic, LeaderboardEntry, MapStatic, PlayerPrivate, PlayerPublic, TimeInfo, TownObj, TradeOrder,
  WorldObject,
} from '../shared/types';
import { base64ToBitset, bitGet, bitSet, decodeMap, footprintTiles, inMapBounds } from '../shared/grid';

export type StoreEvent =
  | 'connection' // connected flag changed
  | 'auth'       // authOk / authError (payload: {ok, error?})
  | 'init'       // full state (re)initialized
  | 'sync'       // entities changed (payload: {upserts: string[], removes: string[], revealed: number})
  | 'you'        // own player record (resources) changed
  | 'time'       // day/time changed
  | 'heroPath'   // payload: {heroId, from, path}
  | 'battle'     // payload: {state, side, events}
  | 'battleOver' // payload: BattleSummary
  | 'chat'       // payload: ChatMessage[] (new messages)
  | 'event'      // payload: GameEvent
  | 'notice'     // payload: {text, kind}
  | 'error'      // payload: string
  | 'leaderboard'
  | 'orders'
  | 'alliances'
  | 'select';    // selected hero changed

type Listener = (payload: any) => void;

const TOKEN_KEY = 'aethra.token';

export function isFullHero(h: Hero | HeroPublic | undefined | null): h is Hero {
  return !!h && (h as Hero).skills !== undefined;
}

export class Store {
  connected = false;
  token: string | null = null;
  playerId: string | null = null;
  playerName: string | null = null;
  me: PlayerPrivate | null = null;
  config: ClientConfig | null = null;
  mapStatic: MapStatic | null = null;
  map: DecodedMap | null = null;
  explored: Uint8Array | null = null;
  exploredVersion = 0;
  objects = new Map<string, WorldObject>();
  heroes = new Map<string, Hero | HeroPublic>();
  players = new Map<string, PlayerPublic>();
  time: TimeInfo | null = null;
  /** serverNow ~= Date.now() + serverOffset */
  serverOffset = 0;
  battle: { state: BattleState; side: 0 | 1 | null } | null = null;
  lastBattleSummary: BattleSummary | null = null;
  chat: ChatMessage[] = [];
  orders: TradeOrder[] = [];
  alliances: Alliance[] = [];
  leaderboard: LeaderboardEntry[] = [];
  eventLog: GameEvent[] = [];
  selectedHeroId: string | null = null;
  /** tile index -> object id (visit tiles AND footprint tiles) */
  objectByTile = new Map<number, string>();
  /** tile index -> object id (visit tiles only) */
  visitByTile = new Map<number, string>();
  /** tile index -> hero id */
  heroByTile = new Map<number, string>();
  /** Increments on every sync; renderers can use it to invalidate caches. */
  syncVersion = 0;

  private listeners = new Map<StoreEvent, Set<Listener>>();

  constructor() {
    try {
      this.token = localStorage.getItem(TOKEN_KEY);
    } catch {
      this.token = null;
    }
  }

  on(ev: StoreEvent, fn: Listener): () => void {
    let set = this.listeners.get(ev);
    if (!set) this.listeners.set(ev, (set = new Set()));
    set.add(fn);
    return () => set!.delete(fn);
  }

  emit(ev: StoreEvent, payload?: unknown): void {
    const set = this.listeners.get(ev);
    if (!set) return;
    for (const fn of [...set]) {
      try {
        fn(payload);
      } catch (e) {
        console.error(`[store] listener for ${ev} failed`, e);
      }
    }
  }

  setToken(token: string | null): void {
    this.token = token;
    try {
      if (token) localStorage.setItem(TOKEN_KEY, token);
      else localStorage.removeItem(TOKEN_KEY);
    } catch {
      /* ignore */
    }
  }

  setConnected(c: boolean): void {
    if (this.connected === c) return;
    this.connected = c;
    this.emit('connection', c);
  }

  /** Apply one server message. */
  apply(msg: S2C): void {
    switch (msg.t) {
      case 'authOk':
        this.setToken(msg.token);
        this.playerId = msg.playerId;
        this.playerName = msg.name;
        this.emit('auth', { ok: true });
        break;
      case 'authError':
        this.setToken(null);
        this.emit('auth', { ok: false, error: msg.error });
        break;
      case 'init': {
        this.me = msg.you;
        this.playerId = msg.you.id;
        this.config = msg.config;
        this.mapStatic = msg.map;
        this.map = decodeMap(msg.map);
        this.explored = base64ToBitset(msg.explored, msg.map.width * msg.map.height);
        this.exploredVersion++;
        this.setTime(msg.time);
        this.objects.clear();
        this.heroes.clear();
        this.players.clear();
        this.battle = null;
        this.rebuildIndexes();
        this.emit('init');
        break;
      }
      case 'sync': {
        const up: string[] = [];
        for (const e of msg.upserts) {
          up.push(e.key);
          if (e.type === 'obj') this.objects.set(e.data.id, e.data);
          else if (e.type === 'hero') this.heroes.set(e.data.id, e.data);
          else if (e.type === 'player') this.players.set(e.data.id, e.data);
        }
        for (const key of msg.removes) {
          const id = key.slice(2);
          if (key.startsWith('o:')) this.objects.delete(id);
          else if (key.startsWith('h:')) this.heroes.delete(id);
          else if (key.startsWith('p:')) this.players.delete(id);
        }
        let revealed = 0;
        if (this.map && msg.exploredFull) {
          this.explored = base64ToBitset(msg.exploredFull, this.map.width * this.map.height);
          revealed = -1;
          this.exploredVersion++;
        }
        if (this.explored && msg.revealed && msg.revealed.length) {
          for (const i of msg.revealed) bitSet(this.explored, i);
          revealed = msg.revealed.length;
          this.exploredVersion++;
        }
        if (this.selectedHeroId && !this.heroes.has(this.selectedHeroId)) this.selectedHeroId = null;
        if (!this.selectedHeroId) {
          const first = this.myHeroes()[0];
          if (first) {
            this.selectedHeroId = first.id;
            this.emit('select', first.id);
          }
        }
        this.syncVersion++;
        this.rebuildIndexes();
        this.emit('sync', { upserts: up, removes: msg.removes, revealed });
        break;
      }
      case 'you':
        this.me = msg.you;
        this.emit('you', msg.you);
        break;
      case 'time':
        this.setTime(msg.time);
        break;
      case 'heroPath':
        this.emit('heroPath', { heroId: msg.heroId, from: msg.from, path: msg.path });
        break;
      case 'battle':
        this.battle = { state: msg.battle, side: msg.side };
        this.emit('battle', { state: msg.battle, side: msg.side, events: msg.events as BattleEvent[] });
        break;
      case 'battleOver':
        this.lastBattleSummary = msg.summary;
        if (this.battle && this.battle.state.id === msg.summary.battleId) this.battle = null;
        this.emit('battleOver', msg.summary);
        break;
      case 'chat':
        this.chat.push(...msg.messages);
        if (this.chat.length > 300) this.chat.splice(0, this.chat.length - 300);
        this.emit('chat', msg.messages);
        break;
      case 'event':
        this.eventLog.push(msg.event);
        if (this.eventLog.length > 100) this.eventLog.shift();
        this.emit('event', msg.event);
        break;
      case 'notice':
        this.emit('notice', { text: msg.text, kind: msg.kind });
        break;
      case 'error':
        this.emit('error', msg.error);
        break;
      case 'leaderboard':
        this.leaderboard = msg.entries;
        this.emit('leaderboard', msg.entries);
        break;
      case 'orders':
        this.orders = msg.orders;
        this.emit('orders', msg.orders);
        break;
      case 'alliances':
        this.alliances = msg.alliances;
        this.emit('alliances', msg.alliances);
        break;
      case 'pong':
        this.serverOffset = msg.serverNow - (msg.ts + Date.now()) / 2;
        break;
    }
  }

  private setTime(t: TimeInfo): void {
    this.time = t;
    this.serverOffset = t.serverNow - Date.now();
    this.emit('time', t);
  }

  private rebuildIndexes(): void {
    this.objectByTile.clear();
    this.visitByTile.clear();
    this.heroByTile.clear();
    const w = this.map?.width ?? 0;
    for (const o of this.objects.values()) {
      this.objectByTile.set(o.y * w + o.x, o.id);
      this.visitByTile.set(o.y * w + o.x, o.id);
      for (const [fx, fy] of footprintTiles(o)) {
        if (this.map && inMapBounds(this.map, fx, fy)) this.objectByTile.set(fy * w + fx, o.id);
      }
    }
    for (const h of this.heroes.values()) this.heroByTile.set(h.y * w + h.x, h.id);
  }

  // ----- selection -----
  select(heroId: string | null): void {
    this.selectedHeroId = heroId;
    this.emit('select', heroId);
  }

  // ----- queries -----
  serverNow(): number {
    return Date.now() + this.serverOffset;
  }

  msToNextDay(): number {
    if (!this.time) return 0;
    return Math.max(0, this.time.dayStartedAt + this.time.dayLengthMs - this.serverNow());
  }

  isExplored(x: number, y: number): boolean {
    if (!this.map || !this.explored || !inMapBounds(this.map, x, y)) return false;
    return bitGet(this.explored, y * this.map.width + x);
  }

  hero(id: string | null | undefined): Hero | HeroPublic | undefined {
    return id ? this.heroes.get(id) : undefined;
  }

  object(id: string | null | undefined): WorldObject | undefined {
    return id ? this.objects.get(id) : undefined;
  }

  selectedHero(): Hero | null {
    const h = this.hero(this.selectedHeroId);
    return isFullHero(h) && h.owner === this.playerId ? h : null;
  }

  myHeroes(): Hero[] {
    const out: Hero[] = [];
    for (const h of this.heroes.values()) if (h.owner === this.playerId && isFullHero(h)) out.push(h);
    out.sort((a, b) => a.id.localeCompare(b.id));
    return out;
  }

  myTowns(): TownObj[] {
    const out: TownObj[] = [];
    for (const o of this.objects.values()) if (o.kind === 'town' && o.owner === this.playerId) out.push(o);
    out.sort((a, b) => a.id.localeCompare(b.id));
    return out;
  }

  /** Object whose visit tile OR footprint covers (x,y). */
  objectAt(x: number, y: number): WorldObject | undefined {
    if (!this.map) return undefined;
    return this.object(this.objectByTile.get(y * this.map.width + x));
  }

  /** Object whose visit tile is (x,y). */
  visitObjectAt(x: number, y: number): WorldObject | undefined {
    if (!this.map) return undefined;
    return this.object(this.visitByTile.get(y * this.map.width + x));
  }

  heroAt(x: number, y: number): Hero | HeroPublic | undefined {
    if (!this.map) return undefined;
    return this.hero(this.heroByTile.get(y * this.map.width + x));
  }

  /** The own town a hero is standing in (hero on the town's visit tile), if any. */
  townOfHero(heroId: string): TownObj | undefined {
    const h = this.hero(heroId);
    if (!h) return undefined;
    const o = this.visitObjectAt(h.x, h.y);
    return o && o.kind === 'town' ? o : undefined;
  }

  /** Hero standing in a town (on its visit tile), if any. */
  heroInTown(townId: string): Hero | HeroPublic | undefined {
    const t = this.object(townId);
    if (!t) return undefined;
    return this.heroAt(t.x, t.y);
  }

  player(id: string | null | undefined): PlayerPublic | undefined {
    if (!id) return undefined;
    if (id === this.playerId && this.me) return this.me;
    return this.players.get(id);
  }

  myAllianceId(): string | null {
    return this.me?.allianceId ?? null;
  }

  isAlly(playerId: string | null | undefined): boolean {
    if (!playerId) return false;
    if (playerId === this.playerId) return true;
    const mine = this.myAllianceId();
    return !!mine && this.players.get(playerId)?.allianceId === mine;
  }

  /** PLAYER_COLORS index for an owner (-1 neutral). */
  colorOf(playerId: string | null | undefined): number {
    const p = this.player(playerId);
    return p ? p.color : -1;
  }
}
