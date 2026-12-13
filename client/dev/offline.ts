// =============================================================================
// Offline development harness (agent: client-harness).
//
// createOfflineGame(store) returns an OfflineNet: a drop-in replacement for client/net.ts's Net that
// talks to an in-browser simulation of the game server instead of a WebSocket. The simulation reuses
// the shared rules (worldgen, pathfinding, visibility, rules, battle engine + AI), so every client view
// can be developed and tested without the real server. It is deliberately simplified: one human player
// ('p1'), three bot rivals, no persistence, no newcomer protection, no rate limits.
// See docs/dev-harness.md for usage, query parameters and limitations.
//
// Messages are JSON-cloned in both directions (like a real socket), so the store never shares objects
// with the simulation, and they are delivered asynchronously after `latencyMs`.
// =============================================================================
import { ALLIANCE_TAG_RE, MAX_CHAT_LEN, PROTOCOL_VERSION } from '../../shared/protocol';
import type { ArmyRef, C2S, ClientConfig, S2C, SyncEntity } from '../../shared/protocol';
import { ARMY_SLOTS, ARTIFACT_SLOTS, FACTION_IDS, TERRAIN_IDS } from '../../shared/types';
import type {
  Alliance, Army, ArmyStack, ArtifactSlot, BattleAction, BattleEvent, BattleKind, BattleState, BattleSummary,
  BuildingId, ChatMessage, CreatureId, DecodedMap, FactionId, GameEvent, Hero, HeroClassId, HeroPublic,
  LeaderboardEntry, MapStatic, MonsterObj, PlayerPrivate, PlayerPublic, PrimaryStat, ResourceCost, ResourceId,
  Resources, SkillId, SpellId, TimeInfo, TownObj, TradeOrder, WorldObject,
} from '../../shared/types';
import {
  BACKPACK_MAX, CHAT_HISTORY, FORT_DEFENSE_BONUS, HERO_COST, LEADERBOARD_SIZE, MAX_HEROES, MAX_OPEN_ORDERS, MAX_SKILLS,
  MINE_INCOME, MINE_NAMES, PVP_TURN_MS, RESOURCE_NAMES, RESOURCE_VALUE, START_RESOURCES,
} from '../../shared/constants';
import { bitsetToBase64, chebyshev, decodeMap, inMapBounds, newBitset } from '../../shared/grid';
import { Rng, hashSeed } from '../../shared/rng';
import { generateWorld } from '../../shared/worldgen';
import {
  addResources, addToArmy, applyBuilding, applyLevelUpChoice, applyWeeklyGrowth, armyIsEmpty, armyTotal,
  availableGuildSpells, canBuild, canLearnSpell, cloneArmy, dailyIncome, dayOfWeek, dwellingBuilding, emptyArmy,
  growDwelling, growMonster, hasResources, heroManaRegen, heroMaxMana, heroMaxMovement, heroToBattleHero, hireArmy,
  isBuildingId, isCreatureId, isResourceId, isSpellId, newHero, normalizeArmy, npcTradeAmount, pickHeroName,
  prepareStartTown, processLevelUps, recruitCost, rollTavernOffers, splitMonsterStacks, startingArmy, stepCost,
  subtractResources, townLevel, weekOfDay, computeScore,
} from '../../shared/rules';
import { buildNavGrid, compareObjectIds, findPath, guardsOf, nearestFreeTile, type NavGrid, type Point } from '../../shared/pathfinding';
import { computeVisible, isObjectExplored, isTileVisible, markExplored, revealDisc, visionSources } from '../../shared/visibility';
import { activeUnit, applyAction, battleOutcome, createBattle, validateAction, type SideInit } from '../../shared/battle/engine';
import { chooseAIAction } from '../../shared/battle/ai';
import { ARTIFACTS, ARTIFACT_LIST } from '../../shared/data/artifacts';
import { armyValue, creatureValue, getCreature } from '../../shared/data/creatures';
import { FACTIONS, HERO_CLASSES } from '../../shared/data/factions';
import { BUILDINGS, BUILDING_ORDER, buildingName } from '../../shared/data/buildings';
import { FARSIGHT_RADIUS, SPELLS, SPELL_LIST, WAYGATE_MOVE_COST } from '../../shared/data/spells';
import { skillValue } from '../../shared/data/skills';
import { Net } from '../net';
import type { Store } from '../store';

// ----- Options ----------------------------------------------------------------------------------

export interface OfflineOptions {
  /** World seed (?seed=, default 1234). */
  seed?: number;
  /** Your faction (?faction=, default 'dominion'). */
  faction?: FactionId;
  /** Real-time length of one game day in ms (?day=, default 60 000). */
  dayLengthMs?: number;
  /** Map width = height, 64..192 (?size=, default 64). */
  size?: number;
  /** Start in an alliance with the rival 'Thornic' (?ally=1). */
  ally?: boolean;
  /** Simulated network latency in ms (?lag=, default 20). */
  latencyMs?: number;
  /** The rival scout near your start wanders around every few seconds (?wander=1). */
  wander?: boolean;
  /** Start with plenty of every resource (?rich=1). */
  rich?: boolean;
  /** Reveal the whole map (?explore=1). */
  explore?: boolean;
  /** Extra starting xp for your first hero, producing pending level-ups (?xp=5000). */
  xp?: number;
  /** Extra buildings in your home town, or 'all' (?build=market,guild1 or ?build=all). */
  build?: string[] | 'all';
  /** Do not log in automatically: the login screen is shown and any credentials are accepted (?login=1). */
  login?: boolean;
  /** Your first hero leads all seven creature tiers of your faction (?army=full). */
  army?: 'full' | 'default';
  /** Your first hero knows every spell (with Wisdom) and has plenty of mana (?spells=all). */
  spells?: 'all' | 'default';
  /** Your first hero wears an artifact in every slot and carries a few more (?artifacts=1). */
  artifacts?: boolean;
  /** Turn timer for your battle turns in ms; on timeout the AI plays the unit (?turn=20000). 0 = none. */
  turnMs?: number;
}

/** Reads OfflineOptions from a query string (see docs/dev-harness.md). */
export function offlineOptionsFromUrl(search: string): OfflineOptions {
  const q = new URLSearchParams(search);
  const num = (k: string): number | undefined => {
    const v = q.get(k);
    if (v === null || v.trim() === '') return undefined;
    const n = Number(v);
    return Number.isFinite(n) ? n : undefined;
  };
  const flag = (k: string): boolean | undefined => {
    const v = q.get(k);
    if (v === null) return undefined;
    return v !== '0' && v !== 'false' && v !== 'no';
  };
  const f = q.get('faction');
  const build = q.get('build');
  return {
    seed: num('seed'),
    faction: f && (FACTION_IDS as readonly string[]).includes(f) ? (f as FactionId) : undefined,
    dayLengthMs: num('day'),
    size: num('size'),
    ally: flag('ally'),
    latencyMs: num('lag'),
    wander: flag('wander'),
    rich: flag('rich'),
    explore: flag('explore'),
    xp: num('xp'),
    build: build ? (build === 'all' ? 'all' : build.split(',').map((s) => s.trim()).filter(Boolean)) : undefined,
    login: flag('login'),
    army: q.get('army') === 'full' ? 'full' : undefined,
    spells: q.get('spells') === 'all' ? 'all' : undefined,
    artifacts: flag('artifacts'),
    turnMs: num('turn'),
  };
}

interface ResolvedOptions {
  seed: number;
  faction: FactionId;
  dayLengthMs: number;
  size: number;
  ally: boolean;
  wander: boolean;
  rich: boolean;
  explore: boolean;
  xp: number;
  build: string[] | 'all';
  army: 'full' | 'default';
  spells: 'all' | 'default';
  artifacts: boolean;
  turnMs: number;
}

// ----- Internal state types -----------------------------------------------------------------------

/** The human player's id. */
export const OFFLINE_PLAYER_ID = 'p1';
const ME = OFFLINE_PLAYER_ID;
const OFFLINE_TOKEN = 'offline-dev-token';

interface SimPlayer extends PlayerPrivate {
  homeTownId: string | null;
}

type Defender =
  | { type: 'monster'; objId: string }
  | { type: 'hero'; heroId: string }
  | { type: 'garrison'; townId: string };

interface SimBattle {
  state: BattleState;
  /** Pending turn-timer timeout (?turn=ms). */
  timer: ReturnType<typeof setTimeout> | null;
  attackerHeroId: string;
  defender: Defender;
  /** The hero stepped onto a guarded tile: after beating the guard, run that tile's interaction. */
  visitAfter: boolean;
  /** Map tile of the battle (the attacker's tile). */
  x: number;
  y: number;
}

const STAT_NAMES: Record<PrimaryStat, string> = { attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge' };

/** Original chat lines for the bot rivals. `{name}` is replaced with the player's name. */
const BOT_LINES: Record<'global' | 'alliance' | 'whisper', string[]> = {
  global: [
    'Well met, {name}. The roads grow dangerous this week.',
    'Bold words! My scouts will be watching your borders.',
    'If you need ore, the trading post has fair prices. Mostly.',
    'I saw a great winged shadow over the eastern peaks. Beware.',
    'Peace for now, but my banners grow restless.',
    'Has anyone found a shrine of Starfall yet?',
    'Gold flows like rivers for those who hold the mines.',
  ],
  alliance: [
    'Agreed. Let us hold the passes together.',
    'I will send a hero to cover your flank.',
    'Strength in numbers, friend.',
    'My treasury can spare some wood if you need it.',
  ],
  whisper: [
    'A private word? Speak plainly, I have troops to drill.',
    'I will consider it. Send gold and I will consider it faster.',
    'Our scouts met near your walls. No harm meant... yet.',
    'Keep this between us, {name}.',
  ],
};

// ----- Small helpers ------------------------------------------------------------------------------

/** Omit that distributes over a union (keeps each WorldObject variant's own fields). */
type DistributiveOmit<T, K extends PropertyKey> = T extends unknown ? Omit<T, K> : never;

function isInt(v: unknown, lo: number, hi: number): v is number {
  return typeof v === 'number' && Number.isInteger(v) && v >= lo && v <= hi;
}

function dist2(a: { x: number; y: number }, b: { x: number; y: number }): number {
  return (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y);
}

/** Status check that is not narrowed away by earlier checks (applyAction mutates the state). */
function isFinished(s: BattleState): boolean {
  return s.status === 'finished';
}

function clampNum(v: number, lo: number, hi: number): number {
  return Math.min(hi, Math.max(lo, v));
}

function heroPublic(h: Hero): HeroPublic {
  return {
    id: h.id, owner: h.owner, name: h.name, faction: h.faction, heroClass: h.heroClass, portrait: h.portrait,
    x: h.x, y: h.y, level: h.level, army: h.army, inBattle: h.inBattle, facing: h.facing,
  };
}

function playerPublic(p: SimPlayer): PlayerPublic {
  return { id: p.id, name: p.name, faction: p.faction, color: p.color, allianceId: p.allianceId, online: p.online, score: p.score };
}

function playerPrivate(p: SimPlayer): PlayerPrivate {
  return { ...playerPublic(p), resources: { ...p.resources } };
}

/** Non-zero entries of a resource record. */
function nonZero(res: ResourceCost): ResourceCost {
  const out: ResourceCost = {};
  for (const [k, v] of Object.entries(res) as [ResourceId, number][]) if (v) out[k] = v;
  return out;
}

function costText(res: ResourceCost): string {
  const parts = (Object.entries(nonZero(res)) as [ResourceId, number][]).map(([r, n]) => `${n} ${RESOURCE_NAMES[r]}`);
  return parts.length ? parts.join(', ') : 'nothing';
}

// =============================================================================
// The simulated server
// =============================================================================

export class OfflineServer {
  readonly opts: ResolvedOptions;
  /** World randomness (deterministic for a seed and a sequence of actions). */
  readonly rng: Rng;
  /** Flavor randomness (chat lines, wandering) kept apart so it never changes world outcomes. */
  private readonly flavor: Rng;
  readonly map: MapStatic;
  readonly dmap: DecodedMap;
  readonly objects = new Map<string, WorldObject>();
  readonly heroes = new Map<string, Hero>();
  readonly players = new Map<string, SimPlayer>();
  readonly alliances = new Map<string, Alliance>();
  readonly orders = new Map<string, TradeOrder>();
  readonly chat: ChatMessage[] = [];
  day = 1;
  dayStartedAt: number;
  /** Explored bitset of the human player. */
  explored: Uint8Array;
  battle: SimBattle | null = null;
  /** Id of the rival hero placed near the player's start. */
  scoutId = '';

  private counters = new Map<string, number>();
  private nextObjNum: number;
  private chatId = 1;
  private scoutHome: Point = { x: 0, y: 0 };
  private lastSent = new Map<string, string>();
  private lastYou = '';
  private pendingReveal: number[] = [];
  private dirty = false;
  private taskDepth = 0;
  private out: ((msg: S2C) => void) | null = null;
  private timeouts = new Set<ReturnType<typeof setTimeout>>();
  private intervals: ReturnType<typeof setInterval>[] = [];
  /** Called after every complete initial state (auth/init/sync/...). */
  onInitialState: (() => void) | null = null;

  constructor(opts: ResolvedOptions) {
    this.opts = opts;
    this.rng = new Rng(hashSeed('offline-world', opts.seed));
    this.flavor = new Rng(hashSeed('offline-flavor', opts.seed));
    const gen = generateWorld({ seed: opts.seed, size: opts.size });
    this.map = gen.map;
    this.dmap = decodeMap(gen.map);
    for (const o of gen.objects) this.objects.set(o.id, o);
    this.nextObjNum = gen.objects.length + 1;
    this.dayStartedAt = Date.now();
    this.explored = newBitset(this.map.width * this.map.height);
    this.setupPlayers(gen.startTownIds);
    this.setupSocial();
    markExplored(this.explored, this.visibleTiles());
    if (opts.explore) this.explored.fill(0xff);
  }

  // ----- World setup ------------------------------------------------------------------------------

  private setupPlayers(startTownIds: string[]): void {
    const towns = startTownIds
      .map((id) => this.objects.get(id))
      .filter((o): o is TownObj => !!o && o.kind === 'town');
    if (towns.length < 4) throw new Error(`offline: the world has only ${towns.length} start sites`);
    const home = towns[0];
    // Rivals: the two start sites closest to ours, plus the farthest one for an offline player.
    const others = towns.slice(1).sort((a, b) => dist2(a, home) - dist2(b, home) || compareObjectIds(a.id, b.id));
    const rivals = FACTION_IDS.filter((f) => f !== this.opts.faction);
    const me = this.addPlayer(ME, 'You', this.opts.faction, 0, home);
    const p2 = this.addPlayer('p2', 'Ravenna', rivals[0], 1, others[0]);
    this.addPlayer('p3', 'Thornic', rivals[1], 2, others[1]);
    const p4 = this.addPlayer('p4', 'Maelis', this.opts.faction, 3, others[others.length - 1]);
    p4.online = false;

    // A second hero for the player, right next to the first one (so exchanges work immediately).
    const first = this.heroesOf(ME)[0];
    const otherClass = FACTIONS[me.faction].heroClasses.find((c) => c !== first.heroClass) ?? first.heroClass;
    const spot = nearestFreeTile(this.nav(null, 0), home.x, home.y, 3) ?? { x: home.x, y: home.y + 1 };
    this.createHero(ME, otherClass, spot.x, spot.y, hireArmy(me.faction, this.rng));

    // A rival scout within ~6 tiles of the player's start so foreign heroes are visible (and attackable).
    const scoutSpot = this.findScoutSpot(home);
    const scout = this.createHero('p2', this.rng.pick(FACTIONS[p2.faction].heroClasses), scoutSpot.x, scoutSpot.y, hireArmy(p2.faction, this.rng));
    scout.facing = scoutSpot.x > home.x ? -1 : 1;
    this.scoutId = scout.id;
    this.scoutHome = { ...scoutSpot };

    if (this.opts.rich) me.resources = { gold: 99_999, wood: 999, ore: 999, aether: 999, moonstone: 999 };
    this.applyHeroOptions(first);
    if (this.opts.xp > 0) {
      first.xp += Math.floor(this.opts.xp);
      processLevelUps(first, this.rng);
    }
    const extra = this.opts.build === 'all' ? BUILDING_ORDER : this.opts.build;
    for (const b of extra) if (isBuildingId(b)) applyBuilding(home, b);
    home.builtToday = false;
  }

  /** ?army=full, ?spells=all, ?artifacts=1 for the player's first hero. */
  private applyHeroOptions(hero: Hero): void {
    if (this.opts.army === 'full') {
      const army = emptyArmy();
      FACTIONS[hero.faction].creatures.forEach((c, i) => (army[i] = { creature: c, count: Math.max(1, getCreature(c).growth * 2) }));
      hero.army = army;
      hero.movement = heroMaxMovement(hero);
    }
    if (this.opts.spells === 'all') {
      hero.spells = SPELL_LIST.map((sp) => sp.id);
      if (!hero.skills.some((sk) => sk.id === 'wisdom')) {
        if (hero.skills.length >= MAX_SKILLS) hero.skills.pop();
        hero.skills.push({ id: 'wisdom', level: 1 });
      }
      hero.knowledge = Math.max(hero.knowledge, 8);
      hero.mana = heroMaxMana(hero);
    }
    if (this.opts.artifacts) {
      const bySlot = new Map<ArtifactSlot, string>();
      for (const a of ARTIFACT_LIST) if (a.rarity === 'major' && !bySlot.has(a.slot)) bySlot.set(a.slot, a.id);
      for (const [slot, id] of bySlot) hero.artifacts[slot] = id;
      hero.backpack = ARTIFACT_LIST.filter((a) => a.rarity !== 'major').slice(0, 4).map((a) => a.id);
      hero.mana = Math.max(hero.mana, heroMaxMana(hero));
    }
  }

  private addPlayer(id: string, name: string, faction: FactionId, color: number, town: TownObj): SimPlayer {
    const p: SimPlayer = {
      id, name, faction, color, allianceId: null, online: true, score: 0, resources: { ...START_RESOURCES }, homeTownId: town.id,
    };
    this.players.set(id, p);
    prepareStartTown(town, faction, id, this.rng, this.usedHeroNames());
    this.createHero(id, this.rng.pick(FACTIONS[faction].heroClasses), town.x, town.y, startingArmy(faction, this.rng));
    return p;
  }

  private createHero(owner: string, heroClass: HeroClassId, x: number, y: number, army: Army): Hero {
    const faction = HERO_CLASSES[heroClass].faction;
    const hero = newHero({
      id: this.newId('h'), owner, name: pickHeroName(faction, this.usedHeroNames(), this.rng), heroClass,
      portrait: this.rng.int(1, 999_999), x, y, army,
    });
    this.heroes.set(hero.id, hero);
    return hero;
  }

  /** A free, reachable, unguarded tile 3.5..5.5 tiles from the town gate (in front of it if possible). */
  private findScoutSpot(town: TownObj): Point {
    const nav = this.nav(null, 0);
    const w = this.dmap.width;
    let best: Point | null = null;
    let bestScore = Infinity;
    for (let dy = -6; dy <= 6; dy++) {
      for (let dx = -6; dx <= 6; dx++) {
        const d2 = dx * dx + dy * dy;
        if (d2 < 12 || d2 > 30) continue;
        const x = town.x + dx;
        const y = town.y + dy;
        if (!inMapBounds(this.dmap, x, y)) continue;
        const i = y * w + x;
        if (nav.blocked[i] || nav.terminal[i]) continue;
        const score = Math.abs(Math.sqrt(d2) - 4.5) + (dy < 0 ? 3 : 0);
        if (score < bestScore && findPath(nav, town, { x, y })) {
          best = { x, y };
          bestScore = score;
        }
      }
    }
    return best ?? nearestFreeTile(nav, town.x, town.y + 4, 12) ?? { x: town.x, y: town.y + 2 };
  }

  private setupSocial(): void {
    const now = Date.now();
    const me = this.me();
    const p2 = this.players.get('p2')!;
    const p3 = this.players.get('p3')!;
    const iron: Alliance = {
      id: this.newId('a'), name: 'The Iron Pact', tag: 'IRON', leader: 'p2', members: ['p2'],
      invites: this.opts.ally ? [] : [ME], createdAt: now - 3 * 86_400_000,
    };
    this.alliances.set(iron.id, iron);
    p2.allianceId = iron.id;
    if (this.opts.ally) {
      const dawn: Alliance = {
        id: this.newId('a'), name: 'Order of the Dawn', tag: 'DAWN', leader: 'p3', members: ['p3', ME], invites: [],
        createdAt: now - 86_400_000,
      };
      this.alliances.set(dawn.id, dawn);
      p3.allianceId = dawn.id;
      me.allianceId = dawn.id;
    }

    // Chat history.
    const sys = (text: string, ago: number) => this.recordChat({ channel: 'system', from: null, fromName: 'System', text }, now - ago);
    sys(`Welcome to ${this.map.name}! (offline practice realm)`, 900_000);
    this.recordChat({ channel: 'global', from: 'p2', fromName: p2.name, text: 'Fair winds, lords of Aethra! Anyone trading ore for wood?' }, now - 600_000);
    this.recordChat({ channel: 'global', from: 'p3', fromName: p3.name, text: 'The ruins past the river crawl with wraiths. Tread carefully.' }, now - 420_000);
    sys('Maelis has joined the realm.', 300_000);
    this.recordChat({ channel: 'whisper', from: 'p2', fromName: p2.name, to: ME, toName: me.name, text: 'Your banners look fine today. Shall we keep the peace?' }, now - 120_000);
    if (this.opts.ally) {
      this.recordChat({ channel: 'alliance', from: 'p3', fromName: p3.name, text: 'Welcome to the Order, friend. Our scouts are yours.' }, now - 60_000);
    }

    // Trading post.
    const order = (seller: SimPlayer, give: ResourceId, ga: number, want: ResourceId, wa: number, ago: number) => {
      const o: TradeOrder = {
        id: this.newId('ord'), seller: seller.id, sellerName: seller.name, give: { res: give, amount: ga }, want: { res: want, amount: wa },
        createdAt: now - ago,
      };
      seller.resources[give] -= ga;
      this.orders.set(o.id, o);
    };
    order(p2, 'wood', 10, 'gold', 1200, 500_000);
    order(p3, 'aether', 3, 'ore', 6, 200_000);
    order(p2, 'ore', 8, 'moonstone', 3, 50_000);
    this.computeLeaderboard(false);
  }

  // ----- Lifecycle ---------------------------------------------------------------------------------

  /** Starts the timers; `out` receives every server message for the human player. */
  start(out: (msg: S2C) => void): void {
    this.out = out;
    if (this.intervals.length > 0) return;
    this.intervals.push(setInterval(() => this.task(() => this.tick()), 250));
    this.intervals.push(setInterval(() => this.task(() => this.computeLeaderboard(true)), 30_000));
    if (this.opts.wander) this.intervals.push(setInterval(() => this.task(() => this.wander()), 5_000));
  }

  /** Stops all timers and output. */
  stop(): void {
    for (const t of this.intervals) clearInterval(t);
    this.intervals = [];
    for (const t of this.timeouts) clearTimeout(t);
    this.timeouts.clear();
    if (this.battle?.timer) clearTimeout(this.battle.timer);
    if (this.battle) this.battle.timer = null;
    this.out = null;
  }

  /** authOk, init, full sync, you, time, chat history, leaderboard, orders, alliances (+ ongoing battle). */
  sendInitialState(): void {
    const me = this.me();
    this.send({ t: 'authOk', token: OFFLINE_TOKEN, playerId: ME, name: me.name });
    this.send({
      t: 'init', you: playerPrivate(me), map: this.map, explored: bitsetToBase64(this.explored), time: this.timeInfo(),
      config: this.clientConfig(),
    });
    this.lastSent.clear();
    this.lastYou = '';
    this.pendingReveal = [];
    this.flush();
    this.send({ t: 'time', time: this.timeInfo() });
    this.send({ t: 'chat', messages: this.chat.slice(-CHAT_HISTORY) });
    this.send({ t: 'leaderboard', entries: this.computeLeaderboard(false) });
    this.send({ t: 'orders', orders: [...this.orders.values()] });
    this.send({ t: 'alliances', alliances: [...this.alliances.values()] });
    if (this.battle) this.pushBattle(this.battle, []);
    this.onInitialState?.();
  }

  /** Handles one client message (already JSON-cloned) and flushes the resulting view changes. */
  handle(msg: C2S): void {
    this.task(() => this.dispatch(msg));
  }

  /**
   * Runs fn as one server task, then flushes view changes (the real server batches the same way). Tasks may
   * nest (dev helpers called from handlers); only the outermost one flushes.
   */
  task(fn: () => void): void {
    this.taskDepth++;
    try {
      fn();
    } catch (e) {
      console.error('[offline] server task failed', e);
      this.err(`Offline server error: ${(e as Error).message}`);
    } finally {
      this.taskDepth--;
    }
    if (this.taskDepth === 0 && this.dirty) this.flush();
  }

  private later(ms: number, fn: () => void): void {
    const t = setTimeout(() => {
      this.timeouts.delete(t);
      this.task(fn);
    }, ms);
    this.timeouts.add(t);
  }

  // ----- Output helpers ------------------------------------------------------------------------------

  private send(msg: S2C): void {
    this.out?.(msg);
  }

  private err(error: string): void {
    this.send({ t: 'error', error });
  }

  private notice(text: string, kind: 'info' | 'good' | 'bad' = 'info'): void {
    this.send({ t: 'notice', text, kind });
  }

  private event(event: GameEvent): void {
    this.send({ t: 'event', event });
  }

  markDirty(): void {
    this.dirty = true;
  }

  timeInfo(): TimeInfo {
    return { day: this.day, dayLengthMs: this.opts.dayLengthMs, dayStartedAt: this.dayStartedAt, serverNow: Date.now() };
  }

  clientConfig(): ClientConfig {
    return { dayLengthMs: this.opts.dayLengthMs, maxHeroes: MAX_HEROES, heroCost: HERO_COST, turnTimeMs: PVP_TURN_MS, version: PROTOCOL_VERSION };
  }

  // ----- Queries -------------------------------------------------------------------------------------

  me(): SimPlayer {
    return this.players.get(ME)!;
  }

  newId(prefix: string): string {
    const n = (this.counters.get(prefix) ?? 0) + 1;
    this.counters.set(prefix, n);
    return `${prefix}${n}`;
  }

  private newObjectId(): string {
    return `o${this.nextObjNum++}`;
  }

  heroesOf(playerId: string): Hero[] {
    return [...this.heroes.values()].filter((h) => h.owner === playerId).sort((a, b) => compareObjectIds(a.id, b.id));
  }

  townsOf(playerId: string): TownObj[] {
    const out: TownObj[] = [];
    for (const o of this.objects.values()) if (o.kind === 'town' && o.owner === playerId) out.push(o);
    return out;
  }

  private usedHeroNames(): Set<string> {
    const names = new Set<string>();
    for (const h of this.heroes.values()) names.add(h.name);
    for (const o of this.objects.values()) if (o.kind === 'town') for (const t of o.tavernOffers) names.add(t.name);
    return names;
  }

  private nav(selfHeroId: string | null, pathfindingPct: number): NavGrid {
    return buildNavGrid(this.dmap, this.objects.values(), this.heroes.values(), { selfHeroId, pathfindingPct });
  }

  private heroAt(x: number, y: number, exceptId: string | null): Hero | undefined {
    for (const h of this.heroes.values()) if (h.x === x && h.y === y && h.id !== exceptId) return h;
    return undefined;
  }

  private visitObjectAt(x: number, y: number): WorldObject | undefined {
    for (const o of this.objects.values()) if (o.x === x && o.y === y) return o;
    return undefined;
  }

  private playerByName(name: string): SimPlayer | undefined {
    const lower = name.trim().toLowerCase();
    for (const p of this.players.values()) if (p.name.toLowerCase() === lower) return p;
    return undefined;
  }

  private areAllies(a: string | null, b: string | null): boolean {
    if (!a || !b) return false;
    if (a === b) return true;
    const pa = this.players.get(a);
    const pb = this.players.get(b);
    return !!pa && !!pb && pa.allianceId !== null && pa.allianceId === pb.allianceId;
  }

  /** The human player plus alliance members (shared vision). */
  private visionGroup(): Set<string> {
    const group = new Set<string>([ME]);
    const a = this.me().allianceId ? this.alliances.get(this.me().allianceId!) : undefined;
    if (a) for (const m of a.members) group.add(m);
    return group;
  }

  private visibleTiles(): Uint8Array {
    return computeVisible(this.dmap.width, this.dmap.height, visionSources(this.visionGroup(), this.objects.values(), this.heroes.values()));
  }

  private ownHero(id: unknown): Hero | null {
    const h = typeof id === 'string' ? this.heroes.get(id) : undefined;
    if (!h || h.owner !== ME) {
      this.err('Unknown hero');
      return null;
    }
    return h;
  }

  private ownTown(id: unknown): TownObj | null {
    const t = typeof id === 'string' ? this.objects.get(id) : undefined;
    if (!t || t.kind !== 'town') {
      this.err('Unknown town');
      return null;
    }
    if (t.owner !== ME) {
      this.err('That is not your town');
      return null;
    }
    return t;
  }

  // ----- View sync (SPEC 2.4 / 4 "Sync") -----------------------------------------------------------------

  /** Foreign towns are sanitized for non-owners. */
  private sanitize(o: WorldObject): WorldObject {
    if (o.kind === 'town' && o.owner !== ME) return { ...o, available: {}, guildSpells: [], tavernOffers: [] };
    return o;
  }

  /** Computes the human player's view, diffs it against what was sent, sends one sync (+ you). */
  flush(): void {
    this.dirty = false;
    if (!this.out) return;
    const w = this.dmap.width;
    const h = this.dmap.height;
    const group = this.visionGroup();
    const visible = this.visibleTiles();
    const revealed = markExplored(this.explored, visible);
    if (this.pendingReveal.length) {
      revealed.push(...this.pendingReveal);
      this.pendingReveal = [];
    }
    const next = new Map<string, string>();
    const upserts: SyncEntity[] = [];
    const consider = (e: SyncEntity) => {
      const json = JSON.stringify(e.data);
      next.set(e.key, json);
      if (this.lastSent.get(e.key) !== json) upserts.push(e);
    };
    for (const o of this.objects.values()) {
      if (isObjectExplored(o, this.explored, w, h)) consider({ key: `o:${o.id}`, type: 'obj', data: this.sanitize(o) });
    }
    for (const hero of this.heroes.values()) {
      if (hero.owner === ME) consider({ key: `h:${hero.id}`, type: 'hero', data: hero });
      else if (group.has(hero.owner) || isTileVisible(visible, w, h, hero.x, hero.y)) {
        consider({ key: `h:${hero.id}`, type: 'hero', data: heroPublic(hero) });
      }
    }
    for (const p of this.players.values()) consider({ key: `p:${p.id}`, type: 'player', data: playerPublic(p) });
    const removes = [...this.lastSent.keys()].filter((k) => !next.has(k));
    this.lastSent = next;
    if (upserts.length || removes.length || revealed.length) {
      this.send({ t: 'sync', upserts, removes, ...(revealed.length ? { revealed } : {}) });
    }
    const you = playerPrivate(this.me());
    const youJson = JSON.stringify(you);
    if (youJson !== this.lastYou) {
      this.lastYou = youJson;
      this.send({ t: 'you', you });
    }
  }

  // ----- Message dispatch ------------------------------------------------------------------------------

  private dispatch(msg: C2S): void {
    if (!msg || typeof msg !== 'object' || typeof (msg as { t?: unknown }).t !== 'string') return this.err('Malformed message');
    switch (msg.t) {
      case 'register':
      case 'login':
      case 'resume':
        return this.sendInitialState();
      case 'logout':
        return this.notice('Offline mode: there is nothing to log out of.');
      case 'ping':
        return this.send({ t: 'pong', ts: msg.ts, serverNow: Date.now() });
      case 'move':
        return this.move(msg.heroId, msg.x, msg.y);
      case 'castAdventure':
        return this.castAdventure(msg.heroId, msg.spell);
      case 'levelUp':
        return this.levelUp(msg.heroId, msg.skill);
      case 'equip':
        return this.equip(msg.heroId, msg.backpackIndex);
      case 'unequip':
        return this.unequip(msg.heroId, msg.slot);
      case 'dismissHero':
        return this.dismissHero(msg.heroId);
      case 'build':
        return this.build(msg.townId, msg.building);
      case 'recruit':
        return this.recruit(msg.townId, msg.creature, msg.count, msg.toHero === true);
      case 'hireHero':
        return this.hireHero(msg.townId, msg.offer);
      case 'trade':
        return this.trade(msg.townId, msg.give, msg.get, msg.amount);
      case 'transfer':
        return this.transfer(msg.from, msg.fromSlot, msg.to, msg.toSlot, msg.count);
      case 'recruitDwelling':
        return this.recruitDwelling(msg.heroId, msg.dwellingId, msg.count);
      case 'battleAction':
        return this.battleAction(msg.battleId, msg.action);
      case 'chat':
        return this.chatMessage(msg.channel, msg.to, msg.text);
      case 'allianceCreate':
        return this.allianceCreate(msg.name, msg.tag);
      case 'allianceInvite':
        return this.allianceInvite(msg.player);
      case 'allianceJoin':
        return this.allianceJoin(msg.allianceId);
      case 'allianceLeave':
        return this.allianceLeave();
      case 'orderPost':
        return this.orderPost(msg.give, msg.giveAmount, msg.want, msg.wantAmount);
      case 'orderAccept':
        return this.orderAccept(msg.orderId);
      case 'orderCancel':
        return this.orderCancel(msg.orderId);
      case 'requestLeaderboard':
        return this.send({ t: 'leaderboard', entries: this.computeLeaderboard(false) });
      case 'restart':
        return this.restart(msg.faction);
      default:
        return this.err(`Unknown message type: ${String((msg as { t: unknown }).t)}`);
    }
  }

  // ----- Adventure map: moving (SPEC 2.3) ---------------------------------------------------------------

  private move(heroId: unknown, x: unknown, y: unknown): void {
    const hero = this.ownHero(heroId);
    if (!hero) return;
    if (hero.inBattle || this.battle) return this.err('Finish the battle first');
    if (!isInt(x, 0, this.dmap.width - 1) || !isInt(y, 0, this.dmap.height - 1)) return this.err('Invalid target tile');
    const pf = skillValue(hero.skills, 'pathfinding');
    const nav = this.nav(hero.id, pf);
    const path = findPath(nav, hero, { x, y });
    if (!path) return this.err('There is no path to that tile');
    if (path.length === 0) return;

    const w = this.dmap.width;
    const from: [number, number] = [hero.x, hero.y];
    const walked: [number, number][] = [];
    let after: (() => void) | null = null;
    const step = (p: Point, cost: number) => {
      if (p.x !== hero.x) hero.facing = p.x > hero.x ? 1 : -1;
      hero.x = p.x;
      hero.y = p.y;
      hero.movement -= cost;
      walked.push([p.x, p.y]);
    };
    const needArmy = (): boolean => {
      if (!armyIsEmpty(hero.army)) return true;
      this.err('Your hero needs an army to fight');
      return false;
    };

    for (const p of path) {
      const cost = stepCost(this.dmap, hero.y * w + hero.x, p.y * w + p.x, pf);
      if (cost <= 0) break;
      if (hero.movement < cost) {
        if (walked.length === 0) this.err('Not enough movement points');
        break;
      }
      const other = this.heroAt(p.x, p.y, hero.id);
      if (other) {
        if (other.owner === hero.owner) {
          this.event({ type: 'meet', text: `${hero.name} meets ${other.name}.`, heroId: hero.id, otherHeroId: other.id });
        } else if (this.areAllies(other.owner, hero.owner)) {
          this.notice('An allied hero blocks the way', 'bad');
        } else if (needArmy()) {
          if (other.inBattle) this.err('That hero is already in battle');
          else {
            hero.movement -= cost;
            after = () => this.startBattle(hero, { type: 'hero', heroId: other.id });
          }
        }
        break;
      }
      const obj = this.visitObjectAt(p.x, p.y);
      if (obj && obj.kind === 'monster') {
        if (needArmy()) {
          hero.movement -= cost;
          after = () => this.startBattle(hero, { type: 'monster', objId: obj.id });
        }
        break;
      }
      const guards = guardsOf(this.objects.values(), p.x, p.y);
      if (guards.length > 0) {
        if (needArmy()) {
          step(p, cost);
          const guard = guards[0];
          after = () => this.startBattle(hero, { type: 'monster', objId: guard.id }, true);
        }
        break;
      }
      if (obj && obj.kind === 'town') {
        if (obj.owner === hero.owner) {
          step(p, cost);
          after = () => this.enterTown(hero, obj);
        } else if (obj.owner && this.areAllies(obj.owner, hero.owner)) {
          this.notice('You cannot enter an allied town', 'bad');
        } else if (!obj.owner && obj.startSite) {
          this.notice('This town is reserved for new lords and cannot be entered', 'bad');
        } else if (!armyIsEmpty(obj.garrison)) {
          if (needArmy()) {
            hero.movement -= cost;
            after = () => this.startBattle(hero, { type: 'garrison', townId: obj.id });
          }
        } else {
          step(p, cost);
          after = () => this.captureTown(obj, hero);
        }
        break;
      }
      if (obj) {
        step(p, cost);
        after = () => this.visit(hero, obj);
        break;
      }
      step(p, cost);
    }

    if (walked.length > 0) this.send({ t: 'heroPath', heroId: hero.id, from, path: walked });
    this.markDirty();
    if (after) {
      this.flush(); // the client sees the hero arrive before the interaction / battle
      after();
    }
  }

  // ----- Adventure map: interactions -------------------------------------------------------------------

  private visit(hero: Hero, obj: WorldObject): void {
    const p = this.players.get(hero.owner)!;
    switch (obj.kind) {
      case 'resource': {
        addResources(p.resources, { [obj.resource]: obj.amount });
        this.removeObject(obj.id);
        this.event({
          type: 'pickup', text: `${hero.name} picks up ${obj.amount} ${RESOURCE_NAMES[obj.resource]}.`, heroId: hero.id,
          resources: { [obj.resource]: obj.amount },
        });
        break;
      }
      case 'chest': {
        p.resources.gold += obj.gold;
        this.removeObject(obj.id);
        this.event({
          type: 'pickup', text: `${hero.name} opens a treasure chest: ${obj.gold} gold and ${obj.xp} experience.`, heroId: hero.id,
          resources: { gold: obj.gold }, xp: obj.xp,
        });
        this.grantXp(hero, obj.xp);
        break;
      }
      case 'artifact': {
        const def = ARTIFACTS[obj.artifact];
        if (def && !hero.artifacts[def.slot]) hero.artifacts[def.slot] = obj.artifact;
        else if (hero.backpack.length < BACKPACK_MAX) hero.backpack.push(obj.artifact);
        else return this.err('Your backpack is full');
        this.removeObject(obj.id);
        this.event({ type: 'pickup', text: `${hero.name} finds the ${def ? def.name : obj.artifact}!`, heroId: hero.id, artifact: obj.artifact });
        break;
      }
      case 'mine': {
        if (obj.owner !== hero.owner) {
          obj.owner = hero.owner;
          this.event({
            type: 'mineCaptured', mineId: obj.id, by: hero.owner,
            text: `${hero.name} claims the ${MINE_NAMES[obj.resource]}: +${MINE_INCOME[obj.resource]} ${RESOURCE_NAMES[obj.resource]} per day.`,
          });
        }
        break;
      }
      case 'dwelling': {
        obj.owner = hero.owner;
        const c = getCreature(obj.creature);
        this.event({ type: 'dwelling', text: `${hero.name} visits a dwelling of ${c.plural}.`, heroId: hero.id, objId: obj.id });
        break;
      }
      case 'shrine': {
        const spell = SPELLS[obj.spell];
        let text: string;
        if (hero.spells.includes(obj.spell)) text = `${hero.name} already knows ${spell.name}.`;
        else if (!canLearnSpell(hero, obj.spell)) text = `${hero.name} needs the Wisdom skill to learn ${spell.name}.`;
        else {
          hero.spells.push(obj.spell);
          text = `${hero.name} learns ${spell.name}!`;
        }
        this.event({ type: 'visit', text, heroId: hero.id, objId: obj.id });
        break;
      }
      case 'statue': {
        let text: string;
        if (obj.visitedBy.includes(hero.id)) text = `${hero.name} has already received this statue's blessing.`;
        else {
          obj.visitedBy.push(hero.id);
          hero[obj.stat] += 1;
          text = `${hero.name} gains +1 ${STAT_NAMES[obj.stat]}.`;
        }
        this.event({ type: 'visit', text, heroId: hero.id, objId: obj.id });
        break;
      }
      case 'well': {
        let text: string;
        if (obj.visitedToday.includes(hero.id)) text = `${hero.name} already drank from this well today.`;
        else {
          obj.visitedToday.push(hero.id);
          hero.mana = Math.max(hero.mana, heroMaxMana(hero));
          text = `${hero.name} drinks from the well: mana restored.`;
        }
        this.event({ type: 'visit', text, heroId: hero.id, objId: obj.id });
        break;
      }
      case 'portal': {
        const target = this.objects.get(obj.target);
        let text = 'The portal is dormant.';
        if (target) {
          const dest = !this.heroAt(target.x, target.y, hero.id)
            ? { x: target.x, y: target.y }
            : nearestFreeTile(this.nav(hero.id, 0), target.x, target.y, 3);
          if (dest) {
            hero.x = dest.x;
            hero.y = dest.y;
            text = `${hero.name} steps through the portal.`;
          }
        }
        this.event({ type: 'visit', text, heroId: hero.id, objId: obj.id });
        break;
      }
      case 'town':
        if (obj.owner === hero.owner) this.enterTown(hero, obj);
        break;
      case 'monster':
        break;
    }
    this.markDirty();
  }

  private enterTown(hero: Hero, town: TownObj): void {
    const learned: string[] = [];
    for (const s of availableGuildSpells(town)) {
      if (!hero.spells.includes(s) && canLearnSpell(hero, s)) {
        hero.spells.push(s);
        learned.push(SPELLS[s].name);
      }
    }
    if (townLevel(town, 'guild') >= 1) hero.mana = Math.max(hero.mana, heroMaxMana(hero));
    const text = `${hero.name} enters ${town.name}.${learned.length ? ` Learned ${learned.join(', ')}.` : ''}`;
    this.event({ type: 'townEntered', text, heroId: hero.id, townId: town.id });
    this.markDirty();
  }

  private captureTown(town: TownObj, hero: Hero): void {
    const prev = town.owner;
    const p = this.players.get(hero.owner)!;
    town.owner = hero.owner;
    town.builtToday = false;
    hero.x = town.x;
    hero.y = town.y;
    const text = `${p.name} captured ${town.name}!`;
    this.event({ type: 'townCaptured', text, townId: town.id, by: hero.owner, from: prev });
    this.recordChat({ channel: 'system', from: null, fromName: 'System', text }, Date.now(), true);
    this.markDirty();
  }

  private removeObject(id: string): void {
    this.objects.delete(id);
    this.markDirty();
  }

  /** Grants xp and processes level-ups (SPEC 2.5); emits levelUp events for the human player. */
  grantXp(hero: Hero, xp: number): void {
    if (!(xp > 0)) return;
    hero.xp += Math.floor(xp);
    for (const c of processLevelUps(hero, this.rng)) {
      if (hero.owner === ME) {
        this.event({ type: 'levelUp', text: `${hero.name} reaches level ${c.level} (+1 ${STAT_NAMES[c.stat]}).`, heroId: hero.id });
      }
    }
    this.markDirty();
  }

  // ----- Towns (SPEC 2.6) ---------------------------------------------------------------------------------

  private build(townId: unknown, building: unknown): void {
    const town = this.ownTown(townId);
    if (!town) return;
    if (!isBuildingId(building)) return this.err('Unknown building');
    const me = this.me();
    const why = canBuild(town, building, me.resources);
    if (why) return this.err(why);
    subtractResources(me.resources, BUILDINGS[building].cost);
    applyBuilding(town, building);
    this.notice(`${buildingName(town.faction, building)} built in ${town.name}.`, 'good'); // as server/game/towns.ts
    this.markDirty();
  }

  private recruit(townId: unknown, creature: unknown, count: unknown, toHero: boolean): void {
    const town = this.ownTown(townId);
    if (!town) return;
    if (!isCreatureId(creature)) return this.err('Unknown creature');
    if (!isInt(count, 1, 1_000_000)) return this.err('Invalid count');
    const tier = FACTIONS[town.faction].creatures.indexOf(creature) + 1;
    if (tier < 1 || !town.buildings.includes(dwellingBuilding(tier))) return this.err('This town cannot recruit that creature');
    const avail = town.available[creature] ?? 0;
    if (count > avail) return this.err(avail > 0 ? `Only ${avail} available` : 'None available this week');
    const cost = recruitCost(creature, count);
    const me = this.me();
    if (!hasResources(me.resources, cost)) return this.err('Not enough resources');
    let army = town.garrison;
    if (toHero) {
      const h = this.heroAt(town.x, town.y, null);
      if (!h || h.owner !== ME) return this.err('There is no hero in the town');
      army = h.army;
    }
    if (!addToArmy(army, creature, count)) return this.err('There is no room in the army');
    subtractResources(me.resources, cost);
    town.available[creature] = avail - count;
    this.markDirty();
  }

  private hireHero(townId: unknown, offer: unknown): void {
    const town = this.ownTown(townId);
    if (!town) return;
    if (!town.buildings.includes('tavern')) return this.err('This town has no tavern');
    if (!isInt(offer, 0, town.tavernOffers.length - 1)) return this.err('Unknown offer');
    if (this.heroesOf(ME).length >= MAX_HEROES) return this.err(`You cannot lead more than ${MAX_HEROES} heroes`);
    const me = this.me();
    if (me.resources.gold < HERO_COST) return this.err('Not enough gold');
    const spot = !this.heroAt(town.x, town.y, null) ? { x: town.x, y: town.y } : nearestFreeTile(this.nav(null, 0), town.x, town.y, 2);
    if (!spot) return this.err('There is no room around the town for another hero');
    const o = town.tavernOffers[offer];
    const hero = newHero({
      id: this.newId('h'), owner: ME, name: o.name, heroClass: o.heroClass, portrait: o.portrait, x: spot.x, y: spot.y,
      army: hireArmy(o.faction, this.rng),
    });
    this.heroes.set(hero.id, hero);
    me.resources.gold -= HERO_COST;
    town.tavernOffers[offer] = rollTavernOffers(this.rng, town.faction, this.usedHeroNames())[offer];
    this.notice(`${hero.name} joins your cause in ${town.name}.`, 'good'); // as server/game/towns.ts
    this.markDirty();
  }

  private trade(townId: unknown, give: unknown, get: unknown, amount: unknown): void {
    const town = this.ownTown(townId);
    if (!town) return;
    if (!town.buildings.includes('market')) return this.err('This town has no marketplace');
    if (!isResourceId(give) || !isResourceId(get) || give === get) return this.err('Invalid trade');
    if (!isInt(amount, 1, 1_000_000)) return this.err('Invalid amount');
    const me = this.me();
    if (me.resources[give] < amount) return this.err('Not enough resources');
    const markets = this.townsOf(ME).filter((t) => t.buildings.includes('market')).length;
    const got = npcTradeAmount(give, get, amount, markets);
    if (got < 1) return this.err('The merchants will not trade for so little');
    me.resources[give] -= amount;
    me.resources[get] += got;
    this.notice(`Traded ${amount} ${RESOURCE_NAMES[give]} for ${got} ${RESOURCE_NAMES[get]}.`, 'good'); // as the server
    this.markDirty();
  }

  // ----- Heroes (SPEC 2.5 / 2.7) ---------------------------------------------------------------------------

  private resolveArmy(ref: ArmyRef): { army: Army; hero?: Hero; town?: TownObj } | null {
    if (!ref || typeof ref !== 'object') {
      this.err('Invalid army');
      return null;
    }
    if (ref.kind === 'hero') {
      const h = this.ownHero(ref.id);
      if (!h) return null;
      if (h.inBattle) {
        this.err('That hero is in battle');
        return null;
      }
      return { army: h.army, hero: h };
    }
    if (ref.kind === 'garrison') {
      const t = this.ownTown(ref.id);
      return t ? { army: t.garrison, town: t } : null;
    }
    this.err('Invalid army');
    return null;
  }

  private transfer(from: ArmyRef, fromSlot: unknown, to: ArmyRef, toSlot: unknown, count: unknown): void {
    const a = this.resolveArmy(from);
    if (!a) return;
    const b = this.resolveArmy(to);
    if (!b) return;
    if (!isInt(fromSlot, 0, ARMY_SLOTS - 1) || !isInt(toSlot, 0, ARMY_SLOTS - 1)) return this.err('Invalid slot');
    const same = from.kind === to.kind && from.id === to.id;
    if (!same) {
      if (a.hero && b.hero) {
        if (chebyshev(a.hero.x, a.hero.y, b.hero.x, b.hero.y) > 1) return this.err('The heroes must stand next to each other');
      } else if (a.hero || b.hero) {
        const h = (a.hero ?? b.hero)!;
        const t = (a.town ?? b.town)!;
        if (h.x !== t.x || h.y !== t.y) return this.err('The hero must be in the town');
      } else return this.err('Cannot transfer between two garrisons');
    }
    if (same && fromSlot === toSlot) return;
    const A = cloneArmy(a.army);
    const B = same ? A : cloneArmy(b.army);
    const s = A[fromSlot];
    if (!s) return this.err('That slot is empty');
    const n = count === undefined || count === null ? s.count : count;
    if (!isInt(n, 1, s.count)) return this.err('Invalid count');
    const t = B[toSlot];
    if (!t || t.creature === s.creature) {
      B[toSlot] = { creature: s.creature, count: (t ? t.count : 0) + n };
      A[fromSlot] = n === s.count ? null : { creature: s.creature, count: s.count - n };
    } else if (n === s.count) {
      B[toSlot] = { creature: s.creature, count: s.count };
      A[fromSlot] = { creature: t.creature, count: t.count };
    } else return this.err('Cannot split a stack onto a different creature');
    if ((a.hero && armyIsEmpty(A)) || (b.hero && armyIsEmpty(B))) return this.err('A hero must keep at least one creature');
    const commit = (side: { hero?: Hero; town?: TownObj }, army: Army) => {
      if (side.hero) side.hero.army = army;
      else if (side.town) side.town.garrison = army;
    };
    commit(a, A);
    if (!same) commit(b, B);
    this.markDirty();
  }

  private levelUp(heroId: unknown, skill: unknown): void {
    const hero = this.ownHero(heroId);
    if (!hero) return;
    const why = applyLevelUpChoice(hero, (skill ?? null) as SkillId | null);
    if (why) return this.err(why);
    this.markDirty();
  }

  private equip(heroId: unknown, index: unknown): void {
    const hero = this.ownHero(heroId);
    if (!hero) return;
    if (!isInt(index, 0, hero.backpack.length - 1)) return this.err('Invalid backpack slot');
    const art = hero.backpack[index];
    const def = ARTIFACTS[art];
    if (!def) return this.err('Unknown artifact');
    const prev = hero.artifacts[def.slot];
    hero.artifacts[def.slot] = art;
    if (prev) hero.backpack[index] = prev;
    else hero.backpack.splice(index, 1);
    this.markDirty();
  }

  private unequip(heroId: unknown, slot: unknown): void {
    const hero = this.ownHero(heroId);
    if (!hero) return;
    if (!(ARTIFACT_SLOTS as readonly unknown[]).includes(slot)) return this.err('Invalid slot');
    const s = slot as ArtifactSlot;
    const art = hero.artifacts[s];
    if (!art) return this.err('Nothing is equipped there');
    if (hero.backpack.length >= BACKPACK_MAX) return this.err('Your backpack is full');
    delete hero.artifacts[s];
    hero.backpack.push(art);
    this.markDirty();
  }

  private castAdventure(heroId: unknown, spell: unknown): void {
    const hero = this.ownHero(heroId);
    if (!hero) return;
    if (!isSpellId(spell)) return this.err('Unknown spell');
    const def = SPELLS[spell];
    if (def.target !== 'adventure') return this.err('That spell can only be cast in battle');
    if (!hero.spells.includes(spell)) return this.err(`${hero.name} does not know ${def.name}`);
    if (hero.inBattle) return this.err('That hero is in battle');
    if (hero.mana < def.mana) return this.err('Not enough mana');
    if (spell === 'farsight') {
      this.pendingReveal.push(...revealDisc(this.explored, this.dmap.width, this.dmap.height, hero.x, hero.y, FARSIGHT_RADIUS));
    } else if (spell === 'waygate') {
      if (hero.movement < WAYGATE_MOVE_COST) return this.err('Not enough movement points');
      const towns = this.townsOf(ME).sort((p, q) => dist2(p, hero) - dist2(q, hero));
      if (towns.length === 0) return this.err('You have no town to return to');
      const town = towns[0];
      const spot = !this.heroAt(town.x, town.y, hero.id) ? { x: town.x, y: town.y } : nearestFreeTile(this.nav(hero.id, 0), town.x, town.y, 3);
      if (!spot) return this.err('There is no room around your town');
      hero.x = spot.x;
      hero.y = spot.y;
      hero.movement -= WAYGATE_MOVE_COST;
      if (spot.x === town.x && spot.y === town.y) this.enterTown(hero, town);
    }
    hero.mana -= def.mana;
    this.notice(`${hero.name} casts ${def.name}.`, 'good');
    this.markDirty();
  }

  private recruitDwelling(heroId: unknown, dwellingId: unknown, count: unknown): void {
    const hero = this.ownHero(heroId);
    if (!hero) return;
    const d = typeof dwellingId === 'string' ? this.objects.get(dwellingId) : undefined;
    if (!d || d.kind !== 'dwelling') return this.err('Unknown dwelling');
    if (hero.x !== d.x || hero.y !== d.y) return this.err('Your hero must stand at the dwelling');
    if (!isInt(count, 1, Math.max(1, d.available))) return this.err('Invalid count');
    if (count > d.available) return this.err('No creatures are available');
    const cost = recruitCost(d.creature, count);
    const me = this.me();
    if (!hasResources(me.resources, cost)) return this.err('Not enough resources');
    if (!addToArmy(hero.army, d.creature, count)) return this.err('There is no room in the army');
    subtractResources(me.resources, cost);
    d.available -= count;
    d.owner = ME;
    this.markDirty();
  }

  private dismissHero(heroId: unknown): void {
    const hero = this.ownHero(heroId);
    if (!hero) return;
    if (hero.inBattle) return this.err('That hero is in battle');
    if (this.heroesOf(ME).length <= 1 && this.townsOf(ME).length === 0) return this.err('You must keep at least one hero');
    this.heroes.delete(hero.id);
    this.notice(`${hero.name} has left your service.`); // as server/game/heroes.ts
    this.markDirty();
  }

  private restart(faction: unknown): void {
    if (!(FACTION_IDS as readonly unknown[]).includes(faction)) return this.err('Unknown faction');
    if (this.townsOf(ME).length > 0) return this.err('You can only restart when you own no towns');
    const me = this.me();
    const free = [...this.objects.values()].find((o): o is TownObj => o.kind === 'town' && o.startSite && o.owner === null);
    if (!free) return this.err('The world is full');
    for (const h of this.heroesOf(ME)) this.heroes.delete(h.id);
    for (const o of this.objects.values()) if ((o.kind === 'mine' || o.kind === 'dwelling') && o.owner === ME) o.owner = null;
    for (const o of [...this.orders.values()]) if (o.seller === ME) this.orders.delete(o.id);
    me.faction = faction as FactionId;
    me.resources = { ...START_RESOURCES };
    me.homeTownId = free.id;
    prepareStartTown(free, me.faction, ME, this.rng, this.usedHeroNames());
    this.createHero(ME, this.rng.pick(FACTIONS[me.faction].heroClasses), free.x, free.y, startingArmy(me.faction, this.rng));
    this.explored = newBitset(this.map.width * this.map.height);
    markExplored(this.explored, this.visibleTiles());
    this.sendInitialState();
  }

  // ----- Battles (SPEC 2.8) ------------------------------------------------------------------------------

  private defenderSide(defender: Defender): { kind: BattleKind; side: SideInit; hero: Hero | null } | null {
    if (defender.type === 'monster') {
      const m = this.objects.get(defender.objId);
      if (!m || m.kind !== 'monster') return null;
      return {
        kind: 'monster', hero: null,
        side: { playerId: null, name: getCreature(m.creature).plural, color: -1, hero: null, army: splitMonsterStacks(m.creature, m.count), auto: true },
      };
    }
    if (defender.type === 'hero') {
      const h = this.heroes.get(defender.heroId);
      if (!h || h.inBattle) return null;
      const owner = this.players.get(h.owner)!;
      return {
        kind: 'hero', hero: h,
        side: { playerId: h.owner, name: owner.name, color: owner.color, hero: heroToBattleHero(h), army: cloneArmy(h.army), auto: true },
      };
    }
    const t = this.objects.get(defender.townId);
    if (!t || t.kind !== 'town') return null;
    const owner = t.owner ? this.players.get(t.owner) : undefined;
    return {
      kind: 'town', hero: null,
      side: {
        playerId: t.owner, name: owner ? `${t.name} (${owner.name})` : t.name, color: owner ? owner.color : -1, hero: null,
        army: cloneArmy(t.garrison), auto: true, defenseBonus: FORT_DEFENSE_BONUS[townLevel(t, 'fort')] ?? 0,
      },
    };
  }

  /** Starts a battle of a human hero against a defender; the defender side is played by the AI. */
  private startBattle(hero: Hero, defender: Defender, visitAfter = false): boolean {
    if (this.battle) {
      this.err('A battle is already in progress');
      return false;
    }
    const d = this.defenderSide(defender);
    if (!d) {
      this.err('The enemy is no longer there');
      return false;
    }
    const owner = this.players.get(hero.owner)!;
    const terrain = TERRAIN_IDS[this.dmap.terrain[hero.y * this.dmap.width + hero.x]] ?? 'grass';
    const id = this.newId('b');
    const { state, events } = createBattle({
      id, kind: d.kind, seed: this.rng.int(1, 0x7fffffff), terrain,
      attacker: { playerId: hero.owner, name: owner.name, color: owner.color, hero: heroToBattleHero(hero), army: cloneArmy(hero.army), auto: false },
      defender: d.side,
    });
    const b: SimBattle = { state, timer: null, attackerHeroId: hero.id, defender, visitAfter, x: hero.x, y: hero.y };
    this.battle = b;
    hero.inBattle = id;
    if (d.hero) d.hero.inBattle = id;
    this.markDirty();
    this.runAuto(b, events);
    this.pushBattle(b, events);
    return true;
  }

  /** Sends the battle state + events; arms the optional turn timer; applies the outcome when finished. */
  private pushBattle(b: SimBattle, events: BattleEvent[]): void {
    if (b.timer) clearTimeout(b.timer);
    b.timer = null;
    const s = b.state;
    const unit = activeUnit(s);
    const humanTurn = s.status === 'active' && !!unit && !s.sides[unit.side].auto;
    s.turnDeadline = humanTurn && this.opts.turnMs > 0 ? Date.now() + this.opts.turnMs : null;
    this.send({ t: 'battle', battle: s, side: 0, events });
    if (isFinished(s)) return this.finishBattle(b);
    if (s.turnDeadline !== null && unit) {
      const uid = unit.uid;
      b.timer = setTimeout(() => this.task(() => this.turnTimeout(b, uid)), this.opts.turnMs);
    }
  }

  /** The human did not act in time: the AI plays that unit (at most a cast plus one action). */
  private turnTimeout(b: SimBattle, uid: number): void {
    b.timer = null;
    if (this.battle !== b || b.state.status !== 'active' || b.state.active !== uid) return;
    const events: BattleEvent[] = [];
    for (let i = 0; i < 4 && b.state.status === 'active' && b.state.active === uid; i++) {
      const side = activeUnit(b.state)!.side;
      let action = chooseAIAction(b.state, side);
      if (validateAction(b.state, side, action)) action = { type: 'defend' };
      events.push(...applyAction(b.state, side, action));
    }
    this.notice('Your turn timed out: the unit acted on its own.', 'bad');
    this.runAuto(b, events);
    this.pushBattle(b, events);
  }

  private battleAction(battleId: unknown, action: BattleAction): void {
    const b = this.battle;
    if (!b || b.state.id !== battleId) return this.err('You are not in that battle');
    if (b.state.status !== 'active') return this.err('The battle is over');
    if (!action || typeof action !== 'object') return this.err('Invalid action');
    const side = 0; // the human always attacks in offline battles
    const events: BattleEvent[] = [];
    if (action.type === 'auto') {
      b.state.sides[side].auto = action.on === true;
    } else {
      const why = validateAction(b.state, side, action);
      if (why) return this.err(why);
      events.push(...applyAction(b.state, side, action));
    }
    this.runAuto(b, events);
    this.pushBattle(b, events);
  }

  /** Plays AI-controlled turns until a human turn comes up or the battle ends. */
  private runAuto(b: SimBattle, events: BattleEvent[]): void {
    const s = b.state;
    for (let guard = 0; guard < 20_000 && s.status === 'active'; guard++) {
      const u = activeUnit(s);
      if (!u || !s.sides[u.side].auto) break;
      let action = chooseAIAction(s, u.side);
      if (validateAction(s, u.side, action)) action = { type: 'defend' };
      try {
        events.push(...applyAction(s, u.side, action));
      } catch (e) {
        console.error('[offline] AI action failed', action, e);
        break;
      }
    }
  }

  /** SPEC 2.8 "Applying the outcome", simplified to the offline setting. */
  private finishBattle(b: SimBattle): void {
    const s = b.state;
    if (b.timer) clearTimeout(b.timer);
    b.timer = null;
    this.battle = null;
    const out = battleOutcome(s);
    const hero = this.heroes.get(b.attackerHeroId) ?? null;
    const defHero = b.defender.type === 'hero' ? this.heroes.get(b.defender.heroId) ?? null : null;
    // Mana spent in battle lives in the battle's copy of each hero.
    if (hero && s.sides[0].hero) hero.mana = s.sides[0].hero.mana;
    if (defHero && s.sides[1].hero) defHero.mana = s.sides[1].hero.mana;
    if (hero) {
      hero.inBattle = null;
      hero.army = normalizeArmy(out.survivors[0]);
    }
    if (defHero) {
      defHero.inBattle = null;
      defHero.army = normalizeArmy(out.survivors[1]);
    }
    const winnerHero = out.winner === 0 ? hero : defHero;
    const loserHero = out.winner === 0 ? defHero : hero;

    if (b.defender.type === 'monster') {
      const m = this.objects.get(b.defender.objId);
      if (m && m.kind === 'monster') {
        const left = armyTotal(out.survivors[1]);
        if (out.winner === 0 || left <= 0) this.removeObject(m.id);
        else m.count = left;
      }
    } else if (b.defender.type === 'garrison') {
      const t = this.objects.get(b.defender.townId);
      if (t && t.kind === 'town') {
        t.garrison = out.winner === 1 ? normalizeArmy(out.survivors[1]) : emptyArmy();
        if (out.winner === 0 && hero) this.captureTown(t, hero);
      }
    }

    let xp = 0;
    let raised: ArmyStack | null = null;
    if (winnerHero) {
      xp = Math.floor(out.killedHp[out.winner]);
      raised = this.soulharvest(winnerHero, xp);
      this.grantXp(winnerHero, xp);
    }
    if (loserHero) {
      const retreated = out.retreated !== null;
      if (!retreated && winnerHero && b.defender.type === 'hero') this.takeArtifacts(winnerHero, loserHero);
      this.sendHome(loserHero, b.x, b.y, !retreated);
      if (loserHero.owner === ME) {
        const text = retreated ? `${loserHero.name} retreated and returned home.` : `${loserHero.name} was defeated and lost the army.`;
        this.event({ type: 'heroDefeated', text, heroId: loserHero.id });
      }
    }
    // The monster guarding the tile the hero stepped onto is gone: run that tile's interaction now.
    if (out.winner === 0 && hero && b.visitAfter) {
      const o = this.visitObjectAt(hero.x, hero.y);
      if (o && o.kind !== 'monster') this.visit(hero, o);
    }

    this.send({ t: 'battleOver', summary: this.summary(s, out.winner, out.retreated, out.losses, xp, raised) });
    this.markDirty();
  }

  private summary(
    s: BattleState, winner: 0 | 1, retreated: 0 | 1 | null, losses: [ArmyStack[], ArmyStack[]], xp: number, raised: ArmyStack | null,
  ): BattleSummary {
    const yourSide = 0 as const;
    const won = winner === yourSide;
    const mine = s.sides[0].hero?.name ?? s.sides[0].name;
    const foe = s.sides[1].hero ? `${s.sides[1].hero.name} of ${s.sides[1].name}` : s.kind === 'monster' ? `the ${s.sides[1].name}` : s.sides[1].name;
    let text: string;
    if (won) text = retreated === 1 ? `Victory! ${foe} fled the field.` : `Victory! ${mine} defeated ${foe}.`;
    else text = retreated === 0 ? `${mine} retreated from ${foe}.` : `Defeat. ${mine} was defeated by ${foe}.`;
    if (won && xp > 0) text += ` +${xp} experience.`;
    if (won && raised) text += ` ${raised.count} ${getCreature(raised.creature).plural} rise to join the army.`;
    return {
      battleId: s.id, kind: s.kind, winner, retreated, yourSide,
      sides: [
        { name: s.sides[0].name, heroName: s.sides[0].hero?.name ?? null, losses: losses[0] },
        { name: s.sides[1].name, heroName: s.sides[1].hero?.name ?? null, losses: losses[1] },
      ],
      xpGained: won ? xp : 0,
      raised: won ? raised : null,
      text,
    };
  }

  private soulharvest(hero: Hero, killedHp: number): ArmyStack | null {
    const pct = skillValue(hero.skills, 'soulharvest');
    if (pct <= 0 || killedHp <= 0) return null;
    const n = Math.floor((killedHp * pct) / 100 / getCreature('thrall').hp);
    if (n <= 0 || !addToArmy(hero.army, 'thrall', n)) return null;
    return { creature: 'thrall', count: n };
  }

  private takeArtifacts(winner: Hero, loser: Hero): void {
    for (const slot of ARTIFACT_SLOTS) {
      const a = loser.artifacts[slot];
      if (a && winner.backpack.length < BACKPACK_MAX) {
        winner.backpack.push(a);
        delete loser.artifacts[slot];
      }
    }
    while (loser.backpack.length > 0 && winner.backpack.length < BACKPACK_MAX) winner.backpack.push(loser.backpack.shift()!);
  }

  /** Defeated (army lost) or retreated hero: moved to the nearest own town (home preferred), movement 0. */
  private sendHome(hero: Hero, bx: number, by: number, loseArmy: boolean): void {
    if (loseArmy) hero.army = emptyArmy();
    hero.movement = 0;
    hero.inBattle = null;
    const homeId = this.players.get(hero.owner)?.homeTownId;
    const towns = this.townsOf(hero.owner).sort(
      (a, b) => dist2(a, { x: bx, y: by }) - dist2(b, { x: bx, y: by }) || (a.id === homeId ? -1 : b.id === homeId ? 1 : 0),
    );
    const nav = this.nav(hero.id, 0);
    for (const t of towns) {
      const spot = !this.heroAt(t.x, t.y, hero.id) ? { x: t.x, y: t.y } : nearestFreeTile(nav, t.x, t.y, 4);
      if (spot) {
        hero.x = spot.x;
        hero.y = spot.y;
        this.markDirty();
        return;
      }
    }
    const spot = nearestFreeTile(nav, bx, by, Infinity);
    if (spot) {
      hero.x = spot.x;
      hero.y = spot.y;
    }
    this.markDirty();
  }

  // ----- Chat, alliances, trading post, leaderboard (SPEC 2.9) ---------------------------------------------

  /** Stores a chat message in the history; sends it to the player when `live`. */
  private recordChat(m: Omit<ChatMessage, 'id' | 'ts'>, ts: number, live = false): ChatMessage {
    const msg: ChatMessage = { id: this.chatId++, channel: m.channel, from: m.from, fromName: m.fromName, text: m.text, ts };
    if (m.to !== undefined) msg.to = m.to;
    if (m.toName !== undefined) msg.toName = m.toName;
    this.chat.push(msg);
    if (this.chat.length > CHAT_HISTORY) this.chat.splice(0, this.chat.length - CHAT_HISTORY);
    if (live) this.send({ t: 'chat', messages: [msg] });
    return msg;
  }

  private chatMessage(channel: unknown, to: unknown, text: unknown): void {
    if (typeof text !== 'string') return this.err('Invalid message');
    const t = text.trim();
    if (t.length < 1 || t.length > MAX_CHAT_LEN) return this.err(`Messages must be 1-${MAX_CHAT_LEN} characters long`);
    const me = this.me();
    if (channel === 'global') {
      this.recordChat({ channel: 'global', from: ME, fromName: me.name, text: t }, Date.now(), true);
      const bots = [...this.players.values()].filter((p) => p.id !== ME && p.online);
      if (bots.length) this.botReply('global', bots[this.flavor.int(0, bots.length - 1)]);
    } else if (channel === 'alliance') {
      const a = me.allianceId ? this.alliances.get(me.allianceId) : undefined;
      if (!a) return this.err('You are not in an alliance');
      this.recordChat({ channel: 'alliance', from: ME, fromName: me.name, text: t }, Date.now(), true);
      const ally = a.members.map((id) => this.players.get(id)).find((p) => p && p.id !== ME && p.online);
      if (ally) this.botReply('alliance', ally);
    } else if (channel === 'whisper') {
      const target = typeof to === 'string' ? this.playerByName(to) : undefined;
      if (!target) return this.err(`There is no player named ${String(to)}`);
      if (target.id === ME) return this.err('You cannot whisper to yourself');
      if (!target.online) return this.err(`${target.name} is not online`);
      this.recordChat({ channel: 'whisper', from: ME, fromName: me.name, to: target.id, toName: target.name, text: t }, Date.now(), true);
      this.botReply('whisper', target);
    } else return this.err('Unknown chat channel');
  }

  private botReply(channel: 'global' | 'alliance' | 'whisper', bot: SimPlayer): void {
    const lines = BOT_LINES[channel];
    const text = lines[this.flavor.int(0, lines.length - 1)].replace('{name}', this.me().name);
    this.later(1500, () => {
      if (channel === 'whisper') {
        this.recordChat({ channel, from: bot.id, fromName: bot.name, to: ME, toName: this.me().name, text }, Date.now(), true);
      } else this.recordChat({ channel, from: bot.id, fromName: bot.name, text }, Date.now(), true);
    });
  }

  private sendAlliances(): void {
    this.send({ t: 'alliances', alliances: [...this.alliances.values()] });
    this.markDirty();
  }

  private allianceCreate(name: unknown, tag: unknown): void {
    const me = this.me();
    if (me.allianceId) return this.err('You are already in an alliance');
    const n = typeof name === 'string' ? name.trim() : '';
    if (n.length < 3 || n.length > 24) return this.err('Alliance names must be 3-24 characters long');
    if (typeof tag !== 'string' || !ALLIANCE_TAG_RE.test(tag)) return this.err('Tags are 2-4 uppercase letters or digits');
    for (const a of this.alliances.values()) {
      if (a.name.toLowerCase() === n.toLowerCase()) return this.err('That alliance name is taken');
      if (a.tag === tag) return this.err('That tag is taken');
    }
    const a: Alliance = { id: this.newId('a'), name: n, tag, leader: ME, members: [ME], invites: [], createdAt: Date.now() };
    this.alliances.set(a.id, a);
    me.allianceId = a.id;
    this.sendAlliances();
  }

  private allianceInvite(player: unknown): void {
    const me = this.me();
    const a = me.allianceId ? this.alliances.get(me.allianceId) : undefined;
    if (!a) return this.err('You are not in an alliance');
    if (a.leader !== ME) return this.err('Only the alliance leader can invite players');
    const target = typeof player === 'string' ? this.playerByName(player) : undefined;
    if (!target) return this.err(`There is no player named ${String(player)}`);
    if (a.members.includes(target.id)) return this.err(`${target.name} is already a member`);
    if (a.members.length >= 8) return this.err('The alliance is full');
    if (!a.invites.includes(target.id)) a.invites.push(target.id);
    this.notice(`Invitation sent to ${target.name}.`);
    this.sendAlliances();
    // Bots answer after a moment: free online bots join, others decline.
    if (!target.online) return;
    this.later(2000, () => {
      if (!this.alliances.has(a.id) || !a.invites.includes(target.id)) return;
      if (target.allianceId) {
        this.recordChat({ channel: 'whisper', from: target.id, fromName: target.name, to: ME, toName: me.name, text: 'My oaths are already sworn elsewhere, but I thank you.' }, Date.now(), true);
      } else {
        this.joinAlliance(target, a);
        this.recordChat({ channel: 'alliance', from: target.id, fromName: target.name, text: `${target.name} raises a banner for ${a.name}!` }, Date.now(), true);
      }
    });
  }

  private joinAlliance(p: SimPlayer, a: Alliance): void {
    a.invites = a.invites.filter((x) => x !== p.id);
    if (!a.members.includes(p.id)) a.members.push(p.id);
    p.allianceId = a.id;
    this.sendAlliances();
  }

  private allianceJoin(id: unknown): void {
    const me = this.me();
    if (me.allianceId) return this.err('Leave your current alliance first');
    const a = typeof id === 'string' ? this.alliances.get(id) : undefined;
    if (!a) return this.err('Unknown alliance');
    if (!a.invites.includes(ME)) return this.err('You have not been invited to that alliance');
    if (a.members.length >= 8) return this.err('The alliance is full');
    this.joinAlliance(me, a);
  }

  private allianceLeave(): void {
    const me = this.me();
    const a = me.allianceId ? this.alliances.get(me.allianceId) : undefined;
    if (!a) return this.err('You are not in an alliance');
    a.members = a.members.filter((m) => m !== ME);
    me.allianceId = null;
    if (a.members.length === 0) this.alliances.delete(a.id);
    else if (a.leader === ME) a.leader = a.members[0]; // members are kept in join order: the oldest leads
    this.sendAlliances();
  }

  private sendOrders(): void {
    this.send({ t: 'orders', orders: [...this.orders.values()] });
    this.markDirty();
  }

  private orderPost(give: unknown, giveAmount: unknown, want: unknown, wantAmount: unknown): void {
    if (!isResourceId(give) || !isResourceId(want) || give === want) return this.err('Choose two different resources');
    if (!isInt(giveAmount, 1, 1_000_000) || !isInt(wantAmount, 1, 1_000_000)) return this.err('Amounts must be 1-1,000,000');
    const mine = [...this.orders.values()].filter((o) => o.seller === ME);
    if (mine.length >= MAX_OPEN_ORDERS) return this.err(`You can have at most ${MAX_OPEN_ORDERS} open orders`);
    const me = this.me();
    if (me.resources[give] < giveAmount) return this.err('Not enough resources');
    me.resources[give] -= giveAmount;
    const order: TradeOrder = {
      id: this.newId('ord'), seller: ME, sellerName: me.name, give: { res: give, amount: giveAmount }, want: { res: want, amount: wantAmount },
      createdAt: Date.now(),
    };
    this.orders.set(order.id, order);
    this.sendOrders();
    // A bot merchant snaps up fair deals after a few seconds.
    const fair = wantAmount * RESOURCE_VALUE[want] <= giveAmount * RESOURCE_VALUE[give] * 1.1;
    if (!fair) return;
    this.later(4000, () => {
      if (!this.orders.has(order.id)) return;
      const buyer = this.players.get('p2')!;
      this.orders.delete(order.id);
      me.resources[want] += wantAmount;
      buyer.resources[give] += giveAmount;
      this.notice(`${buyer.name} accepted your offer: you receive ${wantAmount} ${RESOURCE_NAMES[want]}.`, 'good');
      this.sendOrders();
    });
  }

  private orderAccept(orderId: unknown): void {
    const o = typeof orderId === 'string' ? this.orders.get(orderId) : undefined;
    if (!o) return this.err('That order is no longer available');
    if (o.seller === ME) return this.err('You cannot accept your own order');
    const me = this.me();
    if (me.resources[o.want.res] < o.want.amount) return this.err('Not enough resources');
    me.resources[o.want.res] -= o.want.amount;
    me.resources[o.give.res] += o.give.amount;
    const seller = this.players.get(o.seller);
    if (seller) seller.resources[o.want.res] += o.want.amount;
    this.orders.delete(o.id);
    this.notice(`Trade complete: you receive ${o.give.amount} ${RESOURCE_NAMES[o.give.res]}.`, 'good');
    this.sendOrders();
  }

  private orderCancel(orderId: unknown): void {
    const o = typeof orderId === 'string' ? this.orders.get(orderId) : undefined;
    if (!o) return this.err('That order is no longer available');
    if (o.seller !== ME) return this.err('That is not your order');
    this.me().resources[o.give.res] += o.give.amount;
    this.orders.delete(o.id);
    this.sendOrders();
  }

  /** Recomputes every player's score; optionally broadcasts the leaderboard. */
  computeLeaderboard(broadcast: boolean): LeaderboardEntry[] {
    const objs = [...this.objects.values()];
    const heroes = [...this.heroes.values()];
    for (const p of this.players.values()) p.score = computeScore(p.id, objs, heroes);
    const entries = [...this.players.values()]
      .sort((a, b) => b.score - a.score || a.name.localeCompare(b.name))
      .slice(0, LEADERBOARD_SIZE)
      .map((p, i): LeaderboardEntry => {
        const hs = heroes.filter((h) => h.owner === p.id);
        return {
          rank: i + 1, playerId: p.id, name: p.name, faction: p.faction, color: p.color,
          allianceTag: p.allianceId ? this.alliances.get(p.allianceId)?.tag ?? null : null, score: p.score,
          towns: objs.filter((o) => o.kind === 'town' && o.owner === p.id).length, heroes: hs.length,
          topHeroLevel: hs.reduce((m, h) => Math.max(m, h.level), 0),
        };
      });
    if (broadcast) {
      this.send({ t: 'leaderboard', entries });
      this.markDirty();
    }
    return entries;
  }

  // ----- Time (SPEC 2.1) ---------------------------------------------------------------------------------

  private tick(): void {
    const now = Date.now();
    const len = this.opts.dayLengthMs;
    let n = 0;
    while (now >= this.dayStartedAt + len && n < 7) {
      this.newDay();
      n++;
    }
    if (now >= this.dayStartedAt + len) {
      this.dayStartedAt = now - ((now - this.dayStartedAt) % len);
      this.send({ t: 'time', time: this.timeInfo() });
    }
  }

  private newDay(): void {
    this.day++;
    this.dayStartedAt += this.opts.dayLengthMs;
    for (const h of this.heroes.values()) {
      h.movement = heroMaxMovement(h);
      const max = heroMaxMana(h);
      if (h.mana < max) h.mana = Math.min(max, h.mana + heroManaRegen(h));
    }
    for (const o of this.objects.values()) {
      if (o.kind === 'town') o.builtToday = false;
      else if (o.kind === 'well') o.visitedToday = [];
    }
    const objs = [...this.objects.values()];
    const heroes = [...this.heroes.values()];
    let income: Resources | null = null;
    for (const p of this.players.values()) {
      const inc = dailyIncome(p.id, objs, heroes);
      addResources(p.resources, inc);
      if (p.id === ME) income = inc;
    }
    const newWeek = dayOfWeek(this.day) === 1;
    if (newWeek) {
      for (const o of this.objects.values()) {
        if (o.kind === 'town') {
          applyWeeklyGrowth(o);
          if (o.owner) o.tavernOffers = rollTavernOffers(this.rng, o.faction, this.usedHeroNames());
        } else if (o.kind === 'dwelling') growDwelling(o);
        else if (o.kind === 'monster') growMonster(o);
      }
    }
    this.computeLeaderboard(false);
    this.send({ t: 'time', time: this.timeInfo() });
    const inc = income ?? {};
    this.event({
      type: 'newDay', day: this.day, income: nonZero(inc),
      text: `Day ${dayOfWeek(this.day)} of week ${weekOfDay(this.day)} dawns. Income: ${costText(inc)}.`,
    });
    if (newWeek) {
      this.event({ type: 'newWeek', week: weekOfDay(this.day), text: `Week ${weekOfDay(this.day)} begins: creatures multiply across the realm.` });
    }
    this.markDirty();
  }

  /** The rival scout strolls around its post (?wander=1): exercises foreign heroPath animations. */
  private wander(): void {
    const scout = this.heroes.get(this.scoutId);
    if (!scout || scout.inBattle || this.battle) return;
    const nav = this.nav(scout.id, 0);
    const w = this.dmap.width;
    for (let tries = 0; tries < 10; tries++) {
      const tx = this.scoutHome.x + this.flavor.int(-3, 3);
      const ty = this.scoutHome.y + this.flavor.int(-3, 3);
      if (!inMapBounds(this.dmap, tx, ty) || nav.blocked[ty * w + tx] || nav.terminal[ty * w + tx]) continue;
      const path = findPath(nav, scout, { x: tx, y: ty });
      if (!path || path.length === 0 || path.length > 5 || path.some((p) => nav.terminal[p.y * w + p.x])) continue;
      const from: [number, number] = [scout.x, scout.y];
      for (const p of path) {
        if (p.x !== scout.x) scout.facing = p.x > scout.x ? 1 : -1;
        scout.x = p.x;
        scout.y = p.y;
      }
      const visible = this.visibleTiles();
      const seen = [from, ...path.map((p): [number, number] => [p.x, p.y])].some(([x, y]) => isTileVisible(visible, w, this.dmap.height, x, y));
      if (seen) this.send({ t: 'heroPath', heroId: scout.id, from, path: path.map((p): [number, number] => [p.x, p.y]) });
      this.markDirty();
      return;
    }
  }

  // ----- Dev helpers (window.__game.net.server.*) -------------------------------------------------------------

  /** Advances to the next day immediately. */
  nextDay(): void {
    this.task(() => {
      this.dayStartedAt = Date.now() - this.opts.dayLengthMs;
      this.newDay();
    });
  }

  /** Advances to the first day of the next week. */
  nextWeek(): void {
    do this.nextDay();
    while (dayOfWeek(this.day) !== 1);
  }

  giveResources(gain: ResourceCost): void {
    this.task(() => {
      addResources(this.me().resources, gain);
      this.markDirty();
    });
  }

  giveXp(heroId: string, xp: number): void {
    this.task(() => {
      const h = this.heroes.get(heroId);
      if (h) this.grantXp(h, xp);
    });
  }

  teleport(heroId: string, x: number, y: number): void {
    this.task(() => {
      const h = this.heroes.get(heroId);
      if (!h || !inMapBounds(this.dmap, x, y)) return;
      h.x = x;
      h.y = y;
      this.markDirty();
    });
  }

  revealAll(): void {
    this.task(() => {
      const w = this.dmap.width;
      for (let i = 0; i < w * this.dmap.height; i++) {
        if (!(this.explored[i >> 3] & (1 << (i & 7)))) this.pendingReveal.push(i);
      }
      this.explored.fill(0xff);
      this.markDirty();
    });
  }

  /** Puts the hero on the nearest map dwelling (claimed, with creatures available); returns its id. */
  parkOnDwelling(heroId: string): string | null {
    const hero = this.heroes.get(heroId);
    if (!hero) return null;
    const d = [...this.objects.values()]
      .filter((o): o is Extract<WorldObject, { kind: 'dwelling' }> => o.kind === 'dwelling' && !this.heroAt(o.x, o.y, hero.id))
      .sort((a, b) => dist2(a, hero) - dist2(b, hero))[0];
    if (!d) return null;
    this.task(() => {
      hero.x = d.x;
      hero.y = d.y;
      d.owner = hero.owner;
      if (d.available <= 0) d.available = getCreature(d.creature).growth;
      this.markDirty();
    });
    return d.id;
  }

  /**
   * Adds a 1-tile object (resource, chest, artifact, monster, shrine, statue, well, ...) with a new id. Without
   * x/y it goes on a free, unguarded tile near your first hero. Example:
   * `server.spawnObject({ kind: 'chest', gold: 1000, xp: 500 })`.
   */
  spawnObject<T extends WorldObject>(obj: DistributiveOmit<T, 'id' | 'x' | 'y'> & { x?: number; y?: number }): T | null {
    let x = obj.x;
    let y = obj.y;
    if (x === undefined || y === undefined) {
      const hero = this.heroesOf(ME)[0];
      const spot = nearestFreeTile(this.nav(null, 0), hero ? hero.x : 0, hero ? hero.y + 1 : 0, 8);
      if (!spot) return null;
      x = spot.x;
      y = spot.y;
    }
    const full = { ...obj, id: this.newObjectId(), x, y } as unknown as T;
    this.task(() => {
      this.objects.set(full.id, full);
      this.markDirty();
    });
    return full;
  }

  /** Adds a monster near your first hero; count defaults to a fair fight for that hero's army. */
  spawnMonster(creature: CreatureId, count?: number, near?: Point): MonsterObj | null {
    if (!isCreatureId(creature)) return null;
    const hero = this.heroesOf(ME)[0];
    const value = hero ? armyValue(hero.army) : 1000;
    const n = count ?? clampNum(Math.round((value * 0.6) / Math.max(1, creatureValue(getCreature(creature)))), 1, 999);
    let at: { x?: number; y?: number } = {};
    if (near) {
      const spot = nearestFreeTile(this.nav(null, 0), near.x, near.y, 6);
      if (!spot) return null;
      at = spot;
    }
    return this.spawnObject<MonsterObj>({ kind: 'monster', creature, count: n, ...at });
  }

  /**
   * Starts a sample battle for battle-view work: 'monster' (nearest monster to your first hero), 'hero' (the
   * rival scout), 'town' (nearest enemy/neutral garrison) or a creature id (spawns that monster next to you).
   * Returns the battle id, or null.
   */
  startSampleBattle(kind = 'monster'): string | null {
    this.task(() => {
      const hero = this.heroesOf(ME).find((h) => !armyIsEmpty(h.army));
      if (!hero || this.battle) return;
      if (kind === 'hero') {
        this.startBattle(hero, { type: 'hero', heroId: this.scoutId });
      } else if (kind === 'town') {
        const town = [...this.objects.values()]
          .filter((o): o is TownObj => o.kind === 'town' && o.owner !== ME && !o.startSite && !armyIsEmpty(o.garrison))
          .sort((a, b) => dist2(a, hero) - dist2(b, hero))[0];
        if (town) this.startBattle(hero, { type: 'garrison', townId: town.id });
      } else if (isCreatureId(kind)) {
        const m = this.spawnMonster(kind);
        this.flush(); // the monster appears on the map before the battle opens
        if (m) this.startBattle(hero, { type: 'monster', objId: m.id });
      } else {
        const m = [...this.objects.values()]
          .filter((o): o is MonsterObj => o.kind === 'monster')
          .sort((a, b) => dist2(a, hero) - dist2(b, hero))[0];
        if (m) this.startBattle(hero, { type: 'monster', objId: m.id });
      }
    });
    return this.battle?.state.id ?? null;
  }
}

// =============================================================================
// OfflineNet: the Net replacement
// =============================================================================

export class OfflineNet extends Net {
  readonly server: OfflineServer;
  private readonly target: Store;
  private readonly latencyMs: number;
  private readonly autoLogin: boolean;
  private online = false;
  private pending: C2S[] = [];
  private ready = false;
  private readyCallbacks: (() => void)[] = [];

  constructor(store: Store, server: OfflineServer, opts: { latencyMs: number; autoLogin: boolean }) {
    super(store);
    this.target = store;
    this.server = server;
    this.latencyMs = opts.latencyMs;
    this.autoLogin = opts.autoLogin;
    server.onInitialState = () => {
      if (this.ready) return;
      this.ready = true;
      const cbs = this.readyCallbacks;
      this.readyCallbacks = [];
      for (const cb of cbs) {
        try {
          cb();
        } catch (e) {
          console.error('[offline] ready callback failed', e);
        }
      }
    };
  }

  override url(): string {
    return 'offline://local';
  }

  /** "Connects" after the simulated latency; logs in automatically unless created with login mode. */
  override connect(): void {
    if (this.online) return;
    setTimeout(() => {
      if (this.online) return;
      this.online = true;
      this.target.setConnected(true);
      this.server.start((m) => this.deliver(m));
      if (this.autoLogin) this.server.sendInitialState();
      const queued = this.pending;
      this.pending = [];
      for (const m of queued) this.server.handle(m);
    }, this.latencyMs);
  }

  override close(): void {
    this.online = false;
    this.server.stop();
    this.target.setConnected(false);
  }

  override send(msg: C2S): void {
    let copy: C2S;
    try {
      copy = JSON.parse(JSON.stringify(msg)) as C2S;
    } catch (e) {
      console.error('[offline] message is not JSON-serializable', msg, e);
      return;
    }
    if (!this.online) {
      if (copy.t !== 'ping' && copy.t !== 'resume') this.pending.push(copy);
      return;
    }
    setTimeout(() => {
      if (this.online) this.server.handle(copy);
    }, this.latencyMs);
  }

  /** Runs cb once the first complete initial state has been applied to the store. */
  whenReady(cb: () => void): void {
    if (this.ready) cb();
    else this.readyCallbacks.push(cb);
  }

  /** Simulates a dropped connection for `ms`, then reconnects and resumes (full initial state again). */
  simulateDisconnect(ms = 3000): void {
    if (!this.online) return;
    this.close();
    setTimeout(() => {
      this.online = true;
      this.target.setConnected(true);
      this.server.start((m) => this.deliver(m));
      this.server.sendInitialState();
      // like the real Net, orders given while offline go out once the connection is back
      const queued = this.pending;
      this.pending = [];
      for (const m of queued) this.server.handle(m);
    }, ms);
  }

  private deliver(msg: S2C): void {
    if (!this.online) return;
    const m = JSON.parse(JSON.stringify(msg)) as S2C;
    // Keep any real-server session token: the offline token must not replace it in localStorage.
    const prevToken = this.target.token;
    this.onMessage?.(m);
    this.target.apply(m);
    if (m.t === 'authOk') this.target.setToken(prevToken);
  }
}

/** Creates the offline simulation and its Net replacement. Missing options default from the URL query. */
export function createOfflineGame(store: Store, opts: OfflineOptions = {}): OfflineNet {
  const url = typeof location !== 'undefined' ? offlineOptionsFromUrl(location.search) : {};
  const pick = <K extends keyof OfflineOptions>(k: K): OfflineOptions[K] => (opts[k] !== undefined ? opts[k] : url[k]);
  const resolved: ResolvedOptions = {
    seed: Math.floor(Math.abs(pick('seed') ?? 1234)) >>> 0,
    faction: pick('faction') ?? 'dominion',
    dayLengthMs: clampNum(Math.floor(pick('dayLengthMs') ?? 60_000), 1000, 24 * 3600 * 1000),
    size: clampNum(Math.floor(pick('size') ?? 64), 64, 192),
    ally: pick('ally') === true,
    wander: pick('wander') === true,
    rich: pick('rich') === true,
    explore: pick('explore') === true,
    xp: Math.max(0, pick('xp') ?? 0),
    build: pick('build') ?? [],
    army: pick('army') ?? 'default',
    spells: pick('spells') ?? 'default',
    artifacts: pick('artifacts') === true,
    turnMs: clampNum(Math.floor(pick('turnMs') ?? 0), 0, 3600_000),
  };
  const server = new OfflineServer(resolved);
  return new OfflineNet(store, server, {
    latencyMs: clampNum(Math.floor(pick('latencyMs') ?? 20), 0, 10_000),
    autoLogin: pick('login') !== true,
  });
}
