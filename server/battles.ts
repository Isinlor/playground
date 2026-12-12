// =============================================================================
// Battle manager (agent: server-battles). SPEC 2.8 "Turn control"; BattleApi in server/types.ts.
//
// Lifecycle
//   start(p)   validates the encounter again (the adventure layer checks first, this module never trusts
//              it), builds both sides (hero + army; neutral monsters split into stacks; a garrison with
//              its fort defense bonus), creates the BattleState (shared/battle/engine.ts), stores it in
//              world.battles + world.battleMeta, marks the heroes inBattle, lets the AI play the auto
//              sides up to the first human turn, sends {t:'battle'} to the human participants and an
//              'attacked' event to the defending player. Returns the battle id (null = not started; the
//              attacker gets a notice saying why).
//   handle()   a participant's battle action: 'auto' toggles AI control of their side; anything else is
//              validated by the engine and applied. Then the auto sides play, the turn timer is updated
//              and every human participant gets the new state + all events since the previous message.
//   tick(now)  turn control: battles with two human, non-auto sides give the active unit
//              config.turnTimeMs (timeout: the AI plays that unit; two timeouts in a row: the side goes
//              auto); otherwise a human side without input for config.pveIdleAutoMs goes auto.
//   finish     battleOutcome -> battle records removed, heroes released, hero mana written back (only
//              the mana spent in battle, so a daily regeneration during the battle is kept) ->
//              applyOutcome (server/battleResults.ts: armies, xp, captures, respawns, summaries).
//
// Battles are part of the persisted world, so they survive restarts. The per-process bookkeeping
// (timeout counters, starting mana) is rebuilt lazily on first contact (tick / handle / reconnect), and
// turn timers then start over: downtime never counts against a player.
//
// A player commands at most one battle at a time: an attack (or switching Auto off) is refused while the
// player commands another battle, and a defender who is offline or busy elsewhere is played by the AI
// (the 'auto' flag, which they can switch off). A player's client shows one battle, its "focus": the
// battle they command, else the one their client already shows (they may watch it play out on auto),
// else the most recently started one they take part in. Updates of other battles are not sent to them;
// when a battle ends, a participant who still takes part in another battle is sent that one.
//
// Robustness: every entry point catches everything. An engine/AI exception, a malformed persisted
// battle or a runaway AI loop aborts the battle safely: the defender holds, the attacker withdraws with
// its army, nobody gains or loses anything else. Actions on finished battles are rejected and a battle
// is never finished twice.
//
// Security: actions are validated by the engine against the server's own state. The state sent to
// clients hides the PRNG state and seed (they would reveal future luck/morale/damage rolls); the seed is
// replaced by a stable value derived from the battle id (clients use it for scenery only).
// =============================================================================
import type { C2S } from '../shared/protocol';
import type {
  Army, BattleAction, BattleEvent, BattleKind, BattleOutcome, BattleState, BattleSummary, Hero, TerrainId,
} from '../shared/types';
import { TERRAIN_IDS } from '../shared/types';
import { FORT_DEFENSE_BONUS } from '../shared/constants';
import { getCreature } from '../shared/data/creatures';
import { chebyshev } from '../shared/grid';
import { hashSeed } from '../shared/rng';
import {
  armyIsEmpty, emptyArmy, heroToBattleHero, isCreatureId, normalizeArmy, splitMonsterStacks, townLevel,
} from '../shared/rules';
import { activeUnit, applyAction, battleOutcome, createBattle, validateAction, type SideInit } from '../shared/battle/engine';
import { chooseAIAction } from '../shared/battle/ai';
import type { BattleApi, BattleDefender, BattleMeta, PlayerState, ServerContext, StartBattleParams } from './types';
import { applyOutcome, areAllied, battleLog, getOwn, isProtected } from './battleResults';

/** Upper bound of AI actions in one uninterrupted AI run (a whole AI-vs-AI battle needs < 3000). */
export const MAX_AI_STEPS = 20_000;
/** AI actions taken for one timed-out activation (at most a cast plus an action; the rest is slack). */
const MAX_ACTIVATION_STEPS = 6;
/** Consecutive turn timeouts after which a side is switched to auto (SPEC 2.8). */
export const TIMEOUTS_BEFORE_AUTO = 2;

export const TIMEOUT_AUTO_TEXT = 'You ran out of time twice in a row, so the battle continues on auto. Switch Auto off to take command again.';
export const IDLE_AUTO_TEXT = 'You gave no orders for a while, so the battle continues on auto. Switch Auto off to take command again.';

type Side = 0 | 1;
const SIDES: readonly Side[] = [0, 1];
type BattleActionMsg = Extract<C2S, { t: 'battleAction' }>;

/** A battle as one participant sees it. */
interface Focus {
  id: string;
  state: BattleState;
  side: Side;
}

/** Per-process bookkeeping of a battle (rebuilt lazily after a restart). */
interface Runtime {
  /** Consecutive turn timeouts per side. */
  timeouts: [number, number];
  /** Battle mana of each side's hero when the battle started (null: unknown, e.g. resumed after a restart). */
  startMana: [number | null, number | null];
}

/** The defending side of a planned battle. */
interface DefenderPlan {
  kind: BattleKind;
  defender: BattleDefender;
  hero: Hero | null;
  /** Player who gets the 'attacked' event. */
  player: PlayerState | null;
  /** What is attacked, as the defending player reads it ("your hero Brynn"). */
  label: string;
  side: SideInit;
}

interface Plan extends DefenderPlan {
  attacker: Hero;
  attackerPlayer: PlayerState;
  attackerSide: SideInit;
}

function isRecord(v: unknown): v is Record<string, unknown> {
  return typeof v === 'object' && v !== null && !Array.isArray(v);
}

/** True when a (possibly persisted) battle record has the structure this module relies on. */
function usable(state: unknown): state is BattleState {
  if (!isRecord(state)) return false;
  const s = state as Partial<BattleState>;
  return typeof s.id === 'string' && Array.isArray(s.units) && Array.isArray(s.sides) && s.sides.length === 2
    && s.sides.every((side) => isRecord(side));
}

function sideOf(state: BattleState, playerId: string): Side | null {
  if (state.sides[0].playerId === playerId) return 0;
  if (state.sides[1].playerId === playerId) return 1;
  return null;
}

function pushAll(target: BattleEvent[], items: readonly BattleEvent[]): void {
  for (const e of items) target.push(e);
}

function startsTurn(events: readonly BattleEvent[]): boolean {
  return events.some((e) => e.type === 'turn');
}

export function createBattles(ctx: ServerContext): BattleApi {
  const runtime = new Map<string, Runtime>();
  const finishing = new Set<string>();
  /** Player id -> id of the battle their client was last sent (see focusOf). */
  const shown = new Map<string, string>();
  const log = battleLog(ctx);

  // ----- Small helpers ---------------------------------------------------------------------------

  function notice(playerId: string, text: string, kind: 'info' | 'good' | 'bad' = 'info'): void {
    ctx.hub.sendTo(playerId, { t: 'notice', text, kind });
  }

  function sendError(playerId: string, error: string): void {
    ctx.hub.sendTo(playerId, { t: 'error', error });
  }

  /** Ongoing (active, well-formed) battles with their ids. */
  function activeBattles(): [string, BattleState][] {
    const out: [string, BattleState][] = [];
    for (const [id, state] of Object.entries(ctx.world.battles)) if (usable(state) && state.status === 'active') out.push([id, state]);
    return out;
  }

  /** True when the player is a human, non-auto side of an ongoing battle (other than `exceptId`). */
  function commandsBattle(playerId: string, exceptId: string | null = null): boolean {
    for (const [id, state] of activeBattles()) {
      if (id === exceptId) continue;
      const side = sideOf(state, playerId);
      if (side !== null && !state.sides[side].auto) return true;
    }
    return false;
  }

  /** A player can command a new battle: online and not commanding another one. */
  function canCommand(playerId: string): boolean {
    return ctx.hub.isOnline(playerId) && !commandsBattle(playerId);
  }

  /**
   * The battle a player's client shows: the one they command (there is at most one), else the one they
   * were last sent while it lasts (they may be watching it play out on auto), else the most recently
   * started one they take part in.
   */
  function focusOf(playerId: string): Focus | null {
    const shownId = shown.get(playerId);
    let commanded: Focus | null = null;
    let current: Focus | null = null;
    let latest: Focus | null = null;
    let latestAt = -Infinity;
    for (const [id, state] of activeBattles()) {
      const side = sideOf(state, playerId);
      if (side === null) continue;
      const f: Focus = { id, state, side };
      if (!state.sides[side].auto && !commanded) commanded = f;
      if (id === shownId) current = f;
      const startedAt = getOwn(ctx.world.battleMeta, id)?.startedAt ?? 0;
      if (!latest || startedAt > latestAt) {
        latest = f;
        latestAt = startedAt;
      }
    }
    return commanded ?? current ?? latest;
  }

  /** Sends a battle's state to one player (and remembers that their client shows this battle). */
  function sendBattle(playerId: string, id: string, view: BattleState, side: Side, events: BattleEvent[]): void {
    shown.set(playerId, id);
    ctx.hub.sendTo(playerId, { t: 'battle', battle: view, side, events });
  }

  /** True if a monster group / town garrison is already fighting. */
  function targetBusy(type: 'monster' | 'garrison', id: string): boolean {
    for (const meta of Object.values(ctx.world.battleMeta)) {
      const d = meta?.defender;
      if (type === 'monster' && d?.type === 'monster' && d.objId === id) return true;
      if (type === 'garrison' && d?.type === 'garrison' && d.townId === id) return true;
    }
    return false;
  }

  /** Turn timers apply when both sides are human and neither is played by the AI. */
  function needsDeadline(state: BattleState): boolean {
    return state.status === 'active' && state.sides.every((s) => s.playerId !== null && !s.auto);
  }

  function ensureRuntime(id: string, state: BattleState, meta: BattleMeta, now: number): Runtime {
    let rt = runtime.get(id);
    if (rt) return rt;
    // First contact since this process started (server restart): the timers start over now.
    rt = { timeouts: [0, 0], startMana: [null, null] };
    runtime.set(id, rt);
    state.turnDeadline = needsDeadline(state) ? now + ctx.config.turnTimeMs : null;
    meta.lastActionAt = now;
    return rt;
  }

  /** The state as sent to clients: no PRNG state, and a seed that reveals nothing about the rolls. */
  function clientView(state: BattleState): BattleState {
    return { ...state, rng: 0, seed: hashSeed('battle-view', state.id) };
  }

  /**
   * Sends the state + events to every online human participant whose focus this battle is (or whose
   * client shows it: the final state of a battle that just ended).
   */
  function broadcast(id: string, state: BattleState, events: BattleEvent[]): void {
    let view: BattleState | null = null;
    for (const side of SIDES) {
      const pid = state.sides[side].playerId;
      if (pid === null || !ctx.hub.isOnline(pid)) continue;
      const focus = focusOf(pid);
      if (focus && focus.id !== id && shown.get(pid) !== id) continue; // the player is looking at another battle
      view ??= clientView(state);
      sendBattle(pid, id, view, side, events);
    }
  }

  // ----- Turn flow --------------------------------------------------------------------------------

  /** Plays every consecutive turn of auto sides (stops at a human turn or the end). */
  function runAI(state: BattleState, events: BattleEvent[]): void {
    for (let steps = 0; state.status === 'active'; steps++) {
      const unit = activeUnit(state);
      if (!unit) throw new Error('the battle has no active unit');
      const side = unit.side;
      if (!state.sides[side].auto) return;
      if (steps >= MAX_AI_STEPS) throw new Error(`the AI was still playing after ${MAX_AI_STEPS} actions`);
      pushAll(events, applyAction(state, side, chooseAIAction(state, side)));
    }
  }

  /** A human turn timed out: the AI plays the active unit's activation (a cast does not end it). */
  function playTimedOutTurn(state: BattleState, side: Side, events: BattleEvent[]): void {
    for (let i = 0; i < MAX_ACTIVATION_STEPS && state.status === 'active'; i++) {
      const unit = activeUnit(state);
      if (!unit || unit.side !== side) return;
      const evs = applyAction(state, side, chooseAIAction(state, side));
      pushAll(events, evs);
      if (startsTurn(evs)) return; // the next activation has begun
    }
  }

  /** A fresh timer for every new activation of a timed battle; no timer otherwise. */
  function updateDeadline(state: BattleState, events: readonly BattleEvent[], now: number): void {
    if (!needsDeadline(state)) {
      state.turnDeadline = null;
      return;
    }
    if (state.turnDeadline === null || startsTurn(events)) state.turnDeadline = now + ctx.config.turnTimeMs;
  }

  /** After any change: auto sides play, the timer is updated, participants are told, the end is handled. */
  function progress(id: string, state: BattleState, events: BattleEvent[], now: number): void {
    runAI(state, events);
    updateDeadline(state, events, now);
    broadcast(id, state, events);
    if (state.status !== 'active') finish(id);
  }

  function switchToAuto(state: BattleState, side: Side, text: string): void {
    state.sides[side].auto = true;
    const pid = state.sides[side].playerId;
    if (pid !== null) notice(pid, text, 'info');
  }

  // ----- Ending -----------------------------------------------------------------------------------

  /** Marks a battle finished as a defender win (the attacker withdraws). */
  function forceEnd(state: BattleState): void {
    state.status = 'finished';
    state.winner = 1;
    state.retreated = state.sides?.[0]?.hero ? 0 : null;
    state.active = null;
    state.queue = [];
    state.turnDeadline = null;
  }

  /** Outcome of an aborted battle: nobody loses anything (armies as they were before the battle). */
  function safeOutcome(meta: BattleMeta): BattleOutcome {
    const world = ctx.world;
    const attacker = getOwn(world.heroes, meta.attackerHeroId);
    const survivors: [Army, Army] = [attacker ? normalizeArmy(attacker.army) : emptyArmy(), emptyArmy()];
    const def = meta.defender;
    if (def?.type === 'hero') {
      const hero = getOwn(world.heroes, def.heroId);
      if (hero) survivors[1] = normalizeArmy(hero.army);
    } else if (def?.type === 'garrison') {
      const town = getOwn(world.objects, def.townId);
      if (town && town.kind === 'town') survivors[1] = normalizeArmy(town.garrison);
    } else if (def?.type === 'monster') {
      const monster = getOwn(world.objects, def.objId);
      if (monster && monster.kind === 'monster') survivors[1] = splitMonsterStacks(monster.creature, monster.count);
    }
    return { winner: 1, retreated: 0, survivors, losses: [[], []], killedHp: [0, 0] };
  }

  /** Mana spent in battle comes off the world hero (keeps regeneration that happened meanwhile). */
  function writeBackMana(state: BattleState, rt: Runtime | undefined): void {
    for (const side of SIDES) {
      const bh = state.sides[side]?.hero;
      if (!bh) continue;
      const hero = getOwn(ctx.world.heroes, bh.id);
      const end = bh.mana;
      if (!hero || typeof end !== 'number' || !Number.isFinite(end) || end < 0) continue;
      const start = rt ? rt.startMana[side] : null;
      if (start !== null && Number.isFinite(hero.mana)) hero.mana = Math.max(0, Math.round(hero.mana - Math.max(0, start - end)));
      else hero.mana = Math.floor(end);
    }
  }

  /**
   * battleOver for a battle that is dropped without an outcome (malformed record), so the participants'
   * clients close it. Uses whatever the record and its meta still tell about the sides.
   */
  function sendCalledOff(id: string, state: unknown, meta: BattleMeta | undefined): void {
    try {
      const s = isRecord(state) ? (state as Partial<BattleState>) : null;
      const sides = Array.isArray(s?.sides) && s.sides.length === 2 ? s.sides : null;
      const sideRec = (side: Side): Record<string, unknown> | null => {
        const rec: unknown = sides?.[side];
        return isRecord(rec) ? rec : null;
      };
      const text = (v: unknown): string | null => (typeof v === 'string' && v.length > 0 ? v.slice(0, 64) : null);
      const pids: [string | null, string | null] = [text(sideRec(0)?.playerId), text(sideRec(1)?.playerId)];
      if (meta) {
        pids[0] ??= text(meta.attackerPlayerId);
        const def: unknown = meta.defender;
        if (isRecord(def) && (def.type === 'hero' || def.type === 'garrison')) pids[1] ??= text(def.playerId);
      }
      const kindOf = (v: unknown): BattleKind | null => (v === 'monster' || v === 'hero' || v === 'town' ? v : null);
      const kind = kindOf(s?.kind) ?? kindOf(meta?.kind) ?? 'monster';
      const info = (side: Side): BattleSummary['sides'][number] => {
        const rec = sideRec(side);
        const hero: unknown = rec?.hero;
        return { name: text(rec?.name) ?? (side === 0 ? 'Attacker' : 'Defender'), heroName: isRecord(hero) ? text(hero.name) : null, losses: [] };
      };
      for (const side of SIDES) {
        const pid = pids[side];
        if (pid === null || (side === 1 && pid === pids[0])) continue;
        ctx.hub.sendTo(pid, {
          t: 'battleOver',
          summary: {
            battleId: id, kind, winner: 1, retreated: null, yourSide: side, sides: [info(0), info(1)],
            xpGained: 0, raised: null, text: 'The battle was called off.',
          },
        });
      }
    } catch (e) {
      log.error(`[battles] could not notify the participants of battle ${id}`, e);
    }
  }

  /**
   * After battle `endedId` ended: a participant whose client was showing it and who still takes part in
   * another battle gets that battle's current state. (A battle started by the outcome itself has already
   * been sent, which changed what their client shows.)
   */
  function refocus(endedId: string, playerIds: readonly (string | null)[]): void {
    for (const pid of new Set(playerIds)) {
      if (typeof pid !== 'string' || shown.get(pid) !== endedId || !ctx.hub.isOnline(pid)) continue;
      const focus = focusOf(pid);
      if (focus) sendBattle(pid, focus.id, clientView(focus.state), focus.side, []);
    }
  }

  /** Removes every trace of a battle without applying an outcome (orphans, failures while finishing). */
  function dropBattle(id: string): void {
    try {
      const world = ctx.world;
      if (getOwn(world.battles, id)) delete world.battles[id];
      if (getOwn(world.battleMeta, id)) delete world.battleMeta[id];
      runtime.delete(id);
      for (const hero of Object.values(world.heroes)) if (hero.inBattle === id) hero.inBattle = null;
      ctx.markDirty();
    } catch (e) {
      log.error(`[battles] could not drop battle ${id}`, e);
    }
  }

  /**
   * Ends a battle: outcome (or the forced one), records removed (no double finish, and follow-up battles
   * started by the outcome see free heroes), mana written back, then the outcome applied.
   */
  function finish(id: string, forced?: BattleOutcome): void {
    if (finishing.has(id)) return;
    const state = getOwn(ctx.world.battles, id);
    const meta = getOwn(ctx.world.battleMeta, id);
    if (!state || !meta || !usable(state)) {
      sendCalledOff(id, state, meta);
      dropBattle(id);
      return;
    }
    finishing.add(id);
    try {
      let outcome = forced ?? null;
      let aborted = forced !== undefined;
      if (!outcome) {
        try {
          outcome = battleOutcome(state);
        } catch (e) {
          log.error(`[battles] battle ${id}: no usable outcome, the battle is aborted`, e);
          forceEnd(state);
          outcome = safeOutcome(meta);
          aborted = true;
        }
      }
      const rt = runtime.get(id);
      delete ctx.world.battles[id];
      delete ctx.world.battleMeta[id];
      runtime.delete(id);
      writeBackMana(state, rt);
      applyOutcome(ctx, meta, state, outcome, { aborted });
      refocus(id, [state.sides[0]?.playerId ?? null, state.sides[1]?.playerId ?? null]);
    } catch (e) {
      log.error(`[battles] battle ${id}: finishing failed`, e);
      dropBattle(id);
    } finally {
      finishing.delete(id);
      ctx.markDirty();
    }
  }

  /** Internal error: the battle ends safely (defender holds, attacker withdraws, nothing else changes). */
  function abort(id: string, error: unknown): void {
    log.error(`[battles] battle ${id}: internal error, the battle is aborted`, error);
    try {
      const state = getOwn(ctx.world.battles, id);
      const meta = getOwn(ctx.world.battleMeta, id);
      if (!state || !meta || !usable(state)) {
        sendCalledOff(id, state, meta);
        dropBattle(id);
        return;
      }
      forceEnd(state);
      finish(id, safeOutcome(meta));
    } catch (e) {
      log.error(`[battles] battle ${id}: aborting failed`, e);
      dropBattle(id);
    }
  }

  // ----- Starting ---------------------------------------------------------------------------------

  function planMonster(hero: Hero, objId: string): DefenderPlan | string {
    const m = getOwn(ctx.world.objects, objId);
    if (!m || m.kind !== 'monster' || !isCreatureId(m.creature) || !(m.count >= 1)) return 'Those creatures are gone';
    if (targetBusy('monster', m.id)) return 'Those creatures are already fighting someone';
    if (chebyshev(hero.x, hero.y, m.x, m.y) > 1) return 'Those creatures are out of reach';
    const creature = getCreature(m.creature);
    return {
      kind: 'monster', defender: { type: 'monster', objId: m.id }, hero: null, player: null, label: creature.plural,
      side: { playerId: null, name: creature.plural, color: -1, hero: null, army: splitMonsterStacks(m.creature, m.count), auto: true },
    };
  }

  function planHero(hero: Hero, attacker: PlayerState, heroId: string): DefenderPlan | string {
    const d = getOwn(ctx.world.heroes, heroId);
    const owner = d ? getOwn(ctx.world.players, d.owner) : undefined;
    if (!d || !owner || d.id === hero.id) return 'That hero is gone';
    if (owner.id === attacker.id) return 'You cannot attack your own hero';
    if (areAllied(attacker, owner)) return 'Allies cannot fight each other';
    if (isProtected(ctx, owner)) return `${owner.name} is still under newcomer protection`;
    if (d.inBattle !== null) return `${d.name} is already in battle`;
    if (chebyshev(hero.x, hero.y, d.x, d.y) > 1) return `${d.name} is out of reach`;
    const army = normalizeArmy(d.army);
    if (armyIsEmpty(army)) return `${d.name} has no army to fight`;
    return {
      kind: 'hero', defender: { type: 'hero', heroId: d.id, playerId: owner.id }, hero: d, player: owner, label: `your hero ${d.name}`,
      side: { playerId: owner.id, name: owner.name, color: owner.color, hero: heroToBattleHero(d), army, auto: !canCommand(owner.id) },
    };
  }

  function planGarrison(hero: Hero, attacker: PlayerState, townId: string): DefenderPlan | string {
    const t = getOwn(ctx.world.objects, townId);
    if (!t || t.kind !== 'town') return 'That town is gone';
    if (t.owner === attacker.id) return 'You cannot attack your own town';
    if (t.owner === null && t.startSite) return `${t.name} is reserved for new players`;
    const owner = t.owner !== null ? getOwn(ctx.world.players, t.owner) ?? null : null;
    if (owner && areAllied(attacker, owner)) return 'Allies cannot fight each other';
    if (owner && isProtected(ctx, owner)) return `${owner.name} is still under newcomer protection`;
    if (targetBusy('garrison', t.id)) return `${t.name} is already under siege`;
    if (chebyshev(hero.x, hero.y, t.x, t.y) > 1) return `${t.name} is out of reach`;
    const army = normalizeArmy(t.garrison);
    if (armyIsEmpty(army)) return `${t.name} has no garrison to fight`;
    return {
      kind: 'town', defender: { type: 'garrison', townId: t.id, playerId: owner ? owner.id : null }, hero: null, player: owner,
      label: `your town ${t.name}`,
      side: {
        playerId: owner ? owner.id : null, name: t.name, color: owner ? owner.color : -1, hero: null, army,
        auto: owner === null || !canCommand(owner.id), defenseBonus: FORT_DEFENSE_BONUS[townLevel(t, 'fort')] ?? 0,
      },
    };
  }

  /** Validates an encounter and builds both sides; a string is the reason it cannot start. */
  function plan(p: StartBattleParams): Plan | string {
    const hero = getOwn(ctx.world.heroes, p?.attackerHeroId);
    const player = hero ? getOwn(ctx.world.players, hero.owner) : undefined;
    if (!hero || !player) return 'Unknown hero';
    if (hero.inBattle !== null) return `${hero.name} is already in battle`;
    const army = normalizeArmy(hero.army);
    if (armyIsEmpty(army)) return `${hero.name} needs an army to fight`;
    if (commandsBattle(player.id)) return 'You are already commanding another battle';
    const def: unknown = p.defender;
    if (!isRecord(def)) return 'Invalid battle target';
    let planned: DefenderPlan | string;
    if (def.type === 'monster') planned = planMonster(hero, def.objId as string);
    else if (def.type === 'hero') planned = planHero(hero, player, def.heroId as string);
    else if (def.type === 'garrison') planned = planGarrison(hero, player, def.townId as string);
    else planned = 'Invalid battle target';
    if (typeof planned === 'string') return planned;
    return {
      ...planned,
      attacker: hero,
      attackerPlayer: player,
      attackerSide: {
        playerId: player.id, name: player.name, color: player.color, hero: heroToBattleHero(hero), army,
        auto: !ctx.hub.isOnline(player.id),
      },
    };
  }

  /** Terrain of the battlefield: the map terrain under the attacker (water -> grass). */
  function terrainAt(x: number, y: number): TerrainId {
    const map = ctx.world.map;
    const terrain = TERRAIN_IDS[map.terrain.charCodeAt(y * map.width + x) - 48];
    return terrain && terrain !== 'water' ? terrain : 'grass';
  }

  function startBattle(p: StartBattleParams): string | null {
    const planned = plan(p);
    if (typeof planned === 'string') {
      const hero = getOwn(ctx.world.heroes, p?.attackerHeroId);
      if (hero) notice(hero.owner, planned, 'bad');
      return null;
    }
    const { attacker, attackerPlayer } = planned;
    const id = ctx.newId('b');
    const now = ctx.now();
    const { state, events } = createBattle({
      id, kind: planned.kind, seed: Math.floor(ctx.rng.next() * 0x1_0000_0000) >>> 0,
      terrain: terrainAt(attacker.x, attacker.y), attacker: planned.attackerSide, defender: planned.side,
    });
    if (state.status !== 'active') {
      notice(attackerPlayer.id, 'There is nothing to fight here', 'bad');
      return null;
    }
    const meta: BattleMeta = {
      battleId: id, kind: planned.kind, attackerHeroId: attacker.id, attackerPlayerId: attackerPlayer.id,
      defender: planned.defender, x: attacker.x, y: attacker.y, startedAt: now, lastActionAt: now,
    };
    // Registration (cannot fail): from here on the battle exists and every failure ends it safely.
    ctx.world.battles[id] = state;
    ctx.world.battleMeta[id] = meta;
    attacker.inBattle = id;
    if (planned.hero) planned.hero.inBattle = id;
    runtime.set(id, { timeouts: [0, 0], startMana: [state.sides[0].hero?.mana ?? null, state.sides[1].hero?.mana ?? null] });
    ctx.markDirty();
    if (planned.player) {
      ctx.game.emitEvent(planned.player.id, {
        type: 'attacked', by: attackerPlayer.id, text: `${attackerPlayer.name}'s hero ${attacker.name} attacks ${planned.label}!`,
      });
    }
    try {
      progress(id, state, events, now);
    } catch (e) {
      abort(id, e);
    }
    return id;
  }

  // ----- Actions & timers -------------------------------------------------------------------------

  function handleAction(playerId: string, msg: BattleActionMsg): void {
    const id = typeof msg?.battleId === 'string' ? msg.battleId : '';
    const state = getOwn(ctx.world.battles, id);
    const meta = getOwn(ctx.world.battleMeta, id);
    if (!state || !meta || !usable(state)) return sendError(playerId, 'This battle is over');
    const side = sideOf(state, playerId);
    if (side === null) return sendError(playerId, 'You are not fighting in this battle');
    if (state.status !== 'active') return finish(id);
    const action: unknown = msg.action;
    if (!isRecord(action) || typeof action.type !== 'string') return sendError(playerId, 'Invalid battle action');
    const now = ctx.now();
    const rt = ensureRuntime(id, state, meta, now);
    const events: BattleEvent[] = [];
    if (action.type === 'auto') {
      if (typeof action.on !== 'boolean') return sendError(playerId, 'Invalid battle action');
      // One commanded battle per player: their client shows only that one.
      if (!action.on && commandsBattle(playerId, id)) return sendError(playerId, 'You are already commanding another battle');
      state.sides[side].auto = action.on;
    } else {
      try {
        const err = validateAction(state, side, action as unknown as BattleAction);
        if (err !== null) return sendError(playerId, err);
        pushAll(events, applyAction(state, side, action as unknown as BattleAction));
      } catch (e) {
        abort(id, e);
        return;
      }
    }
    rt.timeouts[side] = 0;
    meta.lastActionAt = now;
    try {
      progress(id, state, events, now);
    } catch (e) {
      abort(id, e);
    }
  }

  function tickBattle(id: string, now: number): void {
    const state = ctx.world.battles[id];
    const meta = getOwn(ctx.world.battleMeta, id);
    if (!meta || !usable(state)) {
      log.warn(`[battles] dropping malformed battle ${id}`);
      sendCalledOff(id, state, meta);
      dropBattle(id);
      return;
    }
    const rt = ensureRuntime(id, state, meta, now);
    if (state.status !== 'active') return finish(id);
    const unit = activeUnit(state);
    if (!unit) throw new Error('the battle has no active unit');
    const side = state.sides[unit.side];
    const events: BattleEvent[] = [];
    if (!side.auto) {
      if (needsDeadline(state)) {
        if (state.turnDeadline === null || !Number.isFinite(state.turnDeadline)) {
          state.turnDeadline = now + ctx.config.turnTimeMs;
          broadcast(id, state, []);
          return;
        }
        if (now < state.turnDeadline) return;
        playTimedOutTurn(state, unit.side, events);
        rt.timeouts[unit.side] += 1;
        if (rt.timeouts[unit.side] >= TIMEOUTS_BEFORE_AUTO) switchToAuto(state, unit.side, TIMEOUT_AUTO_TEXT);
      } else {
        state.turnDeadline = null;
        if (side.playerId !== null && now - meta.lastActionAt < ctx.config.pveIdleAutoMs) return;
        switchToAuto(state, unit.side, IDLE_AUTO_TEXT);
      }
    }
    progress(id, state, events, now);
  }

  /** Self-healing: bookkeeping of battles that no longer exist and heroes bound to them. */
  function sweep(): void {
    const world = ctx.world;
    for (const id of runtime.keys()) if (!getOwn(world.battles, id)) runtime.delete(id);
    for (const [pid, id] of shown) if (!getOwn(world.battles, id)) shown.delete(pid);
    for (const id of Object.keys(world.battleMeta)) {
      if (!getOwn(world.battles, id) && !finishing.has(id)) dropBattle(id);
    }
    for (const hero of Object.values(world.heroes)) {
      if (hero.inBattle !== null && !getOwn(world.battles, hero.inBattle) && !finishing.has(hero.inBattle)) {
        hero.inBattle = null;
        ctx.markDirty();
      }
    }
  }

  // ----- API ----------------------------------------------------------------------------------------

  return {
    start(p: StartBattleParams): string | null {
      try {
        return startBattle(p);
      } catch (e) {
        log.error('[battles] start failed', e);
        return null;
      }
    },

    handle(playerId: string, msg: BattleActionMsg): void {
      try {
        handleAction(playerId, msg);
      } catch (e) {
        log.error('[battles] handle failed', e);
        sendError(playerId, 'That battle action could not be processed');
      }
    },

    tick(now: number): void {
      if (!Number.isFinite(now)) return;
      for (const id of Object.keys(ctx.world.battles)) {
        if (finishing.has(id)) continue;
        try {
          tickBattle(id, now);
        } catch (e) {
          abort(id, e);
        }
      }
      try {
        sweep();
      } catch (e) {
        log.error('[battles] sweep failed', e);
      }
    },

    sendStateTo(playerId: string): void {
      try {
        const focus = focusOf(playerId);
        if (!focus) return;
        const meta = getOwn(ctx.world.battleMeta, focus.id);
        if (!meta) return;
        ensureRuntime(focus.id, focus.state, meta, ctx.now());
        sendBattle(playerId, focus.id, clientView(focus.state), focus.side, []);
      } catch (e) {
        log.error('[battles] sendStateTo failed', e);
      }
    },

    battleOf(playerId: string): string | null {
      try {
        return focusOf(playerId)?.id ?? null;
      } catch (e) {
        log.error('[battles] battleOf failed', e);
        return null;
      }
    },
  };
}
