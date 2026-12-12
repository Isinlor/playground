// =============================================================================
// Banners of Aethra — chat and alliances (agent: server-social), SPEC 2.9.
//
// Chat channels:
//   global    broadcast to every online player and kept in world.chat (the last CHAT_HISTORY messages)
//   alliance  delivered to the sender's online alliance members only (not persisted)
//   whisper   delivered to one online player (name matched case-insensitively), echoed to the sender
//   system    server announcements (systemMessage): broadcast and kept in the history
// Every message gets a unique, increasing id from world.nextChatId, so a client can drop the duplicates
// when sendInitial re-sends the history after a reconnect.
//
// Alliances: create / invite (leader only) / join (invited players only) / leave. Alliance.members is the
// roster in join order (the leader included) and PlayerState.allianceId mirrors it. A leaving leader hands
// over to the longest-standing member; the last member leaving disbands the alliance. Every change
// broadcasts the public alliance list and marks the world dirty (allies share vision and cannot fight).
//
// The client is never trusted: every field of every message is validated here, and no exception escapes
// a public method (bugs are logged and the player gets a generic error).
//
// The small helpers at the top (UserError, guard, RateLimiter, getOwn, cleanText, ...) are exported for
// server/market.ts and server/leaderboard.ts.
// =============================================================================
import type { C2S, S2C } from '../shared/protocol';
import { ALLIANCE_TAG_RE, MAX_CHAT_LEN } from '../shared/protocol';
import { CHAT_HISTORY } from '../shared/constants';
import type { Alliance, ChatChannel, ChatMessage } from '../shared/types';
import type { PlayerState, ServerContext, SocialApi, WorldState } from './types';

// ----- Tunables ----------------------------------------------------------------------------------

/** Chat rate limit (SPEC 2.9): a burst of 5 messages, then one more every 700 ms. */
export const CHAT_BURST = 5;
export const CHAT_REFILL_MS = 700;
/** Alliance changes are broadcast to every online player, so creating, inviting and joining are rate
 *  limited as well (only successful changes count; far above what normal play needs). Leaving is never
 *  limited: nobody gets stuck in an alliance, and leaves cannot outnumber creates + joins anyway. */
export const ALLIANCE_ACTION_BURST = 10;
export const ALLIANCE_ACTION_REFILL_MS = 500;
export const MAX_ALLIANCE_MEMBERS = 8;
export const ALLIANCE_NAME_MIN = 3;
export const ALLIANCE_NAME_MAX = 24;
/** Sender name of system announcements (channel 'system', from null). */
export const SYSTEM_SENDER = 'System';
/** Longest system announcement kept (they are server-generated but may embed player and town names). */
export const MAX_SYSTEM_LEN = 2 * MAX_CHAT_LEN;

const ALLIANCE_NAME_CHARS = /^[A-Za-z0-9 ]+$/;
const GENERIC_ERROR = 'Something went wrong. Please try again.';

// ----- Shared helpers (also used by market.ts and leaderboard.ts) -----------------------------------

/** A mistake in a player's request: reported to that player as an `error` message, never logged as a bug. */
export class UserError extends Error {}

/**
 * Runs one public entry point of a module so that nothing escapes: a UserError goes back to `playerId` as
 * an `error` message; anything else is a bug, logged with the module name (the player, if any, gets a
 * generic error).
 */
export function guard(ctx: ServerContext, module: string, what: string, playerId: string | null, fn: () => void): void {
  try {
    fn();
  } catch (err) {
    const userError = err instanceof UserError;
    if (!userError) console.error(`[${module}] ${what} failed:`, err);
    if (playerId === null) return;
    try {
      ctx.hub.sendTo(playerId, { t: 'error', error: userError ? err.message : GENERIC_ERROR });
    } catch (sendErr) {
      console.error(`[${module}] could not report an error to ${playerId}:`, sendErr);
    }
  }
}

/** Own-property lookup for records indexed by client-supplied keys ('constructor', '__proto__' are not ids). */
export function getOwn<T>(record: Record<string, T>, key: unknown): T | undefined {
  return typeof key === 'string' && Object.prototype.hasOwnProperty.call(record, key) ? record[key] : undefined;
}

/** A client message as a plain record whose fields still have to be validated one by one. */
export function asRecord(msg: unknown): Record<string, unknown> {
  if (typeof msg !== 'object' || msg === null || Array.isArray(msg)) throw new UserError('Malformed request.');
  return msg as Record<string, unknown>;
}

/** The authenticated player's record. Missing means session and world disagree: a server bug, not a user error. */
export function requirePlayer(world: WorldState, playerId: string): PlayerState {
  const player = getOwn(world.players, playerId);
  if (!player) throw new Error(`no player record for authenticated player ${String(playerId)}`);
  return player;
}

/** An id from ctx.newId that is not yet a key of `record` (guards against a reset id counter). */
export function freshId(ctx: ServerContext, record: Record<string, unknown>, prefix: string): string {
  for (let i = 0; i < 1000; i++) {
    const id = ctx.newId(prefix);
    if (!Object.prototype.hasOwnProperty.call(record, id)) return id;
  }
  throw new Error(`could not allocate a fresh '${prefix}' id`);
}

/** 1234567 -> "1,234,567" (locale independent). */
export function formatNumber(n: number): string {
  return String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ',');
}

/**
 * Per-key rate limiter: a token bucket of `burst` actions that refills one action every `intervalMs`.
 * Implemented as GCRA (one "theoretical arrival time" per key), which is exact in integer milliseconds.
 */
export class RateLimiter {
  private readonly burst: number;
  private readonly intervalMs: number;
  private readonly tat = new Map<string, number>();

  constructor(burst: number, intervalMs: number) {
    this.burst = burst;
    this.intervalMs = intervalMs;
  }

  /** Consumes one action of `key` and returns true, or returns false (consuming nothing) when limited. */
  take(key: string, now: number): boolean {
    const tat = this.arrival(key, now);
    if (tat - now > (this.burst - 1) * this.intervalMs) return false;
    this.tat.set(key, tat + this.intervalMs);
    return true;
  }

  /** Milliseconds until `key` may act again (0 = now). */
  retryAfter(key: string, now: number): number {
    return Math.max(0, this.arrival(key, now) - now - (this.burst - 1) * this.intervalMs);
  }

  /** Forgets `key` (or every key) whose bucket is full again. Pure memory hygiene: behavior is unchanged. */
  sweep(now: number, key?: string): void {
    const keys = key === undefined ? [...this.tat.keys()] : [key];
    for (const k of keys) {
      const tat = this.tat.get(k);
      if (tat !== undefined && tat <= now) this.tat.delete(k);
    }
  }

  /** Number of keys currently tracked (for tests and diagnostics). */
  get size(): number {
    return this.tat.size;
  }

  private arrival(key: string, now: number): number {
    const tat = this.tat.get(key);
    if (tat === undefined || tat < now) return now;
    // If the clock jumped backwards, cap the debt at one full bucket instead of locking the key out
    // until the clock catches up again. The cap is stored so that the debt then shrinks normally.
    const cap = now + this.burst * this.intervalMs;
    if (tat <= cap) return tat;
    this.tat.set(key, cap);
    return cap;
  }
}

const LINE_BREAKS = /[\t\n\v\f\r\u0085\u2028\u2029]/g;
/** C0/C1 controls, zero-width space, bidi marks / embeddings / overrides / isolates, invisible operators, BOM. */
const INVISIBLE = /[\u0000-\u001f\u007f-\u009f\u200b\u200e\u200f\u202a-\u202e\u2060-\u2064\u2066-\u2069\ufeff]/g;
const LONE_SURROGATE = /[\ud800-\udbff](?![\udc00-\udfff])|(?<![\ud800-\udbff])[\udc00-\udfff]/g;

/**
 * Display-safe single-line text: tabs and line breaks become spaces; control, bidi-override and invisible
 * formatting characters are removed (they could spoof or garble other players' chat lines); broken
 * surrogate pairs become U+FFFD; the result is trimmed.
 */
export function cleanText(raw: string): string {
  return raw.replace(LINE_BREAKS, ' ').replace(INVISIBLE, '').replace(LONE_SURROGATE, '\ufffd').trim();
}

/** Cuts `text` to at most `max` UTF-16 units (ellipsis included) without splitting a surrogate pair. */
export function truncate(text: string, max: number): string {
  if (text.length <= max) return text;
  let cut = text.slice(0, Math.max(0, max - 1));
  const last = cut.charCodeAt(cut.length - 1);
  if (last >= 0xd800 && last <= 0xdbff) cut = cut.slice(0, -1);
  return `${cut.trimEnd()}\u2026`;
}

/** A client-supplied name made safe to quote back in an error message. */
export function echo(input: unknown): string {
  return typeof input === 'string' ? truncate(cleanText(input), 24) : '';
}

/** Player by name, case-insensitively (names are unique ignoring case). A leading '@' is ignored. */
export function findPlayerByName(world: WorldState, raw: string): PlayerState | undefined {
  const lower = raw.trim().replace(/^@/, '').toLowerCase();
  if (!lower) return undefined;
  for (const p of Object.values(world.players)) {
    if (typeof p.name === 'string' && p.name.toLowerCase() === lower) return p;
  }
  return undefined;
}

// ----- Persisted-state repair -------------------------------------------------------------------------

/**
 * Restores the chat/alliance invariants of a loaded world (defensive: persisted data may come from an
 * older build or have been edited by hand). Alliance.members is the source of truth and
 * PlayerState.allianceId follows it; a player belongs to at most one alliance (the oldest wins); invites
 * only name existing players without an alliance; chat ids stay unique and increasing.
 * Returns the number of fixes and the players whose allianceId changed.
 */
export function repairSocialState(world: WorldState): { fixes: number; players: string[] } {
  let fixes = 0;
  const changedPlayers: string[] = [];
  if (typeof world.alliances !== 'object' || world.alliances === null) {
    world.alliances = {};
    fixes++;
  }
  if (!Array.isArray(world.chat)) {
    world.chat = [];
    fixes++;
  }
  const history = world.chat
    .filter((m) => typeof m === 'object' && m !== null && Number.isSafeInteger(m.id) && typeof m.text === 'string')
    .slice(-CHAT_HISTORY);
  if (history.length !== world.chat.length) {
    world.chat = history;
    fixes++;
  }
  let maxChatId = 0;
  for (const m of world.chat) if (m && Number.isSafeInteger(m.id) && m.id > maxChatId) maxChatId = m.id;
  if (!Number.isSafeInteger(world.nextChatId) || world.nextChatId <= maxChatId) {
    world.nextChatId = maxChatId + 1;
    fixes++;
  }

  const players = world.players;
  const isPlayer = (id: unknown): id is string => typeof id === 'string' && Object.prototype.hasOwnProperty.call(players, id);
  const roster = new Map<string, string>(); // player id -> alliance id
  const entries = Object.entries(world.alliances).sort(
    ([ka, a], [kb, b]) => (Number(a?.createdAt) || 0) - (Number(b?.createdAt) || 0) || (ka < kb ? -1 : ka > kb ? 1 : 0),
  );
  for (const [key, a] of entries) {
    if (typeof a !== 'object' || a === null || !Array.isArray(a.members) || typeof a.name !== 'string' || typeof a.tag !== 'string') {
      delete world.alliances[key];
      fixes++;
      continue;
    }
    if (a.id !== key) {
      a.id = key;
      fixes++;
    }
    const members = [...new Set(a.members)].filter((id) => isPlayer(id) && !roster.has(id));
    if (members.length === 0) {
      delete world.alliances[key];
      fixes++;
      continue;
    }
    if (members.length !== a.members.length) {
      a.members = members;
      fixes++;
    }
    for (const id of members) roster.set(id, key);
    if (!members.includes(a.leader)) {
      a.leader = members[0];
      fixes++;
    }
  }
  for (const a of Object.values(world.alliances)) {
    const invites = Array.isArray(a.invites) ? [...new Set(a.invites)].filter((id) => isPlayer(id) && !roster.has(id)) : [];
    if (!Array.isArray(a.invites) || invites.length !== a.invites.length) {
      a.invites = invites;
      fixes++;
    }
  }
  for (const p of Object.values(players)) {
    const allianceId = roster.get(p.id) ?? null;
    if (p.allianceId !== allianceId) {
      p.allianceId = allianceId;
      changedPlayers.push(p.id);
      fixes++;
    }
  }
  if (fixes > 0) console.warn(`[social] repaired ${fixes} inconsistencies in the persisted chat/alliance state`);
  return { fixes, players: changedPlayers };
}

// ----- Module -------------------------------------------------------------------------------------------

type NoticeKind = 'info' | 'good' | 'bad';

function allianceLabel(a: Pick<Alliance, 'name' | 'tag'>): string {
  return `${a.name} [${a.tag}]`;
}

function compareAlliances(a: Alliance, b: Alliance): number {
  return a.createdAt - b.createdAt || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0);
}

export function createSocial(ctx: ServerContext): SocialApi {
  const chatLimiter = new RateLimiter(CHAT_BURST, CHAT_REFILL_MS);
  const allianceLimiter = new RateLimiter(ALLIANCE_ACTION_BURST, ALLIANCE_ACTION_REFILL_MS);
  let checkedWorld: WorldState | null = null;

  /** ctx.world, with its persisted social state checked once per world object. */
  function currentWorld(): WorldState {
    const world = ctx.world;
    if (checkedWorld !== world) {
      const { fixes, players } = repairSocialState(world);
      checkedWorld = world;
      if (fixes > 0) {
        ctx.markDirty();
        for (const id of players) ctx.markPlayerDirty(id);
      }
    }
    return world;
  }

  function send(playerId: string, msg: S2C): void {
    ctx.hub.sendTo(playerId, msg);
  }

  function notice(playerId: string, text: string, kind: NoticeKind): void {
    send(playerId, { t: 'notice', text, kind });
  }

  /** Notice to the online members of `alliance`, except `skip`. */
  function noticeMembers(alliance: Alliance, text: string, kind: NoticeKind, skip: string | null): void {
    for (const id of alliance.members) if (id !== skip && ctx.hub.isOnline(id)) notice(id, text, kind);
  }

  // ----- chat -----

  function nextChatId(world: WorldState): number {
    if (!Number.isSafeInteger(world.nextChatId) || world.nextChatId < 1) world.nextChatId = 1;
    return world.nextChatId++;
  }

  function newMessage(world: WorldState, channel: ChatChannel, from: PlayerState | null, text: string): ChatMessage {
    return {
      id: nextChatId(world),
      channel,
      from: from ? from.id : null,
      fromName: from ? from.name : SYSTEM_SENDER,
      text,
      ts: ctx.now(),
    };
  }

  /** Appends to the persisted history (global and system messages only), keeping the last CHAT_HISTORY. */
  function remember(world: WorldState, message: ChatMessage): void {
    world.chat.push(message);
    if (world.chat.length > CHAT_HISTORY) world.chat.splice(0, world.chat.length - CHAT_HISTORY);
  }

  function chatText(raw: unknown): string {
    if (typeof raw !== 'string') throw new UserError('The message text is missing.');
    const text = cleanText(raw);
    if (text.length === 0) throw new UserError('You cannot send an empty message.');
    if (text.length > MAX_CHAT_LEN) throw new UserError(`That message is too long (at most ${MAX_CHAT_LEN} characters).`);
    return text;
  }

  function whisperTarget(world: WorldState, sender: PlayerState, to: unknown): PlayerState {
    const name = typeof to === 'string' ? to.trim() : '';
    if (!name) throw new UserError('Choose a player to whisper to.');
    const target = findPlayerByName(world, name);
    if (!target) throw new UserError(`There is no player named "${echo(name)}".`);
    if (target.id === sender.id) throw new UserError('You cannot whisper to yourself.');
    if (!ctx.hub.isOnline(target.id)) throw new UserError(`${target.name} is not online.`);
    return target;
  }

  function takeChatToken(player: PlayerState): void {
    if (!chatLimiter.take(player.id, ctx.now())) {
      throw new UserError('You are sending messages too fast. Please wait a moment.');
    }
  }

  function chat(world: WorldState, player: PlayerState, msg: Record<string, unknown>): void {
    const channel = msg.channel;
    if (channel !== 'global' && channel !== 'alliance' && channel !== 'whisper') {
      throw new UserError('Unknown chat channel.');
    }
    const text = chatText(msg.text);

    if (channel === 'global') {
      takeChatToken(player);
      const message = newMessage(world, 'global', player, text);
      remember(world, message);
      ctx.markDirty(); // world.chat and world.nextChatId are persisted
      ctx.hub.broadcast({ t: 'chat', messages: [message] });
      return;
    }

    if (channel === 'alliance') {
      const alliance = allianceOf(world, player);
      if (!alliance) throw new UserError('You are not in an alliance.');
      takeChatToken(player);
      const message = newMessage(world, 'alliance', player, text);
      ctx.markDirty(); // world.nextChatId
      for (const id of alliance.members) if (ctx.hub.isOnline(id)) send(id, { t: 'chat', messages: [message] });
      return;
    }

    const target = whisperTarget(world, player, msg.to);
    takeChatToken(player);
    const message: ChatMessage = { ...newMessage(world, 'whisper', player, text), to: target.id, toName: target.name };
    ctx.markDirty(); // world.nextChatId
    send(target.id, { t: 'chat', messages: [message] });
    send(player.id, { t: 'chat', messages: [message] });
  }

  // ----- alliances -----

  /** The player's alliance; both sides of the membership must agree. */
  function allianceOf(world: WorldState, player: PlayerState): Alliance | null {
    const alliance = player.allianceId === null ? undefined : getOwn(world.alliances, player.allianceId);
    return alliance && alliance.members.includes(player.id) ? alliance : null;
  }

  function allianceList(world: WorldState): Alliance[] {
    return Object.values(world.alliances)
      .sort(compareAlliances)
      .map((a) => ({
        id: a.id, name: a.name, tag: a.tag, leader: a.leader,
        members: [...a.members], invites: [...a.invites], createdAt: a.createdAt,
      }));
  }

  /** After any alliance change: persist + re-sync players (vision and ally status) + broadcast the list. */
  function alliancesChanged(world: WorldState, changedPlayers: string[]): void {
    ctx.markDirty();
    for (const id of changedPlayers) ctx.markPlayerDirty(id);
    ctx.hub.broadcast({ t: 'alliances', alliances: allianceList(world) });
  }

  function takeAllianceToken(player: PlayerState): void {
    if (!allianceLimiter.take(player.id, ctx.now())) {
      throw new UserError('You are changing alliances too often. Please wait a moment.');
    }
  }

  /** Pending invitations become void once a player belongs to an alliance. */
  function clearInvites(world: WorldState, playerId: string): void {
    for (const a of Object.values(world.alliances)) {
      const i = a.invites.indexOf(playerId);
      if (i >= 0) a.invites.splice(i, 1);
    }
  }

  function allianceName(raw: unknown): string {
    if (typeof raw !== 'string') throw new UserError('Choose a name for your alliance.');
    const name = cleanText(raw).replace(/\s+/g, ' ');
    if (name.length < ALLIANCE_NAME_MIN || name.length > ALLIANCE_NAME_MAX) {
      throw new UserError(`The alliance name must be ${ALLIANCE_NAME_MIN}-${ALLIANCE_NAME_MAX} characters long.`);
    }
    if (!ALLIANCE_NAME_CHARS.test(name)) {
      throw new UserError('The alliance name may only contain letters, digits and spaces.');
    }
    return name;
  }

  function allianceTag(raw: unknown): string {
    const tag = typeof raw === 'string' ? raw.trim().toUpperCase() : '';
    if (!ALLIANCE_TAG_RE.test(tag)) throw new UserError('The alliance tag must be 2-4 letters or digits (A-Z, 0-9).');
    return tag;
  }

  function createAlliance(world: WorldState, player: PlayerState, msg: Record<string, unknown>): void {
    if (allianceOf(world, player)) throw new UserError('You are already in an alliance. Leave it first.');
    const name = allianceName(msg.name);
    const tag = allianceTag(msg.tag);
    for (const a of Object.values(world.alliances)) {
      if (a.name.toLowerCase() === name.toLowerCase()) throw new UserError(`An alliance named "${a.name}" already exists.`);
      if (a.tag.toUpperCase() === tag) throw new UserError(`The tag [${a.tag}] is already taken.`);
    }
    takeAllianceToken(player);

    const alliance: Alliance = {
      id: freshId(ctx, world.alliances, 'al'),
      name,
      tag,
      leader: player.id,
      members: [player.id],
      invites: [],
      createdAt: ctx.now(),
    };
    world.alliances[alliance.id] = alliance;
    player.allianceId = alliance.id;
    clearInvites(world, player.id);
    alliancesChanged(world, [player.id]);
    notice(player.id, `You founded the alliance ${allianceLabel(alliance)}.`, 'good');
  }

  function invite(world: WorldState, player: PlayerState, msg: Record<string, unknown>): void {
    const alliance = allianceOf(world, player);
    if (!alliance) throw new UserError('You are not in an alliance.');
    if (alliance.leader !== player.id) throw new UserError('Only the alliance leader can invite players.');
    if (alliance.members.length >= MAX_ALLIANCE_MEMBERS) {
      throw new UserError(`Your alliance is full (${MAX_ALLIANCE_MEMBERS} members).`);
    }
    const name = typeof msg.player === 'string' ? msg.player.trim() : '';
    if (!name) throw new UserError('Choose a player to invite.');
    const target = findPlayerByName(world, name);
    if (!target) throw new UserError(`There is no player named "${echo(name)}".`);
    if (target.id === player.id) throw new UserError('You cannot invite yourself.');
    if (alliance.members.includes(target.id)) throw new UserError(`${target.name} is already a member of your alliance.`);
    if (allianceOf(world, target)) throw new UserError(`${target.name} is already in another alliance.`);
    if (alliance.invites.includes(target.id)) throw new UserError(`${target.name} has already been invited.`);
    takeAllianceToken(player);

    alliance.invites.push(target.id);
    alliancesChanged(world, []);
    notice(player.id, `Invitation sent to ${target.name}.`, 'info');
    if (ctx.hub.isOnline(target.id)) {
      notice(
        target.id,
        `${player.name} invited you to join the alliance ${allianceLabel(alliance)}. Open the alliance window to accept.`,
        'info',
      );
    }
  }

  function join(world: WorldState, player: PlayerState, msg: Record<string, unknown>): void {
    if (allianceOf(world, player)) throw new UserError('You are already in an alliance. Leave it first.');
    const alliance = getOwn(world.alliances, msg.allianceId);
    if (!alliance) throw new UserError('That alliance does not exist (any more).');
    if (!alliance.invites.includes(player.id)) {
      throw new UserError(`You need an invitation to join ${allianceLabel(alliance)}.`);
    }
    if (alliance.members.length >= MAX_ALLIANCE_MEMBERS) {
      throw new UserError(`${allianceLabel(alliance)} is full (${MAX_ALLIANCE_MEMBERS} members).`);
    }
    takeAllianceToken(player);

    alliance.members.push(player.id);
    player.allianceId = alliance.id;
    clearInvites(world, player.id);
    alliancesChanged(world, [player.id]);
    notice(player.id, `You joined the alliance ${allianceLabel(alliance)}.`, 'good');
    noticeMembers(alliance, `${player.name} joined the alliance.`, 'good', player.id);
  }

  function leave(world: WorldState, player: PlayerState): void {
    const alliance = allianceOf(world, player);
    if (!alliance) throw new UserError('You are not in an alliance.');

    alliance.members.splice(alliance.members.indexOf(player.id), 1);
    player.allianceId = null;
    let newLeader: PlayerState | undefined;
    if (alliance.members.length === 0) {
      delete world.alliances[alliance.id];
    } else if (alliance.leader === player.id) {
      // Members are kept in join order: the first remaining one is the longest-standing member.
      alliance.leader = alliance.members[0];
      newLeader = getOwn(world.players, alliance.leader);
    }
    alliancesChanged(world, [player.id]);

    if (alliance.members.length === 0) {
      notice(player.id, `You left ${allianceLabel(alliance)}. As its last member, the alliance has been disbanded.`, 'info');
      return;
    }
    notice(player.id, `You left the alliance ${allianceLabel(alliance)}.`, 'info');
    const handover = newLeader ? ` ${newLeader.name} is the new leader.` : '';
    noticeMembers(alliance, `${player.name} left the alliance.${handover}`, 'info', newLeader?.id ?? null);
    if (newLeader && ctx.hub.isOnline(newLeader.id)) {
      notice(newLeader.id, `${player.name} left the alliance. You are now the leader of ${allianceLabel(alliance)}.`, 'info');
    }
  }

  // ----- public API -----

  return {
    handle(playerId: string, msg: C2S): void {
      guard(ctx, 'social', 'handle', playerId, () => {
        const world = currentWorld();
        const player = requirePlayer(world, playerId);
        const m = asRecord(msg);
        switch (m.t) {
          case 'chat':
            return chat(world, player, m);
          case 'allianceCreate':
            return createAlliance(world, player, m);
          case 'allianceInvite':
            return invite(world, player, m);
          case 'allianceJoin':
            return join(world, player, m);
          case 'allianceLeave':
            return leave(world, player);
          default:
            throw new UserError('Unsupported request.');
        }
      });
    },

    sendInitial(playerId: string): void {
      guard(ctx, 'social', 'sendInitial', null, () => {
        const world = currentWorld();
        const history = world.chat.filter((m) => m.channel === 'global' || m.channel === 'system').slice(-CHAT_HISTORY);
        send(playerId, { t: 'chat', messages: history });
        const alliances = allianceList(world);
        send(playerId, { t: 'alliances', alliances });
        const player = getOwn(world.players, playerId);
        const pending = alliances.filter((a) => a.invites.includes(playerId));
        if (player && pending.length > 0 && !allianceOf(world, player)) {
          const names = pending.map(allianceLabel).join(', ');
          notice(playerId, `You have been invited to join ${names}. Open the alliance window to respond.`, 'info');
        }
      });
    },

    systemMessage(text: string): void {
      guard(ctx, 'social', 'systemMessage', null, () => {
        if (typeof text !== 'string') return;
        const clean = truncate(cleanText(text), MAX_SYSTEM_LEN);
        if (!clean) return;
        const world = currentWorld();
        const message = newMessage(world, 'system', null, clean);
        remember(world, message);
        ctx.markDirty();
        ctx.hub.broadcast({ t: 'chat', messages: [message] });
      });
    },

    onPresence(playerId: string, online: boolean): void {
      // No announcements (keeps the chat clean). Rate-limit state is per player, not per connection, so
      // reconnecting does not refill a bucket early; buckets that are already full are simply forgotten.
      guard(ctx, 'social', 'onPresence', null, () => {
        if (online) return;
        const now = ctx.now();
        chatLimiter.sweep(now, playerId);
        allianceLimiter.sweep(now, playerId);
      });
    },
  };
}
