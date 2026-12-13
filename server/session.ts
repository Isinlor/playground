// =============================================================================
// WebSocket sessions and the connection hub (agent: server-core). SPEC 4 "Session" / "Routing".
//
// Lifecycle of a connection:
//   1. Unauthenticated: only register / login / resume / ping are accepted (anything else -> error).
//   2. Authentication (scrypt runs asynchronously; one attempt in flight per connection; too many
//      failures close the connection). On success: authOk, then game.sendInitialState (init + full sync
//      + you + time), battles.sendStateTo, social.sendInitial, market.sendInitial, leaderboard.sendTo.
//      A second connection of the same player kicks the first one (notice + close code 4000).
//   3. Authenticated: messages are routed — battleAction -> battles; chat / alliance* -> social;
//      order* -> market; requestLeaderboard -> leaderboard; ping -> pong; logout -> here;
//      everything else -> game.
// Every message is size-limited, JSON-parsed, shape-validated against a per-type schema (unknown fields
// are dropped) and rate-limited (token bucket 30/s, burst 60). Every handler runs inside try/catch: a
// failure answers {t:'error'} and never takes the process down.
// Per client address (loopback is exempt): new accounts (MAX_REGISTRATIONS_PER_HOUR, so one person cannot
// claim every start site), open sockets (MAX_CONNECTIONS_PER_ADDRESS) and failed password logins over all
// sockets (MAX_LOGIN_FAILURES_PER_ADDRESS per 15 minutes). A socket that never logs in is closed after
// AUTH_TIMEOUT_MS. The client address is the socket peer; X-Forwarded-For is only believed from a reverse
// proxy on the same machine.
// =============================================================================
import type { IncomingMessage } from 'node:http';
import type { RawData, WebSocket } from 'ws';
import type { C2S, C2SType, S2C } from '../shared/protocol';
import { MAX_MESSAGE_BYTES } from '../shared/protocol';
import { FACTION_IDS, type FactionId } from '../shared/types';
import type { Account, Hub } from './types';
import type { CoreContext } from './context';
import { MAX_PASSWORD_LEN, hashPassword, validateCredentials, verifyDummy, verifyPassword } from './auth';
import { newConnectionView, type ConnectionView } from './sync';
import { GameError, getOwn } from './game/util';
import { findDormantRealm } from './game/players';
import { heroesOf, townsOf } from './game/queries';

export const RATE_PER_SECOND = 30;
export const RATE_BURST = 60;
/** Close code sent to a connection replaced by a newer connection of the same player. */
export const KICK_CLOSE_CODE = 4000;
export const KICK_TEXT = 'Your account was opened in another window. This session has been closed.';
/** Close code for protocol abuse (flooding, repeated failed logins). */
export const POLICY_CLOSE_CODE = 1008;
const MAX_AUTH_FAILURES = 10;
/** Rate-limit violations tolerated before the connection is closed. */
const MAX_RATE_VIOLATIONS = 600;
/** A client that does not read its socket is dropped once this much output is queued. */
const MAX_BUFFERED_BYTES = 8 * 1024 * 1024;
const WS_OPEN = 1;
/** New accounts accepted per client address and hour (loopback addresses are not limited). */
export const MAX_REGISTRATIONS_PER_HOUR = 10;
const REGISTRATION_WINDOW_MS = 3600_000;
export const REGISTRATION_LIMIT_TEXT = 'Too many new accounts from your address. Please try again later.';
/** Open sockets per client address (loopback exempt); more are closed at once. */
export const MAX_CONNECTIONS_PER_ADDRESS = 32;
/** Failed password logins per client address within LOGIN_FAILURE_WINDOW_MS, over all its sockets. */
export const MAX_LOGIN_FAILURES_PER_ADDRESS = 30;
const LOGIN_FAILURE_WINDOW_MS = 15 * 60_000;
export const LOGIN_LOCK_TEXT = 'Too many failed logins from your address. Please try again in a few minutes.';
/** A socket that has not logged in after this long is closed (the client reconnects on its own). */
export const AUTH_TIMEOUT_MS = 10 * 60_000;
/** Told at login to a player who holds no town and leads no hero (lost everything, or a retired dormant realm). */
export const NO_REALM_TEXT = 'You hold no town and lead no hero. Open the Menu (top right) and choose Begin anew to raise your banner over a free start site.';

export function isLoopback(addr: string): boolean {
  return addr === '::1' || addr.startsWith('127.') || addr.startsWith('::ffff:127.');
}

/**
 * The client's address: the socket peer. X-Forwarded-For is only believed when the peer is a reverse
 * proxy on this machine (loopback); from anyone else it could be an arbitrary, spoofed value.
 */
export function clientAddress(req: Pick<IncomingMessage, 'headers'> & { socket: { remoteAddress?: string } }): string {
  const peer = req.socket.remoteAddress ?? 'unknown';
  const forwarded = req.headers['x-forwarded-for'];
  if (isLoopback(peer) && typeof forwarded === 'string') {
    const first = forwarded.split(',')[0].trim();
    if (first !== '' && first.length <= 64) return first;
  }
  return peer;
}

export interface ClientConnection {
  readonly id: number;
  readonly ws: WebSocket;
  readonly remote: string;
  playerId: string | null;
  accountId: string | null;
  /** Raw session token of this connection (needed for logout). */
  token: string | null;
  authBusy: boolean;
  authFailures: number;
  closed: boolean;
  /** Heartbeat: set by pong / any message, cleared by each heartbeat round. */
  alive: boolean;
  tokens: number;
  lastRefill: number;
  rateViolations: number;
  lastRateErrorAt: number;
  view: ConnectionView;
}

export interface HubImpl extends Hub {
  /** Takes ownership of a freshly upgraded WebSocket. */
  handleConnection(ws: WebSocket, req: IncomingMessage): void;
  /** Connections bound to a player. */
  authedConnections(): ClientConnection[];
  connectionOf(playerId: string): ClientConnection | undefined;
  sendRaw(conn: ClientConnection, data: string): void;
  connectionCount(): number;
  /** Pings every connection; terminates the ones that did not answer the previous ping. */
  heartbeat(): void;
  closeAll(code: number, reason: string): void;
}

// ----- Message shape validation ---------------------------------------------------------------------

type FieldType = 'string' | 'int' | 'number' | 'bool' | 'stringOrNull' | 'armyRef' | 'battleAction';
interface FieldSpec {
  type: FieldType;
  optional?: boolean;
  /** Max string length. */
  max?: number;
}

const str = (max = 64): FieldSpec => ({ type: 'string', max });
const int: FieldSpec = { type: 'int' };

/** Field schema of every client message type (the Record type keeps it in sync with the protocol). */
const SCHEMAS: Record<C2SType, Record<string, FieldSpec>> = {
  register: { name: str(32), password: str(MAX_PASSWORD_LEN), faction: str(32) },
  login: { name: str(32), password: str(MAX_PASSWORD_LEN) },
  resume: { token: str(128) },
  logout: {},
  move: { heroId: str(), x: int, y: int },
  castAdventure: { heroId: str(), spell: str(32) },
  levelUp: { heroId: str(), skill: { type: 'stringOrNull', max: 32 } },
  equip: { heroId: str(), backpackIndex: int },
  unequip: { heroId: str(), slot: str(16) },
  dismissHero: { heroId: str() },
  build: { townId: str(), building: str(16) },
  recruit: { townId: str(), creature: str(), count: int, toHero: { type: 'bool', optional: true } },
  hireHero: { townId: str(), offer: int },
  trade: { townId: str(), give: str(16), get: str(16), amount: int },
  transfer: { from: { type: 'armyRef' }, fromSlot: int, to: { type: 'armyRef' }, toSlot: int, count: { type: 'int', optional: true } },
  recruitDwelling: { heroId: str(), dwellingId: str(), count: int },
  battleAction: { battleId: str(), action: { type: 'battleAction' } },
  chat: { channel: str(16), to: { type: 'string', max: 32, optional: true }, text: str(2000) },
  allianceCreate: { name: str(64), tag: str(16) },
  allianceInvite: { player: str(32) },
  allianceJoin: { allianceId: str() },
  allianceLeave: {},
  orderPost: { give: str(16), giveAmount: int, want: str(16), wantAmount: int },
  orderAccept: { orderId: str() },
  orderCancel: { orderId: str() },
  requestLeaderboard: {},
  restart: { faction: str(32) },
  ping: { ts: { type: 'number' } },
};

const PRE_AUTH: ReadonlySet<C2SType> = new Set<C2SType>(['register', 'login', 'resume', 'ping']);
const SOCIAL: ReadonlySet<C2SType> = new Set<C2SType>(['chat', 'allianceCreate', 'allianceInvite', 'allianceJoin', 'allianceLeave']);
const MARKET: ReadonlySet<C2SType> = new Set<C2SType>(['orderPost', 'orderAccept', 'orderCancel']);

function isRecord(v: unknown): v is Record<string, unknown> {
  return typeof v === 'object' && v !== null && !Array.isArray(v);
}

function hasOwn(obj: object, key: PropertyKey): boolean {
  return Object.prototype.hasOwnProperty.call(obj, key);
}

/** Copies the plain-data part of a battle action (deep validation is the battle manager's job). */
function cleanBattleAction(v: unknown): Record<string, unknown> | null {
  if (!isRecord(v) || typeof v.type !== 'string' || v.type.length > 32) return null;
  const out: Record<string, unknown> = { type: v.type };
  for (const key of ['target', 'spell', 'on']) {
    if (hasOwn(v, key)) {
      const x = v[key];
      if (typeof x === 'number' || typeof x === 'boolean' || (typeof x === 'string' && x.length <= 32)) out[key] = x;
      // A spell's target is a hex ({type:'cast', spell, target: Hex}, shared/types.ts).
      else if (key === 'target' && isRecord(x) && typeof x.c === 'number' && typeof x.r === 'number') out[key] = { c: x.c, r: x.r };
      else return null;
    }
  }
  for (const key of ['to', 'from']) {
    if (hasOwn(v, key)) {
      const hx = v[key];
      if (!isRecord(hx) || typeof hx.c !== 'number' || typeof hx.r !== 'number') return null;
      out[key] = { c: hx.c, r: hx.r };
    }
  }
  return out;
}

function checkField(spec: FieldSpec, v: unknown): unknown | undefined {
  switch (spec.type) {
    case 'string':
      return typeof v === 'string' && v.length <= (spec.max ?? 64) ? v : undefined;
    case 'stringOrNull':
      return v === null || (typeof v === 'string' && v.length <= (spec.max ?? 64)) ? v : undefined;
    case 'int':
      return typeof v === 'number' && Number.isSafeInteger(v) ? v : undefined;
    case 'number':
      return typeof v === 'number' && Number.isFinite(v) ? v : undefined;
    case 'bool':
      return typeof v === 'boolean' ? v : undefined;
    case 'armyRef':
      return isRecord(v) && (v.kind === 'hero' || v.kind === 'garrison') && typeof v.id === 'string' && v.id.length > 0 && v.id.length <= 64
        ? { kind: v.kind, id: v.id }
        : undefined;
    case 'battleAction':
      return cleanBattleAction(v) ?? undefined;
  }
}

/**
 * Validates the shape of a parsed client message and returns a clean copy containing only the known
 * fields (or an error message).
 */
export function validateMessage(raw: unknown): { ok: true; msg: C2S } | { ok: false; error: string } {
  if (!isRecord(raw)) return { ok: false, error: 'Messages must be JSON objects' };
  const t = raw.t;
  if (typeof t !== 'string' || !hasOwn(SCHEMAS, t)) return { ok: false, error: 'Unknown message type' };
  const schema = SCHEMAS[t as C2SType];
  const out: Record<string, unknown> = { t };
  for (const field of Object.keys(schema)) {
    const spec = schema[field];
    const present = hasOwn(raw, field) && raw[field] !== undefined;
    if (!present) {
      if (spec.optional) continue;
      return { ok: false, error: `Invalid message: missing ${field}` };
    }
    const value = checkField(spec, raw[field]);
    if (value === undefined) return { ok: false, error: `Invalid message: bad ${field}` };
    out[field] = value;
  }
  return { ok: true, msg: out as unknown as C2S };
}

function isFaction(v: string): v is FactionId {
  return (FACTION_IDS as readonly string[]).includes(v);
}

// ----- Hub -------------------------------------------------------------------------------------------

export function createHub(ctx: CoreContext): HubImpl {
  const connections = new Set<ClientConnection>();
  const byPlayer = new Map<string, ClientConnection>();
  let nextConnId = 1;
  /** Client address -> times of recent registrations (sliding one-hour window). */
  const registrations = new Map<string, number[]>();

  function recentRegistrations(remote: string, now: number): number[] {
    const recent = (registrations.get(remote) ?? []).filter((t) => now - t < REGISTRATION_WINDOW_MS);
    if (recent.length > 0) registrations.set(remote, recent);
    else registrations.delete(remote);
    return recent;
  }

  function registrationAllowed(remote: string, now: number): boolean {
    return isLoopback(remote) || recentRegistrations(remote, now).length < MAX_REGISTRATIONS_PER_HOUR;
  }

  function noteRegistration(remote: string, now: number): void {
    if (isLoopback(remote)) return;
    registrations.set(remote, [...recentRegistrations(remote, now), now]);
    if (registrations.size > 10_000) {
      for (const key of [...registrations.keys()]) recentRegistrations(key, now);
    }
  }

  /** Client address -> times of recent failed password logins (sliding window). The per-connection limit
   *  alone would let one address guess passwords at any rate by opening more sockets. */
  const loginFailures = new Map<string, number[]>();

  function recentLoginFailures(remote: string, now: number): number[] {
    const recent = (loginFailures.get(remote) ?? []).filter((t) => now - t < LOGIN_FAILURE_WINDOW_MS);
    if (recent.length > 0) loginFailures.set(remote, recent);
    else loginFailures.delete(remote);
    return recent;
  }

  function loginLocked(remote: string, now: number): boolean {
    return !isLoopback(remote) && recentLoginFailures(remote, now).length >= MAX_LOGIN_FAILURES_PER_ADDRESS;
  }

  function noteLoginFailure(remote: string, now: number): void {
    if (isLoopback(remote)) return;
    loginFailures.set(remote, [...recentLoginFailures(remote, now), now]);
    if (loginFailures.size > 10_000) {
      for (const key of [...loginFailures.keys()]) recentLoginFailures(key, now);
    }
  }
  const log = (): CoreContext['core']['log'] => ctx.core.log;

  function sendRaw(conn: ClientConnection, data: string): void {
    if (conn.closed || conn.ws.readyState !== WS_OPEN) return;
    if (conn.ws.bufferedAmount > MAX_BUFFERED_BYTES) {
      log().warn(`dropping connection ${conn.id}: output buffer full`);
      conn.ws.terminate();
      return;
    }
    try {
      conn.ws.send(data);
    } catch (e) {
      log().warn(`send to connection ${conn.id} failed`, e);
    }
  }

  function send(conn: ClientConnection, msg: S2C): void {
    sendRaw(conn, JSON.stringify(msg));
  }

  function sendError(conn: ClientConnection, error: string): void {
    send(conn, { t: 'error', error });
  }

  /** Runs a module call; a throw is logged and (optionally) answered with an error message. */
  function guarded(conn: ClientConnection | null, what: string, fn: () => void): void {
    try {
      fn();
    } catch (e) {
      if (e instanceof GameError) {
        if (conn) sendError(conn, e.message);
        return;
      }
      log().error(`${what} failed`, e);
      if (conn) sendError(conn, 'Internal server error');
    }
  }

  // ----- Rate limiting -----

  function allowMessage(conn: ClientConnection, now: number): boolean {
    const elapsed = Math.max(0, now - conn.lastRefill);
    conn.lastRefill = now;
    conn.tokens = Math.min(RATE_BURST, conn.tokens + (elapsed * RATE_PER_SECOND) / 1000);
    if (conn.tokens >= 1) {
      conn.tokens -= 1;
      return true;
    }
    conn.rateViolations++;
    if (conn.rateViolations > MAX_RATE_VIOLATIONS) {
      log().warn(`closing connection ${conn.id} (${conn.remote}): flooding`);
      conn.ws.close(POLICY_CLOSE_CODE, 'Too many requests');
      return false;
    }
    if (now - conn.lastRateErrorAt >= 1000) {
      conn.lastRateErrorAt = now;
      sendError(conn, 'Too many requests, slow down');
    }
    return false;
  }

  // ----- Authentication -----

  function authError(conn: ClientConnection, error: string): void {
    send(conn, { t: 'authError', error });
  }

  function authFailed(conn: ClientConnection, error: string): void {
    conn.authFailures++;
    authError(conn, error);
    if (conn.authFailures >= MAX_AUTH_FAILURES) {
      log().warn(`closing connection ${conn.id} (${conn.remote}): too many failed logins`);
      conn.ws.close(POLICY_CLOSE_CODE, 'Too many failed attempts');
    }
  }

  function freeStartSites(): number {
    let n = 0;
    for (const o of Object.values(ctx.world.objects)) if (o.kind === 'town' && o.startSite && o.owner === null) n++;
    return n;
  }

  /** Makes sure the account has a live player (creates one if its player vanished). Error or null. */
  function ensurePlayer(account: Account, faction: FactionId | null): string | null {
    if (account.playerId !== null && getOwn(ctx.world.players, account.playerId)) return null;
    const f = faction ?? ctx.rng.pick(FACTION_IDS);
    const res = ctx.game.createPlayer(account.id, account.name, f);
    if ('error' in res) return res.error;
    ctx.core.accounts.setPlayer(account, res.player.id);
    return null;
  }

  /**
   * Closes a connection replaced by a newer one of the same player. Besides the notice it gets an
   * `authError`: the client then forgets its stored token, so its automatic reconnect does not resume
   * the session and kick the new connection in turn (two tabs kicking each other forever).
   */
  function kick(old: ClientConnection): void {
    old.playerId = null;
    old.accountId = null;
    old.token = null;
    old.view = newConnectionView();
    send(old, { t: 'notice', kind: 'bad', text: KICK_TEXT });
    send(old, { t: 'authError', error: KICK_TEXT });
    old.ws.close(KICK_CLOSE_CODE, 'Session replaced');
  }

  function completeAuth(conn: ClientConnection, account: Account, token: string): void {
    const playerId = account.playerId;
    const player = playerId !== null ? getOwn(ctx.world.players, playerId) : undefined;
    if (playerId === null || !player) {
      authError(conn, 'Your account has no realm; please try again');
      return;
    }
    const previous = byPlayer.get(playerId);
    if (previous && previous !== conn) kick(previous);
    conn.playerId = playerId;
    conn.accountId = account.id;
    conn.token = token;
    conn.authFailures = 0;
    conn.view = newConnectionView();
    byPlayer.set(playerId, conn);
    player.lastSeen = ctx.now();
    send(conn, { t: 'authOk', token, playerId, name: player.name });
    guarded(conn, 'game.sendInitialState', () => ctx.game.sendInitialState(playerId));
    guarded(null, 'battles.sendStateTo', () => ctx.battles.sendStateTo(playerId));
    guarded(null, 'social.sendInitial', () => ctx.social.sendInitial(playerId));
    guarded(null, 'market.sendInitial', () => ctx.market.sendInitial(playerId));
    guarded(null, 'leaderboard.sendTo', () => ctx.leaderboard.sendTo(playerId));
    if (townsOf(ctx.world, playerId).length === 0 && heroesOf(ctx.world, playerId).length === 0) {
      send(conn, { t: 'notice', kind: 'info', text: NO_REALM_TEXT });
    }
    if (!previous || previous === conn) guarded(null, 'social.onPresence', () => ctx.social.onPresence(playerId, true));
    ctx.markDirty();
    log().info(`player ${player.name} (${playerId}) connected from ${conn.remote}`);
  }

  async function register(conn: ClientConnection, msg: Extract<C2S, { t: 'register' }>): Promise<void> {
    const name = msg.name.trim();
    const bad = validateCredentials(name, msg.password);
    if (bad) return authError(conn, bad);
    if (!isFaction(msg.faction)) return authError(conn, 'Unknown faction');
    if (ctx.core.accounts.nameTaken(name)) return authError(conn, 'That name is already taken');
    if (freeStartSites() === 0 && !findDormantRealm(ctx)) return authError(conn, 'The world is full');
    if (!registrationAllowed(conn.remote, Date.now())) return authError(conn, REGISTRATION_LIMIT_TEXT);
    // Counted before the asynchronous hash, so parallel connections cannot slip past the limit.
    noteRegistration(conn.remote, Date.now());
    const { salt, hash } = await hashPassword(msg.password);
    if (conn.closed || conn.playerId !== null) return;
    // Re-check after the asynchronous hash: another connection may have registered the name meanwhile.
    if (ctx.core.accounts.nameTaken(name)) return authError(conn, 'That name is already taken');
    const account = ctx.core.accounts.create(name, salt, hash, ctx.now());
    const res = ctx.game.createPlayer(account.id, name, msg.faction);
    if ('error' in res) {
      ctx.core.accounts.remove(account);
      return authError(conn, res.error);
    }
    ctx.core.accounts.setPlayer(account, res.player.id);
    const token = ctx.core.accounts.issueToken(account);
    log().info(`registered ${name} (${account.id}) as ${res.player.id} from ${conn.remote}`);
    completeAuth(conn, account, token);
  }

  async function login(conn: ClientConnection, msg: Extract<C2S, { t: 'login' }>): Promise<void> {
    if (loginLocked(conn.remote, Date.now())) return authFailed(conn, LOGIN_LOCK_TEXT);
    const account = ctx.core.accounts.byName(msg.name.trim());
    const ok = account ? await verifyPassword(msg.password, account.salt, account.hash) : await verifyDummy(msg.password);
    if (conn.closed || conn.playerId !== null) return;
    if (!ok || !account) {
      noteLoginFailure(conn.remote, Date.now());
      return authFailed(conn, 'Invalid name or password');
    }
    const err = ensurePlayer(account, null);
    if (err) return authError(conn, err);
    completeAuth(conn, account, ctx.core.accounts.issueToken(account));
  }

  function resume(conn: ClientConnection, msg: Extract<C2S, { t: 'resume' }>): void {
    const account = ctx.core.accounts.byToken(msg.token);
    if (!account) return authFailed(conn, 'Your session has expired. Please log in again.');
    const err = ensurePlayer(account, null);
    if (err) return authError(conn, err);
    completeAuth(conn, account, msg.token);
  }

  function runAuth(conn: ClientConnection, msg: C2S): void {
    if (conn.authBusy) return sendError(conn, 'Authentication in progress');
    conn.authBusy = true;
    const done = (): void => {
      conn.authBusy = false;
    };
    let p: Promise<void>;
    try {
      if (msg.t === 'register') p = register(conn, msg);
      else if (msg.t === 'login') p = login(conn, msg);
      else if (msg.t === 'resume') p = Promise.resolve(resume(conn, msg));
      else p = Promise.resolve();
    } catch (e) {
      p = Promise.reject(e);
    }
    p.then(done, (e: unknown) => {
      done();
      log().error(`${msg.t} failed`, e);
      if (!conn.closed) authError(conn, 'Authentication failed due to a server error');
    });
  }

  /** Unbinds a connection from its player (logout or close). */
  function detach(conn: ClientConnection): void {
    const pid = conn.playerId;
    conn.playerId = null;
    conn.accountId = null;
    conn.token = null;
    conn.view = newConnectionView();
    if (pid === null || byPlayer.get(pid) !== conn) return;
    byPlayer.delete(pid);
    const player = getOwn(ctx.world.players, pid);
    if (player) player.lastSeen = ctx.now();
    guarded(null, 'social.onPresence', () => ctx.social.onPresence(pid, false));
    ctx.markDirty();
  }

  function logout(conn: ClientConnection): void {
    const account = conn.accountId !== null ? ctx.core.accounts.byId(conn.accountId) : undefined;
    if (account && conn.token) ctx.core.accounts.revokeToken(account, conn.token);
    detach(conn);
    authError(conn, 'Logged out');
  }

  // ----- Routing -----

  function route(conn: ClientConnection, msg: C2S): void {
    if (msg.t === 'ping') {
      send(conn, { t: 'pong', ts: msg.ts, serverNow: ctx.now() });
      return;
    }
    const pid = conn.playerId;
    if (pid === null) {
      if (!PRE_AUTH.has(msg.t)) return sendError(conn, 'Not authenticated');
      runAuth(conn, msg);
      return;
    }
    if (PRE_AUTH.has(msg.t)) return sendError(conn, 'Already logged in');
    if (msg.t === 'logout') {
      guarded(conn, 'logout', () => logout(conn));
      return;
    }
    if (msg.t === 'battleAction') guarded(conn, 'battles.handle', () => ctx.battles.handle(pid, msg));
    else if (SOCIAL.has(msg.t)) guarded(conn, 'social.handle', () => ctx.social.handle(pid, msg));
    else if (MARKET.has(msg.t)) guarded(conn, 'market.handle', () => ctx.market.handle(pid, msg));
    else if (msg.t === 'requestLeaderboard') guarded(conn, 'leaderboard.sendTo', () => ctx.leaderboard.sendTo(pid));
    else guarded(conn, `game.${msg.t}`, () => ctx.game.handle(pid, msg));
  }

  function onMessage(conn: ClientConnection, data: RawData, isBinary: boolean): void {
    if (conn.closed) return;
    conn.alive = true;
    if (!allowMessage(conn, Date.now())) return;
    if (isBinary) return sendError(conn, 'Only text JSON messages are accepted');
    const size = Array.isArray(data) ? data.reduce((n, b) => n + b.length, 0) : (data as Buffer | ArrayBuffer).byteLength;
    if (size > MAX_MESSAGE_BYTES) return sendError(conn, 'Message too large');
    const text = Array.isArray(data) ? Buffer.concat(data).toString('utf8') : Buffer.from(data as Buffer).toString('utf8');
    let raw: unknown;
    try {
      raw = JSON.parse(text);
    } catch {
      return sendError(conn, 'Malformed message (invalid JSON)');
    }
    const checked = validateMessage(raw);
    if (!checked.ok) return sendError(conn, checked.error);
    route(conn, checked.msg);
  }

  function handleConnection(ws: WebSocket, req: IncomingMessage): void {
    const now = Date.now();
    const remote = clientAddress(req);
    if (!isLoopback(remote)) {
      let open = 0;
      for (const c of connections) if (c.remote === remote) open++;
      if (open >= MAX_CONNECTIONS_PER_ADDRESS) {
        log().warn(`refusing a connection from ${remote}: ${open} already open`);
        ws.close(POLICY_CLOSE_CODE, 'Too many connections from your address');
        return;
      }
    }
    const conn: ClientConnection = {
      id: nextConnId++,
      ws,
      remote,
      playerId: null,
      accountId: null,
      token: null,
      authBusy: false,
      authFailures: 0,
      closed: false,
      alive: true,
      tokens: RATE_BURST,
      lastRefill: now,
      rateViolations: 0,
      lastRateErrorAt: 0,
      view: newConnectionView(),
    };
    connections.add(conn);
    const authTimer = setTimeout(() => {
      if (!conn.closed && conn.playerId === null) conn.ws.close(POLICY_CLOSE_CODE, 'Login timed out');
    }, AUTH_TIMEOUT_MS);
    authTimer.unref?.();
    ws.on('message', (data: RawData, isBinary: boolean) => {
      try {
        onMessage(conn, data, isBinary);
      } catch (e) {
        log().error('message handling failed', e);
        sendError(conn, 'Internal server error');
      }
    });
    ws.on('pong', () => {
      conn.alive = true;
    });
    ws.on('error', (e: Error) => {
      log().warn(`connection ${conn.id} error: ${e.message}`);
    });
    ws.on('close', () => {
      clearTimeout(authTimer);
      try {
        conn.closed = true;
        connections.delete(conn);
        if (conn.playerId !== null) {
          const pid = conn.playerId;
          detach(conn);
          log().info(`player ${pid} disconnected`);
        }
      } catch (e) {
        log().error('close handling failed', e);
      }
    });
  }

  return {
    sendTo(playerId: string, msg: S2C): void {
      const conn = byPlayer.get(playerId);
      if (conn) send(conn, msg);
    },
    broadcast(msg: S2C): void {
      const data = JSON.stringify(msg);
      for (const conn of byPlayer.values()) sendRaw(conn, data);
    },
    isOnline(playerId: string): boolean {
      return byPlayer.has(playerId);
    },
    onlinePlayerIds(): string[] {
      return [...byPlayer.keys()];
    },
    handleConnection,
    authedConnections(): ClientConnection[] {
      return [...byPlayer.values()];
    },
    connectionOf(playerId: string): ClientConnection | undefined {
      return byPlayer.get(playerId);
    },
    sendRaw,
    connectionCount(): number {
      return connections.size;
    },
    heartbeat(): void {
      for (const conn of connections) {
        if (!conn.alive) {
          conn.ws.terminate();
          continue;
        }
        conn.alive = false;
        try {
          conn.ws.ping();
        } catch {
          /* closed meanwhile */
        }
      }
    },
    closeAll(code: number, reason: string): void {
      for (const conn of connections) {
        try {
          conn.ws.close(code, reason);
        } catch {
          conn.ws.terminate();
        }
      }
    },
  };
}
