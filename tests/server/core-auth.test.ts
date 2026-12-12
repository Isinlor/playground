// Server core: authentication flows, session validation, rate limiting and connection replacement.
import { afterAll, afterEach, beforeAll, describe, expect, it } from 'vitest';
import { MAX_MESSAGE_BYTES } from '../../shared/protocol';
import { START_RESOURCES } from '../../shared/constants';
import type { Hero } from '../../shared/types';
import { tokenDigest } from '../../server/auth';
import {
  KICK_CLOSE_CODE, MAX_REGISTRATIONS_PER_HOUR, REGISTRATION_LIMIT_TEXT, clientAddress, isLoopback,
} from '../../server/session';
import { TEST_PASSWORD, TestClient, firstHero, sleep, startTestServer, uniqueName, type TestServer } from './helpers';

let srv: TestServer;
const clients: TestClient[] = [];

async function client(): Promise<TestClient> {
  const c = await TestClient.connect(srv.url);
  clients.push(c);
  return c;
}

beforeAll(async () => {
  // Many registrations share this server: a 128x128 world has 21 start sites (a 64x64 one only 6).
  srv = await startTestServer({ mapSize: 128 });
});

afterEach(async () => {
  await Promise.all(clients.splice(0).map((c) => c.close()));
});

afterAll(async () => {
  await srv.close();
});

describe('registration', () => {
  it('creates an account, a player, a town and a hero, then sends the initial state in order', async () => {
    const c = await client();
    const name = uniqueName('reg');
    c.send({ t: 'register', name, password: TEST_PASSWORD, faction: 'sylvan' });
    const auth = await c.next('authOk', undefined, 10_000);
    expect(auth.name).toBe(name);
    expect(auth.token).toMatch(/^[0-9a-f]{48}$/);
    const init = await c.next('init');
    const sync = await c.next('sync');
    const you = await c.next('you');
    await c.next('time');
    // Order: authOk, init, sync, you, time, then the other modules' initial messages.
    const order = c.messages.map((m) => m.t);
    expect(order.slice(0, 5)).toEqual(['authOk', 'init', 'sync', 'you', 'time']);

    expect(init.you.id).toBe(auth.playerId);
    expect(init.you.resources).toEqual(START_RESOURCES);
    expect(init.map.width).toBe(srv.ctx.world.map.width);
    expect(init.config).toMatchObject({ dayLengthMs: srv.ctx.config.dayLengthMs, maxHeroes: srv.ctx.config.maxHeroes, heroCost: srv.ctx.config.heroCost });
    expect(you.you.online).toBe(true);

    const player = srv.ctx.world.players[auth.playerId];
    expect(player.faction).toBe('sylvan');
    const town = srv.ctx.world.objects[player.homeTownId ?? ''];
    expect(town).toMatchObject({ kind: 'town', owner: auth.playerId, faction: 'sylvan', startSite: true });
    const hero = firstHero(srv.ctx, auth.playerId);
    expect(hero.faction).toBe('sylvan');
    expect(hero.army.filter((s) => s !== null).length).toBe(2);

    const keys = sync.upserts.map((u) => u.key);
    expect(keys).toContain(`h:${hero.id}`);
    expect(keys).toContain(`o:${town.id}`);
    expect(keys).toContain(`p:${auth.playerId}`);
    const heroEntity = sync.upserts.find((u) => u.key === `h:${hero.id}`);
    expect((heroEntity?.data as Hero).skills).toBeDefined(); // own hero: full record

    // The account stores a salted scrypt hash and only the digest of the token.
    const account = Object.values(srv.ctx.accounts).find((a) => a.name === name);
    expect(account).toBeDefined();
    expect(account?.salt).toMatch(/^[0-9a-f]{32}$/);
    expect(account?.hash).toMatch(/^[0-9a-f]{128}$/);
    expect(account?.tokens).toEqual([tokenDigest(auth.token)]);
    expect(account?.playerId).toBe(auth.playerId);
  });

  it('rejects duplicate names case-insensitively', async () => {
    const a = await client();
    const name = uniqueName('dup');
    await a.register(name);
    const b = await client();
    b.send({ t: 'register', name: name.toUpperCase(), password: TEST_PASSWORD, faction: 'dominion' });
    const err = await b.next('authError');
    expect(err.error).toMatch(/taken/i);
  });

  it('rejects invalid names, short passwords and unknown factions without creating anything', async () => {
    const c = await client();
    const before = Object.keys(srv.ctx.accounts).length;
    const players = Object.keys(srv.ctx.world.players).length;
    c.send({ t: 'register', name: 'x', password: TEST_PASSWORD, faction: 'dominion' });
    expect((await c.next('authError')).error).toMatch(/name/i);
    c.send({ t: 'register', name: 'bad name!', password: TEST_PASSWORD, faction: 'dominion' });
    expect((await c.next('authError')).error).toMatch(/name/i);
    c.send({ t: 'register', name: uniqueName('pw'), password: 'abc', faction: 'dominion' });
    expect((await c.next('authError')).error).toMatch(/password/i);
    c.send({ t: 'register', name: uniqueName('fx'), password: TEST_PASSWORD, faction: 'orcs' });
    expect((await c.next('authError')).error).toMatch(/faction/i);
    c.send({ t: 'register', name: uniqueName('fx'), password: TEST_PASSWORD, faction: 'constructor' });
    expect((await c.next('authError')).error).toMatch(/faction/i);
    expect(Object.keys(srv.ctx.accounts).length).toBe(before);
    expect(Object.keys(srv.ctx.world.players).length).toBe(players);
  });
});

describe('login, resume and logout', () => {
  it('logs in with the right password and rejects a wrong one', async () => {
    const name = uniqueName('log');
    const a = await client();
    const reg = await a.register(name);
    await a.close();

    const b = await client();
    b.send({ t: 'login', name, password: 'wrong-password' });
    expect((await b.next('authError')).error).toBe('Invalid name or password');
    b.send({ t: 'login', name: uniqueName('nobody'), password: TEST_PASSWORD });
    expect((await b.next('authError')).error).toBe('Invalid name or password');
    const ok = await b.login(name.toLowerCase());
    expect(ok.playerId).toBe(reg.playerId);
    expect(ok.token).not.toBe(reg.token);
  });

  it('resumes a session with its token and rejects unknown tokens', async () => {
    const a = await client();
    const reg = await a.register(uniqueName('res'));
    await a.close();
    const b = await client();
    b.send({ t: 'resume', token: 'f'.repeat(48) });
    expect((await b.next('authError')).error).toMatch(/expired/i);
    const ok = await b.resume(reg.token);
    expect(ok.playerId).toBe(reg.playerId);
    expect(ok.token).toBe(reg.token);
  });

  it('keeps at most 5 tokens per account (oldest dropped)', async () => {
    const name = uniqueName('tok');
    const a = await client();
    const first = await a.register(name);
    await a.close();
    for (let i = 0; i < 5; i++) {
      const c = await client();
      await c.login(name);
      await c.close();
    }
    const account = Object.values(srv.ctx.accounts).find((x) => x.name === name);
    expect(account?.tokens.length).toBe(5);
    const d = await client();
    d.send({ t: 'resume', token: first.token });
    expect((await d.next('authError')).error).toMatch(/expired/i);
  });

  it('logout revokes the token and returns the connection to the unauthenticated state', async () => {
    const a = await client();
    const reg = await a.register(uniqueName('out'));
    a.send({ t: 'logout' });
    expect((await a.next('authError')).error).toBe('Logged out');
    expect(srv.ctx.hub.isOnline(reg.playerId)).toBe(false);
    a.send({ t: 'move', heroId: 'h1', x: 1, y: 1 });
    expect((await a.next('error')).error).toBe('Not authenticated');
    const b = await client();
    b.send({ t: 'resume', token: reg.token });
    expect((await b.next('authError')).error).toMatch(/expired/i);
  });

  it('a second connection of the same player replaces the first one', async () => {
    const a = await client();
    const reg = await a.register(uniqueName('kick'));
    const b = await client();
    await b.resume(reg.token);
    const kickNotice = await a.next('notice');
    expect(kickNotice.kind).toBe('bad');
    // authError makes the old client drop its token, so its auto-reconnect cannot kick the new one back.
    expect((await a.next('authError')).error).toMatch(/another window/);
    const closed = await a.closed;
    expect(closed.code).toBe(KICK_CLOSE_CODE);
    expect(srv.ctx.hub.isOnline(reg.playerId)).toBe(true);
    // The replacement connection keeps working (and the old close did not mark the player offline).
    b.send({ t: 'ping', ts: 42 });
    expect((await b.next('pong')).ts).toBe(42);
    expect(srv.ctx.core.hub.connectionOf(reg.playerId)).toBeDefined();
  });

  it('marks players offline and updates lastSeen on disconnect', async () => {
    const a = await client();
    const reg = await a.register(uniqueName('bye'));
    const watcher = await client();
    await watcher.register(uniqueName('see'));
    watcher.drain();
    await a.close();
    const upd = await watcher.next('sync', (m) => m.upserts.some((u) => u.key === `p:${reg.playerId}` && (u.data as { online: boolean }).online === false));
    expect(upd).toBeDefined();
    expect(srv.ctx.hub.isOnline(reg.playerId)).toBe(false);
    expect(srv.ctx.world.players[reg.playerId].lastSeen).toBeGreaterThan(0);
  });
});

describe('message validation', () => {
  it('only accepts register/login/resume/ping before authentication', async () => {
    const c = await client();
    c.send({ t: 'ping', ts: 1 });
    expect((await c.next('pong')).ts).toBe(1);
    for (const msg of [{ t: 'move', heroId: 'h1', x: 1, y: 1 }, { t: 'chat', channel: 'global', text: 'hi' }, { t: 'requestLeaderboard' }, { t: 'logout' }]) {
      c.send(msg);
      expect((await c.next('error')).error).toBe('Not authenticated');
    }
  });

  it('answers malformed, unknown and badly typed messages with errors and keeps the state intact', async () => {
    const c = await client();
    const reg = await c.register(uniqueName('bad'));
    const hero = firstHero(srv.ctx, reg.playerId);
    const before = JSON.stringify(hero);
    const cases: [unknown, RegExp][] = [
      [[1, 2, 3], /JSON objects/],
      ['just a string', /JSON objects/],
      [null, /JSON objects/],
      [{ t: 'teleport', heroId: hero.id }, /Unknown message type/],
      [{ t: '__proto__' }, /Unknown message type/],
      [{ t: 'move', heroId: hero.id, x: 1.5, y: 2 }, /bad x/],
      [{ t: 'move', heroId: hero.id, x: '3', y: 2 }, /bad x/],
      [{ t: 'move', heroId: hero.id, x: 1e300, y: 2 }, /bad x/],
      [{ t: 'move', heroId: hero.id, y: 2 }, /missing x/],
      [{ t: 'move', heroId: 7, x: 1, y: 2 }, /bad heroId/],
      [{ t: 'move', heroId: hero.id, x: -1, y: 2 }, /Invalid target tile/],
      [{ t: 'move', heroId: hero.id, x: srv.ctx.world.map.width, y: 2 }, /Invalid target tile/],
      [{ t: 'move', heroId: '__proto__', x: 1, y: 2 }, /Unknown hero/],
      [{ t: 'move', heroId: 'constructor', x: 1, y: 2 }, /Unknown hero/],
      [{ t: 'build', townId: 'toString', building: 'market' }, /Unknown town/],
      [{ t: 'recruit', townId: 'x', creature: 'militia', count: 1, toHero: 'yes' }, /bad toHero/],
      [{ t: 'transfer', from: { kind: 'army', id: hero.id }, fromSlot: 0, to: { kind: 'hero', id: hero.id }, toSlot: 1 }, /bad from/],
      [{ t: 'levelUp', heroId: hero.id, skill: 5 }, /bad skill/],
      [{ t: 'battleAction', battleId: 'b1', action: 'attack' }, /bad action/],
      [{ t: 'register', name: 'abc', password: 'abcdef', faction: 'dominion' }, /Already logged in/],
      [{ t: 'chat', channel: 'global', text: 'x'.repeat(5000) }, /bad text/],
    ];
    for (const [msg, re] of cases) {
      c.send(msg);
      const err = await c.next('error');
      expect(err.error, JSON.stringify(msg).slice(0, 80)).toMatch(re);
    }
    c.sendRaw('{"t":"move",');
    expect((await c.next('error')).error).toMatch(/invalid JSON/i);
    c.ws.send(Buffer.from([1, 2, 3]), { binary: true });
    expect((await c.next('error')).error).toMatch(/text JSON/i);
    expect(JSON.stringify(hero)).toBe(before);
    c.send({ t: 'ping', ts: 5 });
    expect((await c.next('pong')).ts).toBe(5);
  });

  it('closes connections that send oversized frames; the server keeps running', async () => {
    const c = await client();
    c.sendRaw(JSON.stringify({ t: 'chat', channel: 'global', text: 'x'.repeat(MAX_MESSAGE_BYTES + 100) }));
    const closed = await c.closed;
    expect(closed.code).toBe(1009);
    const d = await client();
    d.send({ t: 'ping', ts: 9 });
    expect((await d.next('pong')).ts).toBe(9);
  });

  it('rate-limits floods (30/s, burst 60) and recovers afterwards', async () => {
    const c = await client();
    for (let i = 0; i < 150; i++) c.send({ t: 'ping', ts: i });
    await c.next('error', (m) => /too many/i.test(m.error));
    await sleep(300);
    const pongs = c.messages.filter((m) => m.t === 'pong').length;
    expect(pongs).toBeGreaterThanOrEqual(55);
    expect(pongs).toBeLessThan(100);
    // Only one rate-limit error per second, not one per dropped message.
    expect(c.messages.filter((m) => m.t === 'error').length).toBe(1);
    await sleep(1100);
    c.drain();
    c.send({ t: 'ping', ts: 999 });
    expect((await c.next('pong')).ts).toBe(999);
  });
});

describe('world capacity', () => {
  it('refuses registration with "The world is full" when no start site is free', async () => {
    const small = await startTestServer();
    const local: TestClient[] = [];
    try {
      const sites = Object.values(small.ctx.world.objects).filter((o) => o.kind === 'town' && o.startSite && o.owner === null);
      expect(sites.length).toBeGreaterThanOrEqual(6);
      for (let i = 0; i < sites.length; i++) {
        const c = await TestClient.connect(small.url);
        local.push(c);
        await c.register(uniqueName('full'));
      }
      const colors = Object.values(small.ctx.world.players).map((p) => p.color).sort((a, b) => a - b);
      expect(colors).toEqual(colors.map((_, i) => i)); // lowest free colors, no duplicates
      const extra = await TestClient.connect(small.url);
      local.push(extra);
      const accounts = Object.keys(small.ctx.accounts).length;
      extra.send({ t: 'register', name: uniqueName('late'), password: TEST_PASSWORD, faction: 'covenant' });
      expect((await extra.next('authError')).error).toBe('The world is full');
      expect(Object.keys(small.ctx.accounts).length).toBe(accounts);
    } finally {
      await Promise.all(local.map((c) => c.close()));
      await small.close();
    }
  });
});

describe('client addresses and the registration limit', () => {
  it('believes X-Forwarded-For only from a local reverse proxy', () => {
    const req = (peer: string | undefined, xff?: string): Parameters<typeof clientAddress>[0] => ({
      socket: { remoteAddress: peer },
      headers: xff === undefined ? {} : { 'x-forwarded-for': xff },
    });
    expect(clientAddress(req('198.51.100.7', '203.0.113.1'))).toBe('198.51.100.7');
    expect(clientAddress(req('127.0.0.1', '203.0.113.1, 10.0.0.1'))).toBe('203.0.113.1');
    expect(clientAddress(req('::ffff:127.0.0.1', '203.0.113.2'))).toBe('203.0.113.2');
    expect(clientAddress(req('::1', ' '))).toBe('::1');
    expect(clientAddress(req('127.0.0.1'))).toBe('127.0.0.1');
    expect(clientAddress(req(undefined))).toBe('unknown');
    expect(isLoopback('127.0.0.1') && isLoopback('::1') && !isLoopback('10.0.0.1')).toBe(true);
  });

  it(`accepts at most ${MAX_REGISTRATIONS_PER_HOUR} new accounts per address and hour`, async () => {
    const big = await startTestServer({ mapSize: 128 });
    const local: TestClient[] = [];
    try {
      const viaProxy = async (ip: string): Promise<TestClient> => {
        const c = await TestClient.connect(big.url, { 'X-Forwarded-For': ip });
        local.push(c);
        return c;
      };
      for (let i = 0; i < MAX_REGISTRATIONS_PER_HOUR; i++) await (await viaProxy('203.0.113.9')).register(uniqueName('lim'));
      const extra = await viaProxy('203.0.113.9');
      const accounts = Object.keys(big.ctx.accounts).length;
      extra.send({ t: 'register', name: uniqueName('lim'), password: TEST_PASSWORD, faction: 'dominion' });
      expect((await extra.next('authError')).error).toBe(REGISTRATION_LIMIT_TEXT);
      expect(Object.keys(big.ctx.accounts).length).toBe(accounts);
      // Other addresses and direct local connections are not affected.
      await (await viaProxy('203.0.113.10')).register(uniqueName('lim'));
      const direct = await TestClient.connect(big.url);
      local.push(direct);
      await direct.register(uniqueName('lim'));
    } finally {
      await Promise.all(local.map((c) => c.close()));
      await big.close();
    }
  });
});
