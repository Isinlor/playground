// Per-address limits of the session hub: open sockets and failed password logins over all sockets of one
// address. Remote addresses are simulated with X-Forwarded-For, which the server believes from loopback.
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import {
  LOGIN_LOCK_TEXT, MAX_CONNECTIONS_PER_ADDRESS, MAX_LOGIN_FAILURES_PER_ADDRESS, POLICY_CLOSE_CODE,
} from '../../server/session';
import { TestClient, startTestServer, uniqueName, type TestServer } from './helpers';

let srv: TestServer;

beforeAll(async () => {
  srv = await startTestServer({ mapSize: 64 });
});

afterAll(async () => {
  await srv?.close();
});

describe('per-address limits', () => {
  it(`allows ${MAX_CONNECTIONS_PER_ADDRESS} open sockets per address and closes the next one`, async () => {
    const ip = { 'X-Forwarded-For': '203.0.113.7' };
    const open: TestClient[] = [];
    try {
      for (let i = 0; i < MAX_CONNECTIONS_PER_ADDRESS; i++) open.push(await TestClient.connect(srv.url, ip));
      const extra = await TestClient.connect(srv.url, ip);
      expect((await extra.closed).code).toBe(POLICY_CLOSE_CODE);

      // Another address is not affected, and a freed slot can be used again.
      const other = await TestClient.connect(srv.url, { 'X-Forwarded-For': '203.0.113.8' });
      other.send({ t: 'ping', ts: 1 });
      await other.next('pong');
      await other.close();
      await open.pop()!.close();
      const again = await TestClient.connect(srv.url, ip);
      again.send({ t: 'ping', ts: 2 });
      await again.next('pong');
      open.push(again);
    } finally {
      await Promise.all(open.map((c) => c.close()));
    }
  });

  it('locks password logins from an address after too many failures over several sockets', async () => {
    const name = uniqueName('lk');
    const owner = await TestClient.connect(srv.url);
    await owner.register(name, 'sylvan');
    await owner.close();

    const ip = { 'X-Forwarded-For': '198.51.100.23' };
    let failures = 0;
    while (failures < MAX_LOGIN_FAILURES_PER_ADDRESS) {
      // Each socket is closed after its own 10 failures; the address keeps counting across sockets.
      const c = await TestClient.connect(srv.url, ip);
      for (let i = 0; i < 10 && failures < MAX_LOGIN_FAILURES_PER_ADDRESS; i++) {
        c.send({ t: 'login', name, password: `wrong-${failures}` });
        expect((await c.next('authError', undefined, 10_000)).error).toBe('Invalid name or password');
        failures++;
      }
      await c.close();
    }

    // Now even the right password is refused from that address...
    const locked = await TestClient.connect(srv.url, ip);
    locked.send({ t: 'login', name, password: 'secret-pass' });
    expect((await locked.next('authError', undefined, 10_000)).error).toBe(LOGIN_LOCK_TEXT);
    await locked.close();

    // ...but the owner logs in from another address.
    const home = await TestClient.connect(srv.url, { 'X-Forwarded-For': '198.51.100.99' });
    const res = await home.login(name);
    expect(res.name).toBe(name);
    await home.close();
  });
});
