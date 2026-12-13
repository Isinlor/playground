// A full world makes room for newcomers by retiring the realm whose owner has been away the longest
// (config.dormantDays). A 64x64 world has 6 start sites.
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import type { MineObj } from '../../shared/types';
import type { S2C } from '../../shared/protocol';
import type { ServerConfig } from '../../server/types';
import { loadConfig, DEFAULT_DORMANT_DAYS } from '../../server/config';
import { findDormantRealm } from '../../server/game/players';
import { NO_REALM_TEXT } from '../../server/session';
import { TEST_PASSWORD, TestClient, heroesOf, homeTown, startTestServer, uniqueName, type TestServer } from './helpers';

const DAY = 86_400_000;
let srv: TestServer;
const players: { name: string; id: string; client: TestClient | null }[] = [];

async function registerExpectingError(name: string): Promise<string> {
  const c = await TestClient.connect(srv.url);
  c.send({ t: 'register', name, password: TEST_PASSWORD, faction: 'sylvan' });
  const err = await c.next('authError');
  await c.close();
  return err.error;
}

function awayFor(id: string, days: number): void {
  srv.ctx.world.players[id].lastSeen = srv.ctx.now() - days * DAY;
}

beforeAll(async () => {
  srv = await startTestServer({ mapSize: 64, dormantDays: 14 } as Partial<ServerConfig>);
  for (let i = 0; i < 6; i++) {
    const name = uniqueName('dm');
    const client = await TestClient.connect(srv.url);
    const auth = await client.register(name, i % 2 ? 'sylvan' : 'dominion');
    players.push({ name, id: auth.playerId, client });
  }
}, 60_000);

afterAll(async () => {
  for (const p of players) await p.client?.close();
  await srv?.close();
});

describe('dormant realms', () => {
  it('refuses a newcomer when every realm is active', async () => {
    expect(Object.values(srv.ctx.world.objects).filter((o) => o.kind === 'town' && o.startSite && o.owner === null)).toHaveLength(0);
    expect(await registerExpectingError(uniqueName('nw'))).toBe('The world is full');
  });

  it('never retires an online player, a player in battle, or one away for less than dormantDays', async () => {
    const [a, b] = players;
    awayFor(a.id, 30); // online
    expect(findDormantRealm(srv.ctx)).toBeNull();

    await b.client!.close();
    b.client = null;
    await new Promise((r) => setTimeout(r, 100));
    awayFor(b.id, 13);
    expect(findDormantRealm(srv.ctx)).toBeNull();

    awayFor(b.id, 15);
    const hero = heroesOf(srv.ctx, b.id)[0];
    hero.inBattle = 'b-fake';
    expect(findDormantRealm(srv.ctx)).toBeNull();
    hero.inBattle = null;
    expect(findDormantRealm(srv.ctx)?.id).toBe(b.id);
    awayFor(a.id, 0);
  });

  it("gives a newcomer the start site of the longest-absent realm and releases that realm's holdings", async () => {
    const [watcher, b, c] = players;
    const ctx = srv.ctx;
    // c is away too, but not as long as b: b goes first.
    await c.client!.close();
    c.client = null;
    await new Promise((r) => setTimeout(r, 100));
    awayFor(c.id, 20);
    awayFor(b.id, 40);

    // b leads an alliance with the watcher: the watcher takes over the lead.
    const alliance = { id: 'al-dormant', name: 'Old Guard', tag: 'OG', leader: b.id, members: [b.id, watcher.id], invites: [], createdAt: 0 };
    ctx.world.alliances[alliance.id] = alliance as never;
    ctx.world.players[b.id].allianceId = alliance.id;
    ctx.world.players[watcher.id].allianceId = alliance.id;

    const bTown = homeTown(ctx, b.id);
    const bHeroIds = heroesOf(ctx, b.id).map((h) => h.id);
    const mine = Object.values(ctx.world.objects).find((o): o is MineObj => o.kind === 'mine')!;
    mine.owner = b.id;
    bTown.buildings.push('marketplace' as never);

    const name = uniqueName('nw');
    const newcomer = await TestClient.connect(srv.url);
    const auth = await newcomer.register(name, 'covenant');
    players.push({ name, id: auth.playerId, client: newcomer });

    expect(ctx.world.players[auth.playerId].homeTownId).toBe(bTown.id);
    expect(bTown.owner).toBe(auth.playerId);
    expect(bTown.faction).toBe('covenant');
    expect(bTown.buildings).not.toContain('marketplace');
    for (const id of bHeroIds) expect(ctx.world.heroes[id]).toBeUndefined();
    expect(mine.owner).toBeNull();
    expect(ctx.world.players[b.id]).toBeDefined();
    expect(ctx.world.players[b.id].homeTownId).toBeNull();
    // c keeps its realm.
    expect(homeTown(ctx, c.id).owner).toBe(c.id);
    expect(ctx.world.players[b.id].allianceId).toBeNull();
    expect(ctx.world.alliances[alliance.id].members).toEqual([watcher.id]);
    expect(ctx.world.alliances[alliance.id].leader).toBe(watcher.id);

    const line = await watcher.client!.waitFor(
      (m: S2C) => m.t === 'chat' && m.messages.some((x) => x.channel === 'system' && x.text.includes(`banners of ${b.name}`)),
    );
    expect(line).toBeTruthy();
  });

  it('lets a retired player log in and start over once a site can be freed', async () => {
    const [, b, c] = players;
    const ctx = srv.ctx;
    const back = await TestClient.connect(srv.url);
    await back.login(b.name);
    b.client = back;
    expect(heroesOf(ctx, b.id)).toHaveLength(0);
    expect((await back.next('notice', (m) => m.text === NO_REALM_TEXT)).kind).toBe('info');

    // Only c is dormant now: b's restart retires c and takes its start site.
    const cTown = homeTown(ctx, c.id);
    await back.act({ t: 'restart', faction: 'sylvan' });
    expect(ctx.world.players[b.id].homeTownId).toBe(cTown.id);
    expect(cTown.owner).toBe(b.id);
    expect(heroesOf(ctx, b.id)).toHaveLength(1);
    expect(ctx.world.players[c.id].homeTownId).toBeNull();

    // Nobody else is dormant: the next newcomer is turned away.
    expect(await registerExpectingError(uniqueName('nw'))).toBe('The world is full');
  });
});

describe('DORMANT_DAYS', () => {
  it('defaults to 14, accepts 0 (never) and ignores junk', () => {
    expect(DEFAULT_DORMANT_DAYS).toBe(14);
    expect(loadConfig({}, {}).dormantDays).toBe(14);
    expect(loadConfig({}, { DORMANT_DAYS: '0' }).dormantDays).toBe(0);
    expect(loadConfig({}, { DORMANT_DAYS: '30' }).dormantDays).toBe(30);
    expect(loadConfig({}, { DORMANT_DAYS: 'soon' }).dormantDays).toBe(14);
    expect(loadConfig({}, { DORMANT_DAYS: '-5' }).dormantDays).toBe(0);
  });
});
