// Server core: army transfers (SPEC 2.7) and dismissing heroes (SPEC 2.5).
import { afterAll, beforeAll, beforeEach, describe, expect, it } from 'vitest';
import type { Hero, TownObj } from '../../shared/types';
import { emptyArmy, newHero } from '../../shared/rules';
import {
  TestClient, firstHero, freeTiles, heroesOf, homeTown, placeHero, setArmy, sleep, startTestServer, uniqueName,
  type AuthResult, type TestServer,
} from './helpers';

let srv: TestServer;
let a: { c: TestClient; auth: AuthResult };
let b: { c: TestClient; auth: AuthResult };
let town: TownObj;
let heroA: Hero;
let heroB: Hero;
let second: Hero;

async function join(prefix: string): Promise<{ c: TestClient; auth: AuthResult }> {
  const c = await TestClient.connect(srv.url);
  const auth = await c.register(uniqueName(prefix), 'dominion');
  return { c, auth };
}

const hero = (id: string) => ({ kind: 'hero' as const, id });
const garrison = (id: string) => ({ kind: 'garrison' as const, id });

async function transfer(from: unknown, fromSlot: number, to: unknown, toSlot: number, count?: number): Promise<void> {
  await a.c.act({ t: 'transfer', from, fromSlot, to, toSlot, ...(count === undefined ? {} : { count }) });
}

async function expectError(msg: unknown, re: RegExp | string): Promise<void> {
  await a.c.act(msg);
  const err = await a.c.next('error');
  if (typeof re === 'string') expect(err.error).toBe(re);
  else expect(err.error).toMatch(re);
}

beforeAll(async () => {
  srv = await startTestServer();
  a = await join('arA');
  b = await join('arB');
  town = homeTown(srv.ctx, a.auth.playerId);
  heroA = firstHero(srv.ctx, a.auth.playerId);
  heroB = firstHero(srv.ctx, b.auth.playerId);
});

afterAll(async () => {
  await Promise.all([a.c.close(), b.c.close()]);
  await srv.close();
});

beforeEach(async () => {
  for (const h of heroesOf(srv.ctx, a.auth.playerId)) if (h.id !== heroA.id) delete srv.ctx.world.heroes[h.id];
  placeHero(srv.ctx, heroA.id, town.x, town.y);
  heroA.inBattle = null;
  setArmy(srv.ctx, heroA.id, [['militia', 20], ['longbowman', 5]]);
  town.garrison = emptyArmy();
  const spot = freeTiles(srv.ctx, town.x, town.y + 1, 2)[0];
  second = newHero({ id: srv.ctx.newId('h'), owner: a.auth.playerId, name: 'Squire', heroClass: heroA.heroClass, portrait: 2, x: spot.x, y: spot.y });
  second.army = emptyArmy();
  second.army[0] = { creature: 'militia', count: 3 };
  srv.ctx.world.heroes[second.id] = second;
  srv.ctx.world.battleMeta = {};
  srv.ctx.markDirty();
  await sleep(120);
  a.c.drain();
});

describe('within one army', () => {
  it('moves to an empty slot, splits, merges and swaps', async () => {
    await transfer(hero(heroA.id), 0, hero(heroA.id), 3);
    expect(heroA.army[0]).toBeNull();
    expect(heroA.army[3]).toEqual({ creature: 'militia', count: 20 });
    await transfer(hero(heroA.id), 3, hero(heroA.id), 0, 5);
    expect(heroA.army[0]).toEqual({ creature: 'militia', count: 5 });
    expect(heroA.army[3]).toEqual({ creature: 'militia', count: 15 });
    await transfer(hero(heroA.id), 0, hero(heroA.id), 3);
    expect(heroA.army[0]).toBeNull();
    expect(heroA.army[3]).toEqual({ creature: 'militia', count: 20 });
    await transfer(hero(heroA.id), 3, hero(heroA.id), 1);
    expect(heroA.army[1]).toEqual({ creature: 'militia', count: 20 });
    expect(heroA.army[3]).toEqual({ creature: 'longbowman', count: 5 });
    await a.c.until((v) => JSON.stringify((v.heroes.get(heroA.id) as Hero | undefined)?.army) === JSON.stringify(heroA.army), 2000, 'army synced');
  });

  it('rejects partial swaps, empty or equal slots and bad numbers', async () => {
    const before = JSON.stringify(heroA.army);
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(heroA.id), toSlot: 1, count: 3 }, 'Those slots hold different creatures');
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 4, to: hero(heroA.id), toSlot: 1 }, 'That slot is empty');
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(heroA.id), toSlot: 0 }, 'Nothing to transfer');
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 7, to: hero(heroA.id), toSlot: 1 }, 'Invalid slot');
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: -1, to: hero(heroA.id), toSlot: 1 }, 'Invalid slot');
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(heroA.id), toSlot: 3, count: 0 }, 'Invalid count');
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(heroA.id), toSlot: 3, count: 21 }, 'Invalid count');
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(heroA.id), toSlot: 3, count: 1.5 }, /bad count/);
    expect(JSON.stringify(heroA.army)).toBe(before);
  });
});

describe('between armies', () => {
  it('hero <-> garrison only inside that town; a hero keeps at least one creature', async () => {
    setArmy(srv.ctx, heroA.id, [['militia', 20]]);
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: garrison(town.id), toSlot: 0 }, 'A hero must keep at least one creature');
    await transfer(hero(heroA.id), 0, garrison(town.id), 0, 19);
    expect(town.garrison[0]).toEqual({ creature: 'militia', count: 19 });
    expect(heroA.army[0]).toEqual({ creature: 'militia', count: 1 });
    await transfer(garrison(town.id), 0, hero(heroA.id), 0);
    expect(town.garrison[0]).toBeNull();
    expect(heroA.army[0]).toEqual({ creature: 'militia', count: 20 });
    await a.c.until((v) => ((v.objects.get(town.id) as TownObj | undefined)?.garrison[0] ?? null) === null);

    placeHero(srv.ctx, heroA.id, second.x + 1, second.y);
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: garrison(town.id), toSlot: 0, count: 1 }, /must be in/);
  });

  it('hero <-> hero only when standing next to each other', async () => {
    placeHero(srv.ctx, heroA.id, second.x + 1, second.y);
    await transfer(hero(heroA.id), 0, hero(second.id), 0, 5);
    expect(second.army[0]).toEqual({ creature: 'militia', count: 8 });
    expect(heroA.army[0]).toEqual({ creature: 'militia', count: 15 });
    await expectError({ t: 'transfer', from: hero(second.id), fromSlot: 0, to: hero(heroA.id), toSlot: 0 }, 'A hero must keep at least one creature');
    placeHero(srv.ctx, heroA.id, second.x + 2, second.y);
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(second.id), toSlot: 0, count: 1 }, 'The heroes must stand next to each other');
  });

  it('rejects foreign armies, two garrisons, heroes in battle and besieged garrisons', async () => {
    const townB = homeTown(srv.ctx, b.auth.playerId);
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(heroB.id), toSlot: 0, count: 1 }, 'Unknown hero');
    await expectError({ t: 'transfer', from: garrison(townB.id), fromSlot: 0, to: hero(heroA.id), toSlot: 0 }, 'You do not own this town');
    await expectError({ t: 'transfer', from: hero('constructor'), fromSlot: 0, to: hero(heroA.id), toSlot: 0 }, 'Unknown hero');
    const prev = townB.owner;
    townB.owner = a.auth.playerId;
    town.garrison[0] = { creature: 'militia', count: 2 };
    await expectError({ t: 'transfer', from: garrison(town.id), fromSlot: 0, to: garrison(townB.id), toSlot: 0 }, 'Garrisons of different towns cannot exchange troops');
    townB.owner = prev;
    heroA.inBattle = 'b-x';
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: hero(heroA.id), toSlot: 3 }, /in battle/);
    heroA.inBattle = null;
    srv.ctx.world.battleMeta['b-siege'] = {
      battleId: 'b-siege', kind: 'town', attackerHeroId: heroB.id, attackerPlayerId: b.auth.playerId,
      defender: { type: 'garrison', townId: town.id, playerId: a.auth.playerId }, x: town.x, y: town.y + 1, startedAt: 0, lastActionAt: 0,
    };
    await expectError({ t: 'transfer', from: hero(heroA.id), fromSlot: 0, to: garrison(town.id), toSlot: 1, count: 1 }, /under siege/);
    delete srv.ctx.world.battleMeta['b-siege'];
  });
});

describe('dismissHero', () => {
  it('removes the hero (army lost); the last hero may only go while the player owns a town', async () => {
    await a.c.act({ t: 'dismissHero', heroId: second.id });
    expect(srv.ctx.world.heroes[second.id]).toBeUndefined();
    await a.c.until((v) => !v.heroes.has(second.id), 2000, 'dismissed hero removed from the view');

    // B owns no town: its only hero must stay.
    const townB = homeTown(srv.ctx, b.auth.playerId);
    townB.owner = null;
    await b.c.act({ t: 'dismissHero', heroId: heroB.id });
    expect((await b.c.next('error')).error).toMatch(/keep at least one hero/);
    expect(srv.ctx.world.heroes[heroB.id]).toBeDefined();
    townB.owner = b.auth.playerId;

    await expectError({ t: 'dismissHero', heroId: heroB.id }, 'Unknown hero');
    heroA.inBattle = 'b-x';
    await expectError({ t: 'dismissHero', heroId: heroA.id }, /in battle/);
    heroA.inBattle = null;
  });
});
