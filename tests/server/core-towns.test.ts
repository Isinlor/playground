// Server core: town intents (SPEC 2.5 hiring, 2.6 towns): build, recruit, hireHero, trade (NPC market).
import { afterAll, beforeAll, beforeEach, describe, expect, it } from 'vitest';
import type { Hero, Resources, TownObj } from '../../shared/types';
import { START_RESOURCES } from '../../shared/constants';
import { BUILDINGS, START_TOWN_BUILDINGS } from '../../shared/data/buildings';
import { FACTIONS } from '../../shared/data/factions';
import { getCreature } from '../../shared/data/creatures';
import { emptyArmy, heroMaxMovement, npcTradeAmount, weeklyGrowth } from '../../shared/rules';
import {
  TestClient, firstHero, freeTiles, heroesOf, homeTown, placeHero, rollDay, sleep, startTestServer, uniqueName,
  type AuthResult, type TestServer,
} from './helpers';

let srv: TestServer;
let a: { c: TestClient; auth: AuthResult };
let b: { c: TestClient; auth: AuthResult };
let town: TownObj;
let townB: TownObj;
let heroA: Hero;

async function join(prefix: string): Promise<{ c: TestClient; auth: AuthResult }> {
  const c = await TestClient.connect(srv.url);
  const auth = await c.register(uniqueName(prefix), 'dominion');
  return { c, auth };
}

function res(): Resources {
  return srv.ctx.world.players[a.auth.playerId].resources;
}

async function expectError(msg: unknown, re: RegExp | string): Promise<void> {
  await a.c.act(msg);
  const err = await a.c.next('error');
  if (typeof re === 'string') expect(err.error).toBe(re);
  else expect(err.error).toMatch(re);
}

beforeAll(async () => {
  srv = await startTestServer();
  a = await join('twA');
  b = await join('twB');
  town = homeTown(srv.ctx, a.auth.playerId);
  townB = homeTown(srv.ctx, b.auth.playerId);
  heroA = firstHero(srv.ctx, a.auth.playerId);
});

afterAll(async () => {
  await Promise.all([a.c.close(), b.c.close()]);
  await srv.close();
});

beforeEach(async () => {
  srv.ctx.world.players[a.auth.playerId].resources = { ...START_RESOURCES, gold: 50_000, wood: 100, ore: 100 };
  town.buildings = [...START_TOWN_BUILDINGS];
  town.builtToday = false;
  town.garrison = emptyArmy();
  for (const h of heroesOf(srv.ctx, a.auth.playerId)) if (h.id !== heroA.id) delete srv.ctx.world.heroes[h.id];
  placeHero(srv.ctx, heroA.id, town.x, town.y);
  heroA.inBattle = null;
  await sleep(120);
  a.c.drain();
});

describe('build', () => {
  it('pays the cost, adds the building, and allows one building per day', async () => {
    const before = { ...res() };
    await a.c.act({ t: 'build', townId: town.id, building: 'market' });
    expect(town.buildings).toContain('market');
    expect(town.builtToday).toBe(true);
    expect(res().gold).toBe(before.gold - (BUILDINGS.market.cost.gold ?? 0));
    expect(res().wood).toBe(before.wood - (BUILDINGS.market.cost.wood ?? 0));
    expect((await a.c.next('notice')).kind).toBe('good');
    await a.c.until((v) => v.you?.resources.gold === res().gold, 2000, '`you` after building');
    await a.c.until((v) => (v.objects.get(town.id) as TownObj | undefined)?.buildings.includes('market') === true);

    await expectError({ t: 'build', townId: town.id, building: 'guild1' }, /one building can be constructed per day/);
    rollDay(srv.ctx);
    await a.c.act({ t: 'build', townId: town.id, building: 'guild1' });
    expect(town.buildings).toContain('guild1');
  });

  it('a new dwelling adds one week of growth at once', async () => {
    const creature = FACTIONS[town.faction].creatures[2];
    const before = town.available[creature] ?? 0;
    await a.c.act({ t: 'build', townId: town.id, building: 'dwell3' });
    expect(town.buildings).toContain('dwell3');
    expect(town.available[creature]).toBe(before + weeklyGrowth(town, 3));
    expect(weeklyGrowth(town, 3)).toBeGreaterThan(0);
  });

  it('rejects unknown buildings, foreign towns, missing requirements, missing resources and duplicates', async () => {
    await expectError({ t: 'build', townId: town.id, building: 'castle9' }, 'Unknown building');
    await expectError({ t: 'build', townId: town.id, building: 'constructor' }, 'Unknown building');
    await expectError({ t: 'build', townId: townB.id, building: 'market' }, 'You do not own this town');
    await expectError({ t: 'build', townId: 'o999999', building: 'market' }, 'Unknown town');
    await expectError({ t: 'build', townId: heroA.id, building: 'market' }, 'Unknown town');
    await expectError({ t: 'build', townId: town.id, building: 'treasury' }, /Requires/);
    await expectError({ t: 'build', townId: town.id, building: 'tavern' }, 'Already built');
    res().gold = 10;
    await expectError({ t: 'build', townId: town.id, building: 'hall2' }, 'Not enough resources');
    expect(town.buildings).toEqual(START_TOWN_BUILDINGS);
    expect(town.builtToday).toBe(false);
  });
});

describe('recruit', () => {
  it('recruits into the garrison: cost paid, available reduced', async () => {
    const creature = FACTIONS[town.faction].creatures[0];
    town.available[creature] = 10;
    const cost = getCreature(creature).cost.gold ?? 0;
    const gold = res().gold;
    await a.c.act({ t: 'recruit', townId: town.id, creature, count: 4 });
    expect(town.garrison[0]).toEqual({ creature, count: 4 });
    expect(town.available[creature]).toBe(6);
    expect(res().gold).toBe(gold - 4 * cost);
    // Merges into the existing stack.
    await a.c.act({ t: 'recruit', townId: town.id, creature, count: 2 });
    expect(town.garrison[0]).toEqual({ creature, count: 6 });
  });

  it('recruits into the visiting hero (toHero), merging with its stack', async () => {
    const creature = FACTIONS[town.faction].creatures[0];
    town.available[creature] = 10;
    const before = heroA.army.find((s) => s?.creature === creature)?.count ?? 0;
    await a.c.act({ t: 'recruit', townId: town.id, creature, count: 3, toHero: true });
    expect(heroA.army.find((s) => s?.creature === creature)?.count).toBe(before + 3);
    expect(town.garrison.every((s) => s === null)).toBe(true);

    const spot = freeTiles(srv.ctx, town.x, town.y + 3, 3)[0];
    placeHero(srv.ctx, heroA.id, spot.x, spot.y);
    await expectError({ t: 'recruit', townId: town.id, creature, count: 1, toHero: true }, /None of your heroes is visiting/);
  });

  it('validates creature, count, availability, resources and free slots', async () => {
    const creature = FACTIONS[town.faction].creatures[0];
    town.available[creature] = 5;
    await expectError({ t: 'recruit', townId: town.id, creature: 'thornling', count: 1 }, /cannot be recruited here/);
    await expectError({ t: 'recruit', townId: town.id, creature: 'nope', count: 1 }, 'Unknown creature');
    await expectError({ t: 'recruit', townId: town.id, creature: '__proto__', count: 1 }, 'Unknown creature');
    await expectError({ t: 'recruit', townId: town.id, creature, count: 6 }, /Only 5/);
    await expectError({ t: 'recruit', townId: town.id, creature, count: 0 }, 'Invalid count');
    await expectError({ t: 'recruit', townId: town.id, creature, count: 2.5 }, /bad count/);
    await expectError({ t: 'recruit', townId: townB.id, creature, count: 1 }, 'You do not own this town');
    const saved = res().gold;
    res().gold = 0;
    await expectError({ t: 'recruit', townId: town.id, creature, count: 1 }, 'Not enough resources');
    res().gold = saved;
    town.garrison = ['longbowman', 'shieldwarden', 'lancer', 'sunpriest', 'skyguard', 'colossus', 'thornling'].map((c) => ({ creature: c, count: 1 }));
    await expectError({ t: 'recruit', townId: town.id, creature, count: 1 }, /no free slot/);
    expect(town.available[creature]).toBe(5);
    expect(res().gold).toBe(saved);
  });
});

describe('hireHero', () => {
  it('hires the offer next to the occupied gate with full movement and a hire army; the offer is replaced', async () => {
    const offer = town.tavernOffers[0];
    const gold = res().gold;
    const count = heroesOf(srv.ctx, a.auth.playerId).length;
    await a.c.act({ t: 'hireHero', townId: town.id, offer: 0 });
    const heroes = heroesOf(srv.ctx, a.auth.playerId);
    expect(heroes.length).toBe(count + 1);
    const hired = heroes[heroes.length - 1];
    expect(hired.name).toBe(offer.name);
    expect(hired.heroClass).toBe(offer.heroClass);
    expect(res().gold).toBe(gold - srv.ctx.config.heroCost);
    expect(Math.max(Math.abs(hired.x - town.x), Math.abs(hired.y - town.y))).toBeLessThanOrEqual(2);
    expect(hired.x === town.x && hired.y === town.y).toBe(false); // heroA stands on the gate
    expect(hired.movement).toBe(heroMaxMovement(hired));
    expect(hired.army[0]?.creature).toBe(FACTIONS[offer.faction].creatures[0]);
    expect(hired.army[0]?.count).toBeGreaterThanOrEqual(4);
    expect(town.tavernOffers[0].name).not.toBe(offer.name);
    await a.c.until((v) => v.heroes.has(hired.id), 2000, 'hired hero synced');

    // The gate itself when it is free.
    placeHero(srv.ctx, heroA.id, hired.x, hired.y + 1);
    delete srv.ctx.world.heroes[hired.id];
    await a.c.act({ t: 'hireHero', townId: town.id, offer: 1 });
    const second = heroesOf(srv.ctx, a.auth.playerId).find((h) => h.id !== heroA.id);
    expect(second && { x: second.x, y: second.y }).toEqual({ x: town.x, y: town.y });
  });

  it('enforces tavern, offer index, gold and the hero limit', async () => {
    await expectError({ t: 'hireHero', townId: town.id, offer: 2 }, 'Invalid offer');
    await expectError({ t: 'hireHero', townId: town.id, offer: -1 }, 'Invalid offer');
    await expectError({ t: 'hireHero', townId: townB.id, offer: 0 }, 'You do not own this town');
    res().gold = srv.ctx.config.heroCost - 1;
    await expectError({ t: 'hireHero', townId: town.id, offer: 0 }, /costs/);
    res().gold = 1_000_000;
    while (heroesOf(srv.ctx, a.auth.playerId).length < srv.ctx.config.maxHeroes) {
      await a.c.act({ t: 'hireHero', townId: town.id, offer: 0 });
    }
    await expectError({ t: 'hireHero', townId: town.id, offer: 0 }, /cannot lead more than/);
    town.buildings = town.buildings.filter((x) => x !== 'tavern');
    await expectError({ t: 'hireHero', townId: town.id, offer: 0 }, 'This town has no tavern');
    expect(heroesOf(srv.ctx, a.auth.playerId).length).toBe(srv.ctx.config.maxHeroes);
  });
});

describe('trade (NPC market)', () => {
  it('trades at the market rate, better with more markets', async () => {
    town.buildings.push('market');
    const before = { ...res() };
    await a.c.act({ t: 'trade', townId: town.id, give: 'wood', get: 'gold', amount: 10 });
    const got = npcTradeAmount('wood', 'gold', 10, 1);
    expect(got).toBe(500);
    expect(res().wood).toBe(before.wood - 10);
    expect(res().gold).toBe(before.gold + got);

    // A second own town with a market improves the rate (60%).
    const prevOwner = townB.owner;
    const prevBuildings = [...townB.buildings];
    townB.owner = a.auth.playerId;
    townB.buildings.push('market');
    const gold = res().gold;
    await a.c.act({ t: 'trade', townId: town.id, give: 'wood', get: 'gold', amount: 10 });
    expect(res().gold).toBe(gold + npcTradeAmount('wood', 'gold', 10, 2));
    expect(npcTradeAmount('wood', 'gold', 10, 2)).toBe(600);
    townB.owner = prevOwner;
    townB.buildings = prevBuildings;
  });

  it('rejects trades without a market, with equal resources, without funds or yielding nothing', async () => {
    await expectError({ t: 'trade', townId: town.id, give: 'wood', get: 'gold', amount: 1 }, 'This town has no marketplace');
    town.buildings.push('market');
    await expectError({ t: 'trade', townId: town.id, give: 'wood', get: 'wood', amount: 1 }, 'Choose two different resources');
    await expectError({ t: 'trade', townId: town.id, give: 'wood', get: 'mithril', amount: 1 }, 'Unknown resource');
    await expectError({ t: 'trade', townId: town.id, give: 'wood', get: 'gold', amount: 0 }, 'Invalid amount');
    await expectError({ t: 'trade', townId: town.id, give: 'wood', get: 'gold', amount: 1_000_000 }, /Not enough Wood/);
    await expectError({ t: 'trade', townId: town.id, give: 'gold', get: 'aether', amount: 100 }, /too small/);
    await expectError({ t: 'trade', townId: townB.id, give: 'wood', get: 'gold', amount: 1 }, 'You do not own this town');
    expect(res().wood).toBe(100);
  });
});
