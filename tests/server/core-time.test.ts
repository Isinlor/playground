// Server core: game time (SPEC 2.1): day rollover effects, income for online and offline players, new
// week growth, catch-up after downtime, clock jumps and real-time rollover with short days.
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import type { DwellingObj, Hero, MonsterObj, ResourceCost, Resources, TownObj, WellObj } from '../../shared/types';
import { RESOURCE_IDS } from '../../shared/types';
import { getCreature } from '../../shared/data/creatures';
import { FACTIONS } from '../../shared/data/factions';
import { dailyIncome, heroManaRegen, heroMaxMana, heroMaxMovement, weeklyGrowth } from '../../shared/rules';
import { MAX_CATCH_UP_DAYS } from '../../server/game/time';
import {
  TestClient, addObject, firstHero, freeTiles, homeTown, rollDay, sleep, startTestServer, uniqueName,
  type AuthResult, type TestServer,
} from './helpers';

function compact(inc: Resources): ResourceCost {
  const out: ResourceCost = {};
  for (const r of RESOURCE_IDS) if (inc[r] !== 0) out[r] = inc[r];
  return out;
}

describe('day and week rollover', () => {
  let srv: TestServer;
  let a: { c: TestClient; auth: AuthResult };
  let bName: string;
  let bId: string;

  beforeAll(async () => {
    srv = await startTestServer();
    const c = await TestClient.connect(srv.url);
    a = { c, auth: await c.register(uniqueName('tiA'), 'covenant') };
    // B registers and goes offline: it must still be paid.
    const cb = await TestClient.connect(srv.url);
    bName = uniqueName('tiB');
    bId = (await cb.register(bName, 'sylvan')).playerId;
    await cb.close();
    await sleep(100);
    expect(srv.ctx.hub.isOnline(bId)).toBe(false);
  });

  afterAll(async () => {
    await a.c.close();
    await srv.close();
  });

  it('a new day refreshes heroes, towns and wells and pays income to online and offline players', async () => {
    const ctx = srv.ctx;
    const heroA = firstHero(ctx, a.auth.playerId);
    const heroB = firstHero(ctx, bId);
    const townA = homeTown(ctx, a.auth.playerId);
    heroA.movement = 0;
    heroA.mana = 0;
    heroB.movement = 3;
    heroB.mana = heroMaxMana(heroB);
    townA.builtToday = true;
    const spot = freeTiles(ctx, townA.x, townA.y + 4, 8)[0];
    const well = addObject<WellObj>(ctx, { kind: 'well', x: spot.x, y: spot.y, visitedToday: [heroA.id] });

    const objects = Object.values(ctx.world.objects);
    const heroes = Object.values(ctx.world.heroes);
    const incA = dailyIncome(a.auth.playerId, objects, heroes);
    const incB = dailyIncome(bId, objects, heroes);
    expect(incA.gold).toBeGreaterThan(0);
    const resA = { ...ctx.world.players[a.auth.playerId].resources };
    const resB = { ...ctx.world.players[bId].resources };
    const day0 = ctx.world.day;
    a.c.drain();

    expect(rollDay(ctx)).toBe(day0 + 1);
    expect(heroA.movement).toBe(heroMaxMovement(heroA));
    expect(heroA.mana).toBe(Math.min(heroMaxMana(heroA), heroManaRegen(heroA)));
    expect(heroB.movement).toBe(heroMaxMovement(heroB));
    expect(heroB.mana).toBe(heroMaxMana(heroB));
    expect(townA.builtToday).toBe(false);
    expect(well.visitedToday).toEqual([]);
    for (const r of RESOURCE_IDS) {
      expect(ctx.world.players[a.auth.playerId].resources[r]).toBe(resA[r] + incA[r]);
      expect(ctx.world.players[bId].resources[r]).toBe(resB[r] + incB[r]);
    }

    const time = await a.c.next('time');
    expect(time.time.day).toBe(day0 + 1);
    expect(time.time.dayLengthMs).toBe(ctx.config.dayLengthMs);
    const ev = await a.c.next('event', (m) => m.event.type === 'newDay');
    expect(ev.event).toMatchObject({ type: 'newDay', day: day0 + 1, income: compact(incA) });
    // The event follows the state it describes: `you` with the new resources arrived first.
    const youIdx = a.c.messages.findIndex((m) => m.t === 'you' && m.you.resources.gold === resA.gold + incA.gold);
    expect(youIdx).toBeGreaterThanOrEqual(0);
    expect(youIdx).toBeLessThan(a.c.messages.indexOf(ev));
    expect(a.c.view.you?.resources.gold).toBe(resA.gold + incA.gold);
    await a.c.until((v) => (v.heroes.get(heroA.id) as Hero | undefined)?.movement === heroMaxMovement(heroA), 2000, 'hero movement synced');
    // No event is stored for the offline player: logging in later does not replay it.
    const cb = await TestClient.connect(srv.url);
    await cb.login(bName, 'secret-pass');
    await cb.expectNone('event', 300, (m) => m.event.type === 'newDay');
    await cb.close();
    delete ctx.world.objects[well.id];
    ctx.markDirty();
  });

  it('a new week grows towns, map dwellings and monsters and re-rolls tavern offers', async () => {
    const ctx = srv.ctx;
    const townA = homeTown(ctx, a.auth.playerId);
    const neutral = Object.values(ctx.world.objects).find((o): o is TownObj => o.kind === 'town' && o.owner === null && !o.startSite);
    if (!neutral) throw new Error('no neutral town');
    const towns = [townA, neutral];
    const expected = towns.map((t) => {
      const avail: Record<string, number> = { ...t.available };
      for (let tier = 1; tier <= 7; tier++) {
        const g = weeklyGrowth(t, tier);
        if (g > 0) {
          const c = FACTIONS[t.faction].creatures[tier - 1];
          avail[c] = (avail[c] ?? 0) + g;
        }
      }
      return avail;
    });
    expect(Object.keys(expected[0]).length).toBeGreaterThan(0);

    const dwellings = Object.values(ctx.world.objects).filter((o): o is DwellingObj => o.kind === 'dwelling');
    expect(dwellings.length).toBeGreaterThan(0);
    const d0 = dwellings[0];
    const g0 = getCreature(d0.creature).growth;
    d0.available = 2 * g0 - 1; // capped at 2 * growth
    const d1 = dwellings[1] ?? null;
    if (d1) d1.available = 0;
    const monsters = Object.values(ctx.world.objects).filter((o): o is MonsterObj => o.kind === 'monster');
    expect(monsters.length).toBeGreaterThan(1);
    monsters[0].count = 15;
    monsters[1].count = 990;
    const offersBefore = townA.tavernOffers;
    ctx.world.day = 7;
    a.c.drain();

    expect(rollDay(ctx)).toBe(8);
    towns.forEach((t, i) => expect(t.available).toEqual(expected[i]));
    expect(d0.available).toBe(2 * g0);
    if (d1) expect(d1.available).toBe(getCreature(d1.creature).growth);
    expect(monsters[0].count).toBe(17);
    expect(monsters[1].count).toBe(999);
    expect(townA.tavernOffers).not.toBe(offersBefore);
    expect(townA.tavernOffers.length).toBe(2);
    expect(townA.tavernOffers[0].faction).toBe(townA.faction);
    const heroNames = new Set(Object.values(ctx.world.heroes).map((h) => h.name));
    for (const o of townA.tavernOffers) expect(heroNames.has(o.name)).toBe(false);

    const week = await a.c.next('event', (m) => m.event.type === 'newWeek');
    expect(week.event).toMatchObject({ type: 'newWeek', week: 2 });
    await a.c.next('event', (m) => m.event.type === 'newDay' && m.event.day === 8);
    // An ordinary day does not grow anything.
    const count = monsters[0].count;
    rollDay(ctx);
    expect(monsters[0].count).toBe(count);
    await a.c.expectNone('event', 300, (m) => m.event.type === 'newWeek');
  });

  it('catches up at most 7 missed days after downtime and re-aligns the day start', () => {
    const ctx = srv.ctx;
    const len = ctx.config.dayLengthMs;
    const now = Date.now();
    const day0 = ctx.world.day;
    ctx.world.dayStartedAt = now - 10.5 * len;
    ctx.game.tick(now);
    expect(ctx.world.day).toBe(day0 + MAX_CATCH_UP_DAYS);
    expect(ctx.world.dayStartedAt).toBe(now - 0.5 * len);
    ctx.game.tick(now);
    expect(ctx.world.day).toBe(day0 + MAX_CATCH_UP_DAYS);
  });

  it('a clock that jumped backwards restarts the current day; invalid clocks are ignored', () => {
    const ctx = srv.ctx;
    const len = ctx.config.dayLengthMs;
    const now = Date.now();
    const day0 = ctx.world.day;
    ctx.world.dayStartedAt = now + 5 * len;
    ctx.game.tick(now);
    expect(ctx.world.day).toBe(day0);
    expect(ctx.world.dayStartedAt).toBe(now);
    for (const bad of [NaN, Infinity, -Infinity]) ctx.game.tick(bad);
    expect(ctx.world.day).toBe(day0);
    expect(ctx.world.dayStartedAt).toBe(now);
  });
});

describe('real-time rollover', () => {
  let srv: TestServer;

  beforeAll(async () => {
    srv = await startTestServer({ dayLengthMs: 600 });
  });

  afterAll(async () => {
    await srv.close();
  });

  it('days roll over on their own and clients get time + newDay', async () => {
    const c = await TestClient.connect(srv.url);
    try {
      const auth = await c.register(uniqueName('tiR'));
      const first = await c.next('time');
      expect(first.time.dayLengthMs).toBe(600);
      expect(Math.abs(first.time.serverNow - Date.now())).toBeLessThan(2000);
      const hero = firstHero(srv.ctx, auth.playerId);
      hero.movement = 0;
      const next = await c.next('time', (m) => m.time.day > first.time.day, 4000);
      expect(next.time.dayStartedAt).toBeGreaterThan(first.time.dayStartedAt);
      await c.next('event', (m) => m.event.type === 'newDay', 2000);
      expect(hero.movement).toBe(heroMaxMovement(hero));
    } finally {
      await c.close();
    }
  });
});
