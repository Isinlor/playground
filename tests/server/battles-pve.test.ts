// Battle manager (agent: server-battles): monster battles started through `move`, auto play, rewards,
// the visit interaction after a guard fight, defeat, retreat, soulharvest, idle auto, mana write-back,
// one battle per player, invalid actions and reconnects. Real server on port 0, real ws clients.
import { afterAll, afterEach, beforeAll, describe, expect, it } from 'vitest';
import type { Hero, ResourceObj } from '../../shared/types';
import { FACTIONS } from '../../shared/data/factions';
import { armyTotal, heroManaRegen, heroMaxMana, newHero } from '../../shared/rules';
import { IDLE_AUTO_TEXT } from '../../server/battles';
import { validateMessage } from '../../server/session';
import {
  TestClient, addObject, homeTown, placeHero, rollDay, setArmy, startTestServer, type TestServer,
} from './helpers';
import { act, addMonster, battleOver, fightOnAuto, joinPlayer, nextBattle, prepareArena, type Joined } from './battles-fixtures';

let srv: TestServer;
const clients: TestClient[] = [];

beforeAll(async () => {
  // Every test registers its own players: a 128x128 world has 21 start sites.
  srv = await startTestServer({ mapSize: 128 });
});

afterEach(async () => {
  await Promise.all(clients.splice(0).map((c) => c.close()));
});

afterAll(async () => {
  await srv.close();
});

async function join(faction: Parameters<typeof joinPlayer>[1] = 'dominion'): Promise<Joined> {
  const j = await joinPlayer(srv, faction);
  clients.push(j.c);
  return j;
}

function heroNow(id: string): Hero {
  return srv.ctx.world.heroes[id];
}

/** Puts the hero next to a fresh monster group in a clean arena; returns the monster. */
function setupFight(hero: Hero, army: [string, number][], creature: string, count: number) {
  const a = prepareArena(srv);
  setArmy(srv.ctx, hero.id, army);
  placeHero(srv.ctx, hero.id, a.x + 1, a.y + 2);
  return { arena: a, monster: addMonster(srv, a.x + 2, a.y + 2, creature, count) };
}

describe('monster battles', () => {
  it('starts when a hero moves into a monster, plays out on auto and grants xp with a level-up', async () => {
    const { c, pid, hero } = await join();
    // 20 lancers x 35 hp = 700 xp: exactly one level (level 2 needs 600, level 3 needs 1600).
    const { arena, monster } = setupFight(hero, [['verdant_wyrm', 8]], 'lancer', 20);
    const movementBefore = heroNow(hero.id).movement;
    c.send({ t: 'move', heroId: hero.id, x: monster.x, y: monster.y });

    const start = await nextBattle(c);
    const id = start.battle.id;
    expect(start.side).toBe(0);
    expect(start.battle).toMatchObject({ kind: 'monster', status: 'active', round: 1, turnDeadline: null, rng: 0, terrain: 'grass' });
    expect(start.battle.sides[0]).toMatchObject({ playerId: pid, auto: false });
    expect(start.battle.sides[0].hero?.id).toBe(hero.id);
    expect(start.battle.sides[1]).toMatchObject({ playerId: null, name: 'Lancers', color: -1, hero: null, auto: true });
    expect(start.events[0]).toEqual({ type: 'round', round: 1 });
    // Neutral groups are split into stacks: 20 -> 4 stacks of 5.
    expect(start.battle.units.filter((u) => u.side === 1).map((u) => u.count)).toEqual([5, 5, 5, 5]);
    // It is the human's turn (the AI already played any neutral unit that came first).
    expect(start.battle.units.find((u) => u.uid === start.battle.active)?.side).toBe(0);
    expect(heroNow(hero.id).inBattle).toBe(id);
    expect(srv.ctx.battles.battleOf(pid)).toBe(id);
    expect(srv.ctx.world.battleMeta[id]).toMatchObject({
      kind: 'monster', attackerHeroId: hero.id, attackerPlayerId: pid, defender: { type: 'monster', objId: monster.id },
      x: arena.x + 1, y: arena.y + 2,
    });
    // The real PRNG state and seed stay on the server.
    expect(start.battle.seed).not.toBe(srv.ctx.world.battles[id].seed);

    const summary = await fightOnAuto(c, id);
    expect(summary).toMatchObject({ battleId: id, kind: 'monster', winner: 0, retreated: null, yourSide: 0, xpGained: 700, raised: null });
    expect(summary.sides[1]).toEqual({ name: 'Lancers', heroName: null, losses: [{ creature: 'lancer', count: 20 }] });
    expect(summary.sides[0].heroName).toBe(hero.name);
    expect(summary.text).toMatch(/^Victory!/);
    expect(summary.text).toContain('+700 experience');

    const h = heroNow(hero.id);
    expect(h.inBattle).toBeNull();
    expect(h.xp).toBe(700);
    expect(h.level).toBe(2);
    expect(h.levelUps).toHaveLength(1);
    expect([h.x, h.y]).toEqual([arena.x + 1, arena.y + 2]);
    expect(h.movement).toBe(movementBefore - 100);
    expect(srv.ctx.world.objects[monster.id]).toBeUndefined();
    expect(srv.ctx.world.battles[id]).toBeUndefined();
    expect(srv.ctx.world.battleMeta[id]).toBeUndefined();
    expect(srv.ctx.battles.battleOf(pid)).toBeNull();
    expect(srv.ctx.world.players[pid].stats).toMatchObject({ battlesWon: 1, battlesLost: 0, monstersSlain: 20 });
    const levelUp = await c.next('event', (m) => m.event.type === 'levelUp');
    expect(levelUp.event.text).toContain('level 2');
    await c.until((v) => !v.objects.has(monster.id) && v.heroes.get(hero.id)?.inBattle === null, 3000, 'synced result');
  });

  it('runs the visit-tile interaction after winning the guard fight on that tile', async () => {
    const { c, pid, hero } = await join();
    const a = prepareArena(srv);
    setArmy(srv.ctx, hero.id, [['verdant_wyrm', 8]]);
    placeHero(srv.ctx, hero.id, a.x + 1, a.y + 2);
    const pile = addObject<ResourceObj>(srv.ctx, { kind: 'resource', x: a.x + 2, y: a.y + 2, resource: 'wood', amount: 7 });
    const guard = addMonster(srv, a.x + 3, a.y + 2, 'militia', 4);
    const woodBefore = srv.ctx.world.players[pid].resources.wood;

    c.send({ t: 'move', heroId: hero.id, x: pile.x, y: pile.y });
    const start = await nextBattle(c);
    // The hero stepped onto the guarded pile and fights its guard from there.
    expect(srv.ctx.world.battleMeta[start.battle.id].defender).toEqual({ type: 'monster', objId: guard.id });
    expect([heroNow(hero.id).x, heroNow(hero.id).y]).toEqual([pile.x, pile.y]);
    expect(srv.ctx.world.objects[pile.id]).toBeDefined();

    const summary = await fightOnAuto(c, start.battle.id);
    expect(summary.winner).toBe(0);
    const pickup = await c.next('event', (m) => m.event.type === 'pickup');
    expect(pickup.event).toMatchObject({ heroId: hero.id, resources: { wood: 7 } });
    expect(srv.ctx.world.players[pid].resources.wood).toBe(woodBefore + 7);
    expect(srv.ctx.world.objects[pile.id]).toBeUndefined();
    expect(srv.ctx.world.objects[guard.id]).toBeUndefined();
    // The summary comes before the pickup.
    const order = c.messages.map((m) => (m.t === 'event' ? `event:${m.event.type}` : m.t));
    expect(order.indexOf('battleOver')).toBeLessThan(order.indexOf('event:pickup'));
  });

  it('a defeated hero respawns at its home town without an army and with no movement left', async () => {
    const { c, pid, hero } = await join();
    const town = homeTown(srv.ctx, pid);
    const { monster } = setupFight(hero, [['militia', 1]], 'colossus', 10);
    c.send({ t: 'move', heroId: hero.id, x: monster.x, y: monster.y });
    const start = await nextBattle(c);
    const summary = await fightOnAuto(c, start.battle.id);
    expect(summary).toMatchObject({ winner: 1, retreated: null, yourSide: 0, xpGained: 0, raised: null });
    expect(summary.sides[0].losses).toEqual([{ creature: 'militia', count: 1 }]);
    expect(summary.text).toMatch(/^Defeat!/);
    expect(summary.text).toContain('returns home without an army');

    const h = heroNow(hero.id);
    expect(armyTotal(h.army)).toBe(0);
    expect(h.inBattle).toBeNull();
    expect(h.movement).toBe(0);
    expect([h.x, h.y]).toEqual([town.x, town.y]);
    expect(srv.ctx.world.objects[monster.id]).toMatchObject({ kind: 'monster', count: 10 });
    expect(srv.ctx.world.players[pid].stats).toMatchObject({ battlesWon: 0, battlesLost: 1, monstersSlain: 0 });
    const defeated = await c.next('event', (m) => m.event.type === 'heroDefeated');
    expect(defeated.event).toMatchObject({ heroId: hero.id });
  });

  it('retreating keeps the surviving army, costs all movement and moves the hero home', async () => {
    const { c, pid, hero } = await join();
    const town = homeTown(srv.ctx, pid);
    // Lancers (speed 7) act before militia (speed 4): nothing happens before the retreat.
    const { monster } = setupFight(hero, [['lancer', 10]], 'militia', 4);
    c.send({ t: 'move', heroId: hero.id, x: monster.x, y: monster.y });
    const start = await nextBattle(c);
    const id = start.battle.id;
    await act(c, id, { type: 'retreat' });
    const end = await nextBattle(c, (m) => m.battle.status === 'finished');
    expect(end.events.map((e) => e.type)).toEqual(['retreat', 'end']);
    const summary = await battleOver(c);
    expect(summary).toMatchObject({ winner: 1, retreated: 0, yourSide: 0, xpGained: 0 });
    expect(summary.text).toMatch(/retreated from the Militia/);

    const h = heroNow(hero.id);
    expect(h.army[0]).toEqual({ creature: 'lancer', count: 10 });
    expect(h.movement).toBe(0);
    expect(h.inBattle).toBeNull();
    expect([h.x, h.y]).toEqual([town.x, town.y]);
    expect(srv.ctx.world.objects[monster.id]).toMatchObject({ count: 4 });
    await c.expectNone('event', 300, (m) => m.event.type === 'heroDefeated');
  });

  it('soulharvest raises Cinder Thralls from the slain enemies', async () => {
    const { c, hero } = await join('covenant');
    const { monster } = setupFight(hero, [['ashwing', 8]], 'lancer', 20);
    srv.ctx.world.heroes[hero.id].skills = [{ id: 'soulharvest', level: 3 }];
    c.send({ t: 'move', heroId: hero.id, x: monster.x, y: monster.y });
    const start = await nextBattle(c);
    const summary = await fightOnAuto(c, start.battle.id);
    // floor(700 hp * 15% / 8 hp per thrall) = 13
    expect(summary).toMatchObject({ winner: 0, xpGained: 700, raised: { creature: 'thrall', count: 13 } });
    expect(summary.text).toContain('13 Cinder Thralls rose from the fallen');
    const h = heroNow(hero.id);
    expect(h.army[0]?.creature).toBe('ashwing');
    expect(h.army[1]).toEqual({ creature: 'thrall', count: 13 });
  });

  it('an idle PvE battle switches to auto after pveIdleAutoMs and is finished by the AI', async () => {
    const { c, hero } = await join();
    const { monster } = setupFight(hero, [['verdant_wyrm', 8]], 'militia', 6);
    c.send({ t: 'move', heroId: hero.id, x: monster.x, y: monster.y });
    const start = await nextBattle(c);
    srv.ctx.battles.tick(Date.now() + srv.ctx.config.pveIdleAutoMs - 5000);
    await c.expectNone('battleOver', 200);
    srv.ctx.battles.tick(Date.now() + srv.ctx.config.pveIdleAutoMs + 1000);
    await c.next('notice', (m) => m.text === IDLE_AUTO_TEXT);
    const last = await nextBattle(c, (m) => m.battle.status === 'finished');
    expect(last.battle.sides[0].auto).toBe(true);
    const summary = await battleOver(c);
    expect(summary).toMatchObject({ battleId: start.battle.id, winner: 0 });
  });

  it('only the mana spent in battle is deducted afterwards (regeneration during the battle is kept)', async () => {
    const { c, hero } = await join();
    const { monster } = setupFight(hero, [['verdant_wyrm', 8]], 'lancer', 20);
    const h0 = heroNow(hero.id);
    h0.spells = ['firebolt'];
    h0.knowledge = 5; // max mana 50: no cap in the way
    h0.mana = 20;
    const regen = heroManaRegen(h0);
    expect(heroMaxMana(h0)).toBeGreaterThanOrEqual(20 + regen);
    c.send({ t: 'move', heroId: hero.id, x: monster.x, y: monster.y });
    const start = await nextBattle(c);
    const id = start.battle.id;
    const target = start.battle.units.find((u) => u.side === 1 && u.count > 0);
    if (!target) throw new Error('no enemy unit');
    await act(c, id, { type: 'cast', spell: 'firebolt', target: { c: target.c, r: target.r } });
    const afterCast = await nextBattle(c);
    expect(afterCast.events[0]).toMatchObject({ type: 'cast', side: 0, spell: 'firebolt' });
    expect(afterCast.battle.sides[0].hero?.mana).toBe(15);
    expect(heroNow(hero.id).mana).toBe(20); // the world hero is untouched until the battle ends

    rollDay(srv.ctx); // daily mana regeneration for the hero while it fights
    expect(heroNow(hero.id).mana).toBe(20 + regen);
    c.send({ t: 'battleAction', battleId: id, action: { type: 'auto', on: true } });
    const last = await nextBattle(c, (m) => m.battle.status === 'finished');
    const endMana = last.battle.sides[0].hero?.mana ?? -1;
    expect(endMana).toBeGreaterThanOrEqual(0);
    expect(endMana).toBeLessThanOrEqual(15);
    await battleOver(c);
    expect(heroNow(hero.id).mana).toBe(20 + regen - (20 - endMana));
  });

  it('a player commands one battle at a time: another hero cannot attack meanwhile', async () => {
    const { c, pid, hero } = await join();
    const a = prepareArena(srv, 9, 5);
    setArmy(srv.ctx, hero.id, [['verdant_wyrm', 8]]);
    placeHero(srv.ctx, hero.id, a.x + 1, a.y + 1);
    const m1 = addMonster(srv, a.x + 2, a.y + 1, 'militia', 4);
    const second = newHero({
      id: srv.ctx.newId('h'), owner: pid, name: 'Second Banner', heroClass: FACTIONS.dominion.heroClasses[0], portrait: 7,
      x: a.x + 6, y: a.y + 3, army: [{ creature: 'verdant_wyrm', count: 8 }, null, null, null, null, null, null],
    });
    srv.ctx.world.heroes[second.id] = second;
    const m2 = addMonster(srv, a.x + 7, a.y + 3, 'militia', 4);
    srv.ctx.markDirty();

    c.send({ t: 'move', heroId: hero.id, x: m1.x, y: m1.y });
    const first = await nextBattle(c);
    const movement = second.movement;
    await c.act({ t: 'move', heroId: second.id, x: m2.x, y: m2.y });
    await c.next('notice', (m) => m.text === 'You are already commanding another battle');
    expect(heroNow(second.id).inBattle).toBeNull();
    expect(heroNow(second.id).movement).toBe(movement);
    expect(Object.values(srv.ctx.world.battleMeta).some((m) => m.defender.type === 'monster' && m.defender.objId === m2.id)).toBe(false);

    await fightOnAuto(c, first.battle.id);
    c.send({ t: 'move', heroId: second.id, x: m2.x, y: m2.y });
    const next = await nextBattle(c, (m) => m.battle.id !== first.battle.id);
    expect(srv.ctx.world.battleMeta[next.battle.id].attackerHeroId).toBe(second.id);
    await fightOnAuto(c, next.battle.id);
  });
});

describe('battle actions', () => {
  it('message validation keeps the hex target of a spell (regression: casts were rejected as "bad action")', () => {
    const ok = validateMessage({ t: 'battleAction', battleId: 'b1', action: { type: 'cast', spell: 'firebolt', target: { c: 3, r: 4, x: 1 } } });
    expect(ok).toEqual({ ok: true, msg: { t: 'battleAction', battleId: 'b1', action: { type: 'cast', spell: 'firebolt', target: { c: 3, r: 4 } } } });
    expect(validateMessage({ t: 'battleAction', battleId: 'b1', action: { type: 'attack', target: 7 } })).toMatchObject({ ok: true });
    expect(validateMessage({ t: 'battleAction', battleId: 'b1', action: { type: 'cast', spell: 'firebolt', target: { c: '3', r: 4 } } }))
      .toEqual({ ok: false, error: 'Invalid message: bad action' });
    expect(validateMessage({ t: 'battleAction', battleId: 'b1', action: { type: 'cast', spell: 'firebolt', target: [3, 4] } }))
      .toEqual({ ok: false, error: 'Invalid message: bad action' });
  });

  it('rejects actions of strangers, unknown battles, malformed and illegal actions', async () => {
    const A = await join();
    const B = await join();
    const { monster } = setupFight(A.hero, [['verdant_wyrm', 8]], 'militia', 4);
    A.c.send({ t: 'move', heroId: A.hero.id, x: monster.x, y: monster.y });
    const start = await nextBattle(A.c);
    const id = start.battle.id;
    const before = JSON.stringify(srv.ctx.world.battles[id]);

    const expectError = async (c: TestClient, battleId: string, action: unknown, error: string | RegExp): Promise<void> => {
      await act(c, battleId, action as Record<string, unknown>);
      const e = await c.next('error');
      if (typeof error === 'string') expect(e.error).toBe(error);
      else expect(e.error).toMatch(error);
    };
    await expectError(B.c, id, { type: 'defend' }, 'You are not fighting in this battle');
    await expectError(A.c, 'b999999', { type: 'defend' }, 'This battle is over');
    await expectError(A.c, '__proto__', { type: 'defend' }, 'This battle is over');
    await expectError(A.c, id, { type: 'auto', on: 1 }, 'Invalid battle action');
    await expectError(A.c, id, { type: 'dance' }, 'Unknown action');
    await expectError(A.c, id, { type: 'attack', target: 9999 }, /./);
    await expectError(A.c, id, { type: 'move', to: { c: 0.5, r: 3 } }, /./);
    await expectError(A.c, id, { type: 'cast', spell: 'starfall', target: { c: 3, r: 3 } }, /./);
    await expectError(A.c, id, { type: 'cast', spell: 'constructor', target: { c: 3, r: 3 } }, /./);
    // Nothing changed.
    expect(JSON.stringify(srv.ctx.world.battles[id])).toBe(before);
    expect(srv.ctx.world.battles[id].status).toBe('active');

    const summary = await fightOnAuto(A.c, id);
    expect(summary.winner).toBe(0);
    await expectError(A.c, id, { type: 'defend' }, 'This battle is over');
    srv.ctx.battles.tick(Date.now());
    await A.c.expectNone('battleOver', 300);
  });

  it('a player reconnecting mid-battle gets the ongoing battle again and can finish it', async () => {
    const j = await join();
    const { monster } = setupFight(j.hero, [['verdant_wyrm', 8]], 'militia', 4);
    j.c.send({ t: 'move', heroId: j.hero.id, x: monster.x, y: monster.y });
    const start = await nextBattle(j.c);
    await j.c.close();

    const c2 = await TestClient.connect(srv.url);
    clients.push(c2);
    await c2.resume(j.auth.token);
    const again = await nextBattle(c2);
    expect(again.battle.id).toBe(start.battle.id);
    expect(again.side).toBe(0);
    expect(again.events).toEqual([]);
    expect(again.battle.status).toBe('active');
    expect(again.battle.seed).toBe(start.battle.seed); // stable client-side seed
    const summary = await fightOnAuto(c2, start.battle.id);
    expect(summary.winner).toBe(0);
  });
});
