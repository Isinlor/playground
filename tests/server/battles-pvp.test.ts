// Battle manager (agent: server-battles): hero vs hero (offline defender played by the AI, two online
// players with turn timers and timeouts), town battles (neutral and owned towns captured, a garrison that
// holds) and the one-battle-per-player focus rule. Real server on port 0, real ws clients.
import { afterAll, afterEach, beforeAll, describe, expect, it } from 'vitest';
import type { S2C } from '../../shared/protocol';
import type { Hero } from '../../shared/types';
import { FACTIONS } from '../../shared/data/factions';
import { getCreature } from '../../shared/data/creatures';
import { armyTotal, newHero } from '../../shared/rules';
import { TIMEOUT_AUTO_TEXT } from '../../server/battles';
import type { BattleDefender } from '../../server/types';
import {
  TestClient, ally, freeTiles, homeTown, makeVeteran, placeHero, setArmy, startTestServer, type TestServer,
} from './helpers';
import { act, addMonster, addTown, battleOver, fightOnAuto, joinPlayer, nextBattle, prepareArena, type Joined } from './battles-fixtures';

let srv: TestServer;
const clients: TestClient[] = [];
let savedTimers: { turnTimeMs: number; pveIdleAutoMs: number };

beforeAll(async () => {
  srv = await startTestServer({ mapSize: 128 });
  savedTimers = { turnTimeMs: srv.ctx.config.turnTimeMs, pveIdleAutoMs: srv.ctx.config.pveIdleAutoMs };
});

afterEach(async () => {
  srv.ctx.config.turnTimeMs = savedTimers.turnTimeMs;
  srv.ctx.config.pveIdleAutoMs = savedTimers.pveIdleAutoMs;
  await Promise.all(clients.splice(0).map((c) => c.close()));
});

afterAll(async () => {
  await srv.close();
});

async function join(): Promise<Joined> {
  const j = await joinPlayer(srv, 'dominion', 'pvp');
  clients.push(j.c);
  makeVeteran(srv.ctx, j.pid);
  return j;
}

async function goOffline(j: Joined): Promise<void> {
  await j.c.close();
  const t0 = Date.now();
  while (srv.ctx.hub.isOnline(j.pid)) {
    if (Date.now() - t0 > 3000) throw new Error('player still online');
    await new Promise((r) => setTimeout(r, 10));
  }
}

function heroNow(id: string): Hero {
  return srv.ctx.world.heroes[id];
}

/** Attacker and defender heroes face each other in a clean arena. */
function faceOff(attacker: Hero, attackerArmy: [string, number][], defender: Hero, defenderArmy: [string, number][]): void {
  const a = prepareArena(srv);
  setArmy(srv.ctx, attacker.id, attackerArmy);
  setArmy(srv.ctx, defender.id, defenderArmy);
  placeHero(srv.ctx, attacker.id, a.x + 1, a.y + 2);
  placeHero(srv.ctx, defender.id, a.x + 2, a.y + 2);
}

function noticeTexts(c: TestClient): string[] {
  return c.messages.flatMap((m: S2C) => (m.t === 'notice' ? [m.text] : []));
}

describe('hero vs hero', () => {
  it('the AI defends for an offline player; the winner takes the artifacts, the loser respawns', async () => {
    const A = await join();
    const B = await join();
    const bHome = homeTown(srv.ctx, B.pid);
    faceOff(A.hero, [['verdant_wyrm', 8]], B.hero, [['militia', 5]]);
    const bHero = heroNow(B.hero.id);
    bHero.artifacts = { weapon: 'ironbound_blade', amulet: 'charm_of_fortune' };
    bHero.backpack = ['scholars_cap'];
    const packBefore = [...heroNow(A.hero.id).backpack];
    await goOffline(B);

    A.c.send({ t: 'move', heroId: A.hero.id, x: bHero.x, y: bHero.y });
    const start = await nextBattle(A.c);
    const id = start.battle.id;
    expect(start.battle).toMatchObject({ kind: 'hero', status: 'active', turnDeadline: null });
    expect(start.battle.sides[0]).toMatchObject({ playerId: A.pid, name: A.auth.name, auto: false });
    expect(start.battle.sides[1]).toMatchObject({ playerId: B.pid, name: B.auth.name, auto: true });
    // The battle hero carries the artifact bonuses (Ironbound Blade: +1 Attack).
    expect(start.battle.sides[1].hero).toMatchObject({ id: B.hero.id, attack: bHero.attack + 1 });
    expect(heroNow(B.hero.id).inBattle).toBe(id);
    expect(srv.ctx.world.battleMeta[id].defender).toEqual({ type: 'hero', heroId: B.hero.id, playerId: B.pid });

    const summary = await fightOnAuto(A.c, id);
    const xp = 5 * getCreature('militia').hp;
    expect(summary).toMatchObject({ kind: 'hero', winner: 0, retreated: null, yourSide: 0, xpGained: xp });
    expect(summary.sides[1]).toEqual({ name: B.auth.name, heroName: B.hero.name, losses: [{ creature: 'militia', count: 5 }] });
    expect(summary.text).toBe(
      `Victory! ${A.hero.name} defeated ${B.hero.name} of ${B.auth.name}. +${xp} experience. `
      + "Captured artifacts: Ironbound Blade, Charm of Fortune, Scholar's Cap.",
    );

    expect(heroNow(A.hero.id).backpack).toEqual([...packBefore, 'ironbound_blade', 'charm_of_fortune', 'scholars_cap']);
    const b = heroNow(B.hero.id);
    expect(b.artifacts).toEqual({});
    expect(b.backpack).toEqual([]);
    expect(armyTotal(b.army)).toBe(0);
    expect(b.movement).toBe(0);
    expect(b.inBattle).toBeNull();
    expect([b.x, b.y]).toEqual([bHome.x, bHome.y]);
    expect(srv.ctx.world.players[A.pid].stats).toMatchObject({ battlesWon: 1, battlesLost: 0 });
    expect(srv.ctx.world.players[B.pid].stats).toMatchObject({ battlesWon: 0, battlesLost: 1 });

    // B comes back after the battle: nothing to show.
    const c2 = await TestClient.connect(srv.url);
    clients.push(c2);
    await c2.login(B.auth.name);
    await c2.expectNone('battle', 300);
    expect(srv.ctx.battles.battleOf(B.pid)).toBeNull();
  });

  it('two online players get timers; timed-out turns are played by the AI, two in a row switch to auto', async () => {
    srv.ctx.config.turnTimeMs = 1000;
    srv.ctx.config.pveIdleAutoMs = 1000;
    const A = await join();
    const B = await join();
    // Lancers (speed 7) act before militia (speed 4): A's unit times out first, B's next, A's again.
    faceOff(A.hero, [['lancer', 5]], B.hero, [['militia', 20]]);
    A.c.send({ t: 'move', heroId: A.hero.id, x: heroNow(B.hero.id).x, y: heroNow(B.hero.id).y });
    const [sa, sb] = await Promise.all([nextBattle(A.c), nextBattle(B.c)]);
    expect(sa.battle.id).toBe(sb.battle.id);
    expect([sa.side, sb.side]).toEqual([0, 1]);
    expect(sb.battle.sides[1]).toMatchObject({ playerId: B.pid, auto: false });
    expect(sa.battle.turnDeadline).toBeGreaterThan(Date.now() - 1000);
    expect(sa.battle.turnDeadline).toBeLessThanOrEqual(Date.now() + 1000);
    const attacked = await B.c.next('event', (m) => m.event.type === 'attacked');
    expect(attacked.event.text).toBe(`${A.auth.name}'s hero ${A.hero.name} attacks your hero ${B.hero.name}!`);

    // Nobody gives orders: the battle still ends.
    const [overA, overB] = await Promise.all([battleOver(A.c, 25_000), battleOver(B.c, 25_000)]);
    expect(overA.battleId).toBe(sa.battle.id);
    expect(overB.battleId).toBe(sa.battle.id);
    expect([overA.yourSide, overB.yourSide]).toEqual([0, 1]);
    expect(overA.winner).toBe(overB.winner);
    // A side timed out twice in a row (normally A's lancer, which acts first).
    expect([...noticeTexts(A.c), ...noticeTexts(B.c)]).toContain(TIMEOUT_AUTO_TEXT);
    const turnEvents = A.c.messages.filter((m) => m.t === 'battle' && m.battle.id === sa.battle.id).length;
    expect(turnEvents).toBeGreaterThan(2);
    expect(heroNow(A.hero.id).inBattle).toBeNull();
    expect(heroNow(B.hero.id).inBattle).toBeNull();
  }, 40_000);

  it('turn timer bookkeeping: own actions reset the timeout count; a side on auto can take command again', async () => {
    const A = await join();
    const B = await join();
    faceOff(A.hero, [['lancer', 5]], B.hero, [['militia', 60]]);
    A.c.send({ t: 'move', heroId: A.hero.id, x: heroNow(B.hero.id).x, y: heroNow(B.hero.id).y });
    const start = await nextBattle(A.c);
    await nextBattle(B.c);
    const id = start.battle.id;
    const state = () => srv.ctx.world.battles[id];
    const activeSide = () => state().units.find((u) => u.uid === state().active)?.side;
    /** The active unit's turn timer runs out. */
    const expire = () => {
      const deadline = state().turnDeadline;
      if (deadline === null) throw new Error('no turn deadline');
      srv.ctx.battles.tick(deadline + 1);
    };
    /** B defends on each of its turns until it is A's turn. */
    const untilATurn = async () => {
      for (let i = 0; i < 20 && state().status === 'active' && activeSide() === 1; i++) await act(B.c, id, { type: 'defend' });
      expect(state().status).toBe('active');
      expect(activeSide()).toBe(0);
    };
    expect(activeSide()).toBe(0);
    expect(state().turnDeadline).toBeGreaterThan(Date.now());

    // Not B's turn.
    await act(B.c, id, { type: 'defend' });
    expect((await B.c.next('error')).error).toBe('Not your turn');

    // A times out once, then gives an order: the count starts over.
    expire();
    await untilATurn();
    await act(A.c, id, { type: 'defend' });
    await untilATurn();
    expire();
    expect(state().sides[0].auto).toBe(false);
    // Two timeouts in a row: A's side is switched to auto.
    await untilATurn();
    expire();
    await A.c.next('notice', (m) => m.text === TIMEOUT_AUTO_TEXT);
    expect(state().sides[0].auto).toBe(true);
    expect(state().turnDeadline).toBeNull();
    expect(noticeTexts(B.c)).not.toContain(TIMEOUT_AUTO_TEXT);

    // A takes command again: timers are back.
    await act(A.c, id, { type: 'auto', on: false });
    expect(state().sides[0].auto).toBe(false);
    expect(state().turnDeadline).not.toBeNull();
    // ... and both let the AI finish.
    A.c.send({ t: 'battleAction', battleId: id, action: { type: 'auto', on: true } });
    B.c.send({ t: 'battleAction', battleId: id, action: { type: 'auto', on: true } });
    const [overA, overB] = await Promise.all([battleOver(A.c), battleOver(B.c)]);
    expect(overA.winner).toBe(overB.winner);
  });

  it('a player busy commanding a battle defends on auto elsewhere and sees that battle after their own ends', async () => {
    const A = await join();
    const B = await join();
    const a = prepareArena(srv, 10, 6);
    // B's first hero fights a monster (B commands that battle).
    setArmy(srv.ctx, B.hero.id, [['verdant_wyrm', 8]]);
    placeHero(srv.ctx, B.hero.id, a.x + 1, a.y + 1);
    const monster = addMonster(srv, a.x + 2, a.y + 1, 'militia', 30);
    B.c.send({ t: 'move', heroId: B.hero.id, x: monster.x, y: monster.y });
    const bFight = await nextBattle(B.c);

    // A attacks B's second hero meanwhile.
    const second = newHero({
      id: srv.ctx.newId('h'), owner: B.pid, name: 'Second Banner', heroClass: FACTIONS.dominion.heroClasses[0], portrait: 3,
      x: a.x + 7, y: a.y + 4, army: [{ creature: 'militia', count: 3 }, null, null, null, null, null, null],
    });
    srv.ctx.world.heroes[second.id] = second;
    setArmy(srv.ctx, A.hero.id, [['verdant_wyrm', 8]]);
    placeHero(srv.ctx, A.hero.id, a.x + 8, a.y + 4);
    A.c.send({ t: 'move', heroId: A.hero.id, x: second.x, y: second.y });
    const aFight = await nextBattle(A.c);
    expect(aFight.battle.sides[1]).toMatchObject({ playerId: B.pid, auto: true }); // B is busy
    await B.c.next('event', (m) => m.event.type === 'attacked');
    // B's client keeps showing B's own battle.
    await act(A.c, aFight.battle.id, { type: 'defend' });
    await B.c.expectNone('battle', 300, (m) => m.battle.id === aFight.battle.id);
    expect(srv.ctx.battles.battleOf(B.pid)).toBe(bFight.battle.id);
    // B cannot command both.
    await act(B.c, aFight.battle.id, { type: 'auto', on: false });
    expect((await B.c.next('error')).error).toBe('You are already commanding another battle');

    // B watches its own battle play out on auto, then gets the other one.
    B.c.send({ t: 'battleAction', battleId: bFight.battle.id, action: { type: 'auto', on: true } });
    const last = await nextBattle(B.c, (m) => m.battle.id === bFight.battle.id && m.battle.status === 'finished');
    expect(last.events.at(-1)?.type).toBe('end');
    const over = await battleOver(B.c);
    expect(over.battleId).toBe(bFight.battle.id);
    const handover = await nextBattle(B.c, (m) => m.battle.id === aFight.battle.id);
    expect(handover.side).toBe(1);
    expect(handover.events).toEqual([]);
    expect(srv.ctx.battles.battleOf(B.pid)).toBe(aFight.battle.id);
    // B may take command now.
    await act(B.c, aFight.battle.id, { type: 'auto', on: false });
    await B.c.expectNone('error', 200);
    expect(srv.ctx.world.battles[aFight.battle.id].sides[1].auto).toBe(false);
    A.c.send({ t: 'battleAction', battleId: aFight.battle.id, action: { type: 'auto', on: true } });
    B.c.send({ t: 'battleAction', battleId: aFight.battle.id, action: { type: 'auto', on: true } });
    await Promise.all([battleOver(A.c), battleOver(B.c)]);
  });
});

describe('town battles', () => {
  it('a neutral town is captured through its garrison; the world hears about it', async () => {
    const A = await join();
    const W = await join(); // a witness
    const a = prepareArena(srv, 8, 6);
    const town = addTown(srv, a.x + 4, a.y + 3, [['militia', 3]]);
    setArmy(srv.ctx, A.hero.id, [['verdant_wyrm', 8]]);
    placeHero(srv.ctx, A.hero.id, a.x + 4, a.y + 4);
    W.c.drain();

    A.c.send({ t: 'move', heroId: A.hero.id, x: town.x, y: town.y });
    const start = await nextBattle(A.c);
    const id = start.battle.id;
    expect(start.battle.kind).toBe('town');
    expect(start.battle.sides[1]).toMatchObject({ playerId: null, name: 'Testhold', color: -1, hero: null, auto: true, defenseBonus: 2 });
    expect(srv.ctx.world.battleMeta[id].defender).toEqual({ type: 'garrison', townId: town.id, playerId: null });
    expect([heroNow(A.hero.id).x, heroNow(A.hero.id).y]).toEqual([a.x + 4, a.y + 4]); // fights from outside

    const summary = await fightOnAuto(A.c, id);
    expect(summary).toMatchObject({ kind: 'town', winner: 0, yourSide: 0 });
    expect(summary.text).toMatch(new RegExp(`^Victory! ${A.hero.name} captured Testhold\\.`));
    const t = srv.ctx.world.objects[town.id];
    if (t.kind !== 'town') throw new Error('town gone');
    expect(t.owner).toBe(A.pid);
    expect(armyTotal(t.garrison)).toBe(0);
    expect([heroNow(A.hero.id).x, heroNow(A.hero.id).y]).toEqual([town.x, town.y]);
    expect(srv.ctx.world.players[A.pid].stats).toMatchObject({ battlesWon: 1, townsCaptured: 1 });
    await A.c.next('event', (m) => m.event.type === 'townCaptured');
    const text = `${A.auth.name} captured Testhold.`;
    await W.c.next('chat', (m) => m.messages.some((x) => x.channel === 'system' && x.text === text));
    await W.c.next('event', (m) => m.event.type === 'world' && m.event.text === text);
  });

  it("an offline player's town is defended by the AI and captured", async () => {
    const A = await join();
    const B = await join();
    const town = homeTown(srv.ctx, B.pid);
    town.garrison = [{ creature: 'militia', count: 4 }, null, null, null, null, null, null];
    // B's hero leaves town; A's hero stands next to the gate.
    const away = prepareArena(srv);
    placeHero(srv.ctx, B.hero.id, away.x + 1, away.y + 1);
    const near = freeTiles(srv.ctx, town.x, town.y, 1);
    const spot = near.find((p) => p.x === town.x && p.y === town.y + 1) ?? near.find((p) => p.y > town.y);
    if (!spot) throw new Error('no free tile next to the gate');
    setArmy(srv.ctx, A.hero.id, [['verdant_wyrm', 8]]);
    placeHero(srv.ctx, A.hero.id, spot.x, spot.y);
    await goOffline(B);

    A.c.send({ t: 'move', heroId: A.hero.id, x: town.x, y: town.y });
    const start = await nextBattle(A.c);
    expect(start.battle.kind).toBe('town');
    expect(start.battle.sides[1]).toMatchObject({ playerId: B.pid, name: town.name, auto: true, hero: null });
    expect(srv.ctx.world.battleMeta[start.battle.id].defender).toEqual({ type: 'garrison', townId: town.id, playerId: B.pid });
    const summary = await fightOnAuto(A.c, start.battle.id);
    expect(summary.winner).toBe(0);
    expect(srv.ctx.world.objects[town.id]).toMatchObject({ owner: A.pid });
    expect(srv.ctx.world.players[B.pid].stats).toMatchObject({ battlesLost: 1 });
    expect(heroNow(B.hero.id).inBattle).toBeNull();
  });

  it('a garrison that holds keeps its survivors and the attacker is sent home', async () => {
    const A = await join();
    const aHome = homeTown(srv.ctx, A.pid);
    const a = prepareArena(srv, 8, 6);
    const town = addTown(srv, a.x + 4, a.y + 3, [['colossus', 2]], { name: 'Stonewatch' });
    setArmy(srv.ctx, A.hero.id, [['militia', 2]]);
    placeHero(srv.ctx, A.hero.id, a.x + 4, a.y + 4);
    A.c.send({ t: 'move', heroId: A.hero.id, x: town.x, y: town.y });
    const start = await nextBattle(A.c);
    const summary = await fightOnAuto(A.c, start.battle.id);
    expect(summary).toMatchObject({ winner: 1, yourSide: 0 });
    expect(summary.text).toBe(`Defeat! ${A.hero.name} was defeated by the garrison of Stonewatch. ${A.hero.name} returns home without an army.`);
    const t = srv.ctx.world.objects[town.id];
    if (t.kind !== 'town') throw new Error('town gone');
    expect(t.owner).toBeNull();
    expect(t.garrison[0]).toEqual({ creature: 'colossus', count: 2 });
    const h = heroNow(A.hero.id);
    expect(armyTotal(h.army)).toBe(0);
    expect([h.x, h.y]).toEqual([aHome.x, aHome.y]);
  });
});

describe('start() checks the encounter again', () => {
  it('refuses protected, allied, own, busy, distant and empty targets with a notice and changes nothing', async () => {
    const A = await join();
    const B = await join();
    const P = await joinPlayer(srv, 'dominion', 'pvp'); // a protected newcomer
    clients.push(P.c);
    const a = prepareArena(srv, 10, 6);
    setArmy(srv.ctx, A.hero.id, [['lancer', 5]]);
    placeHero(srv.ctx, A.hero.id, a.x + 2, a.y + 2);
    setArmy(srv.ctx, B.hero.id, [['militia', 5]]);
    placeHero(srv.ctx, B.hero.id, a.x + 3, a.y + 2);
    setArmy(srv.ctx, P.hero.id, [['militia', 5]]);
    placeHero(srv.ctx, P.hero.id, a.x + 2, a.y + 3);
    const own = newHero({
      id: srv.ctx.newId('h'), owner: A.pid, name: 'Own Banner', heroClass: FACTIONS.dominion.heroClasses[0], portrait: 2,
      x: a.x + 1, y: a.y + 2, army: [{ creature: 'militia', count: 2 }, null, null, null, null, null, null],
    });
    srv.ctx.world.heroes[own.id] = own;
    const battlesBefore = Object.keys(srv.ctx.world.battles).length;
    const refused = async (defender: unknown, text: string, attacker: Joined = A): Promise<void> => {
      expect(srv.ctx.battles.start({ attackerHeroId: attacker.hero.id, defender: defender as BattleDefender })).toBeNull();
      await attacker.c.next('notice', (m) => m.text === text && m.kind === 'bad');
    };

    await refused({ type: 'hero', heroId: P.hero.id, playerId: P.pid }, `${P.auth.name} is still under newcomer protection`);
    const pact = ally(srv.ctx, A.pid, B.pid);
    await refused({ type: 'hero', heroId: B.hero.id, playerId: B.pid }, 'Allies cannot fight each other');
    delete srv.ctx.world.alliances[pact.id];
    srv.ctx.world.players[A.pid].allianceId = null;
    srv.ctx.world.players[B.pid].allianceId = null;
    await refused({ type: 'hero', heroId: own.id, playerId: A.pid }, 'You cannot attack your own hero');
    await refused({ type: 'hero', heroId: A.hero.id, playerId: A.pid }, 'That hero is gone');
    await refused({ type: 'hero', heroId: '__proto__', playerId: B.pid }, 'That hero is gone');
    await refused({ type: 'monster', objId: 'o-missing' }, 'Those creatures are gone');
    await refused({ type: 'garrison', townId: 'constructor', playerId: null }, 'That town is gone');
    await refused({ type: 'dragon' }, 'Invalid battle target');
    await refused(null, 'Invalid battle target');
    const startSite = Object.values(srv.ctx.world.objects).find((o) => o.kind === 'town' && o.owner === null && o.startSite);
    if (startSite && startSite.kind === 'town') {
      await refused({ type: 'garrison', townId: startSite.id, playerId: null }, `${startSite.name} is reserved for new players`);
    }
    // Distance and empty armies.
    placeHero(srv.ctx, B.hero.id, a.x + 6, a.y + 2);
    await refused({ type: 'hero', heroId: B.hero.id, playerId: B.pid }, `${B.hero.name} is out of reach`);
    placeHero(srv.ctx, B.hero.id, a.x + 3, a.y + 2);
    setArmy(srv.ctx, B.hero.id, []);
    await refused({ type: 'hero', heroId: B.hero.id, playerId: B.pid }, `${B.hero.name} has no army to fight`);
    setArmy(srv.ctx, B.hero.id, [['militia', 5]]);
    setArmy(srv.ctx, A.hero.id, []);
    await refused({ type: 'hero', heroId: B.hero.id, playerId: B.pid }, `${A.hero.name} needs an army to fight`);
    setArmy(srv.ctx, A.hero.id, [['lancer', 5]]);
    expect(srv.ctx.battles.start({ attackerHeroId: 'h-missing', defender: { type: 'hero', heroId: B.hero.id, playerId: B.pid } })).toBeNull();

    // Busy targets: B's hero fights a monster.
    const monster = addMonster(srv, a.x + 4, a.y + 2, 'militia', 30);
    setArmy(srv.ctx, B.hero.id, [['verdant_wyrm', 8]]);
    const bBattle = srv.ctx.battles.start({ attackerHeroId: B.hero.id, defender: { type: 'monster', objId: monster.id } });
    expect(bBattle).not.toBeNull();
    placeHero(srv.ctx, A.hero.id, a.x + 3, a.y + 3);
    await refused({ type: 'monster', objId: monster.id }, 'Those creatures are already fighting someone');
    await refused({ type: 'hero', heroId: B.hero.id, playerId: B.pid }, `${B.hero.name} is already in battle`);
    await refused({ type: 'monster', objId: monster.id }, `${B.hero.name} is already in battle`, B);
    expect(Object.keys(srv.ctx.world.battles).length).toBe(battlesBefore + 1);
    expect(srv.ctx.world.heroes[A.hero.id].inBattle).toBeNull();
    expect(srv.ctx.world.heroes[P.hero.id].inBattle).toBeNull();
    if (bBattle) await fightOnAuto(B.c, bBattle);
  });
});
