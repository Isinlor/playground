// Battle manager (agent: server-battles): battles survive server restarts (the player gets the battle
// back; abandoned battles are finished by the timers), and internal failures end a battle safely.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { afterEach, describe, expect, it } from 'vitest';
import type { BattleState } from '../../shared/types';
import { armyTotal } from '../../shared/rules';
import {
  TestClient, homeTown, makeVeteran, placeHero, setArmy, startTestServer, type TestServer,
} from './helpers';
import { act, addMonster, battleOver, fightOnAuto, joinPlayer, nextBattle, prepareArena, type Joined } from './battles-fixtures';

const servers: TestServer[] = [];
const clients: TestClient[] = [];
const dirs: string[] = [];

afterEach(async () => {
  await Promise.all(clients.splice(0).map((c) => c.close()));
  for (const s of servers.splice(0)) await s.close();
  for (const d of dirs.splice(0)) fs.rmSync(d, { recursive: true, force: true });
});

function tempDir(): string {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'aethra-battles-'));
  dirs.push(dir);
  return dir;
}

async function server(dataDir?: string): Promise<TestServer> {
  const s = await startTestServer(dataDir === undefined ? {} : { dataDir });
  servers.push(s);
  return s;
}

async function stop(s: TestServer): Promise<void> {
  const i = servers.indexOf(s);
  if (i >= 0) servers.splice(i, 1);
  await s.close();
}

async function join(s: TestServer): Promise<Joined> {
  const j = await joinPlayer(s, 'dominion', 'pers');
  clients.push(j.c);
  return j;
}

/** The player's hero attacks a fresh monster group; returns the battle id and the monster. */
async function fightMonster(s: TestServer, j: Joined, creature = 'militia', count = 6) {
  const a = prepareArena(s);
  setArmy(s.ctx, j.hero.id, [['verdant_wyrm', 8]]);
  placeHero(s.ctx, j.hero.id, a.x + 1, a.y + 2);
  const monster = addMonster(s, a.x + 2, a.y + 2, creature, count);
  j.c.send({ t: 'move', heroId: j.hero.id, x: monster.x, y: monster.y });
  const start = await nextBattle(j.c);
  return { id: start.battle.id, monster, start };
}

describe('restarts', () => {
  it('a battle survives a restart; the player logs in again, gets it back and finishes it', async () => {
    const dir = tempDir();
    const s1 = await server(dir);
    const j = await join(s1);
    const { id, monster } = await fightMonster(s1, j);
    await act(j.c, id, { type: 'defend' });
    const before = JSON.parse(JSON.stringify(s1.ctx.world.battles[id])) as BattleState;
    expect(before.status).toBe('active');
    await j.c.close();
    await stop(s1);

    const s2 = await server(dir);
    expect(s2.ctx.world.battles[id]).toEqual(before);
    expect(s2.ctx.world.battleMeta[id]).toMatchObject({ attackerHeroId: j.hero.id, defender: { type: 'monster', objId: monster.id } });
    expect(s2.ctx.world.heroes[j.hero.id].inBattle).toBe(id);
    const c2 = await TestClient.connect(s2.url);
    clients.push(c2);
    await c2.login(j.auth.name);
    const again = await nextBattle(c2);
    expect(again).toMatchObject({ side: 0, events: [] });
    expect(again.battle).toMatchObject({ id, status: 'active', round: before.round, active: before.active, rng: 0 });
    expect(s2.ctx.battles.battleOf(j.pid)).toBe(id);

    const summary = await fightOnAuto(c2, id);
    expect(summary).toMatchObject({ battleId: id, winner: 0, yourSide: 0 });
    expect(s2.ctx.world.objects[monster.id]).toBeUndefined();
    expect(s2.ctx.world.heroes[j.hero.id].inBattle).toBeNull();
    expect(s2.ctx.world.heroes[j.hero.id].xp).toBeGreaterThan(0);
    expect(s2.ctx.world.battles[id]).toBeUndefined();
  });

  it('after a restart a PvE battle nobody returns to is finished by the idle rule', async () => {
    const dir = tempDir();
    const s1 = await server(dir);
    const j = await join(s1);
    const { id, monster } = await fightMonster(s1, j);
    await j.c.close();
    await stop(s1);

    const s2 = await server(dir);
    const t0 = Date.now();
    s2.ctx.battles.tick(t0); // first contact: the idle timer starts over (downtime does not count)
    expect(s2.ctx.world.battleMeta[id].lastActionAt).toBeGreaterThanOrEqual(t0);
    s2.ctx.battles.tick(t0 + s2.ctx.config.pveIdleAutoMs - 1000);
    expect(s2.ctx.world.battles[id]?.status).toBe('active');
    s2.ctx.battles.tick(t0 + s2.ctx.config.pveIdleAutoMs + 1000);
    expect(s2.ctx.world.battles[id]).toBeUndefined();
    expect(s2.ctx.world.battleMeta[id]).toBeUndefined();
    const hero = s2.ctx.world.heroes[j.hero.id];
    expect(hero.inBattle).toBeNull();
    expect(hero.xp).toBe(6 * 10);
    expect(s2.ctx.world.objects[monster.id]).toBeUndefined();
    expect(s2.ctx.world.players[j.pid].stats).toMatchObject({ battlesWon: 1, monstersSlain: 6 });
  });

  it('a PvP battle across a restart: timers start over, and an abandoned battle still ends', async () => {
    const dir = tempDir();
    const s1 = await server(dir);
    const A = await join(s1);
    const B = await join(s1);
    makeVeteran(s1.ctx, A.pid);
    makeVeteran(s1.ctx, B.pid);
    const a = prepareArena(s1);
    setArmy(s1.ctx, A.hero.id, [['lancer', 5]]);
    setArmy(s1.ctx, B.hero.id, [['militia', 20]]);
    placeHero(s1.ctx, A.hero.id, a.x + 1, a.y + 2);
    placeHero(s1.ctx, B.hero.id, a.x + 2, a.y + 2);
    A.c.send({ t: 'move', heroId: A.hero.id, x: a.x + 2, y: a.y + 2 });
    const start = await nextBattle(A.c);
    const id = start.battle.id;
    expect(start.battle.turnDeadline).not.toBeNull();
    await A.c.close();
    await B.c.close();
    await stop(s1);

    const s2 = await server(dir);
    const t0 = Date.now();
    s2.ctx.battles.tick(t0);
    const state = (): BattleState | undefined => s2.ctx.world.battles[id];
    expect(state()?.turnDeadline).toBe(t0 + s2.ctx.config.turnTimeMs);
    // Nobody comes back: timeouts put both sides on auto, the AI ends the battle.
    let now = t0;
    for (let i = 0; i < 20 && state(); i++) {
      const st = state();
      const meta = s2.ctx.world.battleMeta[id];
      if (!st || !meta) break;
      now = Math.max(now, st.turnDeadline ?? meta.lastActionAt + s2.ctx.config.pveIdleAutoMs) + 1;
      s2.ctx.battles.tick(now);
    }
    expect(state()).toBeUndefined();
    const heroes = [s2.ctx.world.heroes[A.hero.id], s2.ctx.world.heroes[B.hero.id]];
    expect(heroes.map((h) => h.inBattle)).toEqual([null, null]);
    const stats = [s2.ctx.world.players[A.pid].stats, s2.ctx.world.players[B.pid].stats];
    expect(stats[0].battlesWon + stats[1].battlesWon).toBe(1);
    expect(stats[0].battlesLost + stats[1].battlesLost).toBe(1);
  });
});

describe('failures', () => {
  it('an engine failure aborts the battle safely: nobody loses anything, the attacker withdraws', async () => {
    const s = await server();
    const j = await join(s);
    const home = homeTown(s.ctx, j.pid);
    const { id, monster } = await fightMonster(s, j);
    // Corrupt the battle: the AI cannot handle a unit of an unknown creature.
    const st = s.ctx.world.battles[id];
    const unit = st.units.find((u) => u.uid === st.active);
    if (!unit) throw new Error('no active unit');
    (unit as { creature: string }).creature = 'bogus';

    j.c.send({ t: 'battleAction', battleId: id, action: { type: 'auto', on: true } });
    const summary = await battleOver(j.c);
    expect(summary).toMatchObject({ battleId: id, winner: 1, retreated: 0, yourSide: 0, xpGained: 0, raised: null });
    expect(summary.sides.map((x) => x.losses)).toEqual([[], []]);
    expect(summary.text).toContain('interrupted');
    expect(s.ctx.world.battles[id]).toBeUndefined();
    expect(s.ctx.world.battleMeta[id]).toBeUndefined();
    const hero = s.ctx.world.heroes[j.hero.id];
    expect(hero.inBattle).toBeNull();
    expect(hero.army[0]).toEqual({ creature: 'verdant_wyrm', count: 8 });
    expect(hero.xp).toBe(0);
    expect([hero.x, hero.y]).toEqual([home.x, home.y]);
    expect(s.ctx.world.objects[monster.id]).toMatchObject({ kind: 'monster', count: 6 });
    expect(s.ctx.world.players[j.pid].stats).toMatchObject({ battlesWon: 0, battlesLost: 0, monstersSlain: 0 });
    // The player can carry on (and is told nothing else).
    await j.c.expectNone('battleOver', 300);
    await act(j.c, id, { type: 'defend' });
    expect((await j.c.next('error')).error).toBe('This battle is over');
  });

  it('a malformed battle record is called off: heroes are released where they stand', async () => {
    const s = await server();
    const j = await join(s);
    const { id, monster } = await fightMonster(s, j);
    const at = { x: s.ctx.world.heroes[j.hero.id].x, y: s.ctx.world.heroes[j.hero.id].y };
    (s.ctx.world.battles[id] as unknown as { units: unknown }).units = null;
    const summary = await battleOver(j.c, 3000); // the next tick notices
    expect(summary).toMatchObject({ battleId: id, yourSide: 0, text: 'The battle was called off.' });
    expect(s.ctx.world.battles[id]).toBeUndefined();
    expect(s.ctx.world.battleMeta[id]).toBeUndefined();
    const hero = s.ctx.world.heroes[j.hero.id];
    expect(hero.inBattle).toBeNull();
    expect([hero.x, hero.y]).toEqual([at.x, at.y]);
    expect(armyTotal(hero.army)).toBe(8);
    expect(s.ctx.world.objects[monster.id]).toMatchObject({ count: 6 });
    // The monster can be fought again.
    j.c.send({ t: 'move', heroId: j.hero.id, x: monster.x, y: monster.y });
    const again = await nextBattle(j.c);
    expect(again.battle.id).not.toBe(id);
    expect((await fightOnAuto(j.c, again.battle.id)).winner).toBe(0);
  });
});
